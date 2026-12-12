module

public import EthLib.Execution.Proofs.Blocks.BodyGas
public import EthLib.Execution.Proofs.Blocks.Supply
public import EthLib.Execution.Proofs.Blocks.Validate
public import EthLib.Execution.Proofs.Fees.BaseFee
import EthLib.Execution.Proofs.Transactions.FrameFees
import EthLib.Execution.Proofs.Transactions.FrameGas
import EthLib.Execution.Proofs.Transactions.FrameGasBound
import EthLib.Execution.Proofs.Transactions.FrameValidity

/-!
# Proofs: bounds on the base fee that a block passes on

A block burns its base fee for each unit of gas it uses, out of the supply before it.

The base fee rises only after a block above its target, so it is at most what that supply pays.

Before Glamsterdam, it stays below `2^64` when its own does and the supply is small for the target.

It stays below `2^256` when its own does: before a rise, a sender pays it from a balance in a word.

A frame transaction instead bounds it by its maximum fee, which is below `2^256`.

Source: [EIP-1559][eip1559], the base fee and its burn.

[eip1559]: https://eips.ethereum.org/EIPS/eip-1559#specification
-/

@[expose] public section

namespace EthLib.Execution.Blocks

open EthLib.Base
open EthLib.Execution.Fees.BaseFee
open EthLib.Execution.State (State)
open EthLib.Execution.Transactions (Transaction)

/-- A block burns its gas used at its base fee out of the supply before it and what it creates.

It also uses at most its gas limit.

The block passes the transition, from London to before Glamsterdam. -/
private theorem paid_of_stateTransition {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post) :
    block.header.gasUsed ≤ block.header.gasLimit ∧
      block.header.baseFeePerGas hLondon * block.header.gasUsed ≤
        chain.state.supply + createdWei block := by
  obtain ⟨hashes, -, hle⟩ := stateTransition_supply_le_of_lt_glamsterdam hFork h
  -- The burn of the header counts the gas used at the base fee of the block.
  have burn : block.header.gasUsed * block.header.baseFeePerGas hLondon ≤
      headerBurnedWei (blockEnvironment chain.config hashes block.header
          chain.parentFork none chain.verifiers) block.header := by
    simp only [headerBurnedWei, Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment]
    exact Nat.le_add_right _ _
  -- A block that passes its checks uses at most its gas limit.
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent, -, hParent, hhead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hhead
  refine ⟨used, ?_⟩
  rw [Nat.mul_comm]
  omega

/-- From London, a block that passes its transition has the base fee that its parent gives.

The parent is the last recent block of the chain. -/
theorem stateTransition_baseFee_eq {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State} {parent : RecentBlock}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (hLast : chain.recent.getLast? = some parent) :
    block.header.baseFeePerGas hLondon = expectedBaseFeeAcross parent.header := by
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨parent', hLast', _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, -, -, fee, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  -- The check reads the same last recent block.
  cases hLast.symm.trans hLast'
  exact fee hLondon

/-- A frame transaction that passes its inclusion check pays at least 12000 gas at the base fee.

Its maximum fee covers that, and it is below `2^256`, by EIP-8141. -/
private theorem checkFrameInclusion_baseFee_lt {fork : Fork} {chainId : UInt64}
    {env : Evm.BlockEnvironment fork} {used : Transactions.BlockGas}
    {state : State.TransactionState}
    {tx : FrameTransactions.FrameTransaction} {included : Transactions.FrameIncluded fork}
    (h : Transactions.checkFrameInclusion chainId env used state tx = .ok included) :
    Transactions.FRAME_TX_INTRINSIC_COST * Transactions.baseFeeOf env < 2 ^ 256 := by
  have hcheck := (Transactions.checkFrameInclusion_ok h).1
  have hfees := Transactions.checkFrameInclusion_frameFees h
  have hreq := Transactions.requiredMaxFee_le_maxCost hfees
  have hcap := Transactions.maxCost_le_maxFee hfees
  have hmax := Transactions.checkFrameTransaction_maxFee_lt hcheck
  -- The maximum gas is at least the intrinsic gas, which is at least 12000.
  unfold Transactions.checkFrameTransaction at hcheck
  split at hcheck
  · obtain ⟨-, -, -, -, -, -, -, -, hi, -, hstd, hgas⟩ :=
      Transactions.validateFrameTransaction_ok (mapError_ok_iff.mp hcheck)
    obtain ⟨_, _, -, -, he, -⟩ := Transactions.frameIntrinsicGas_ok hi
    have hbase := (Transactions.frameBaseGas_bounds tx).1
    have hle : Transactions.FRAME_TX_INTRINSIC_COST ≤ included.validation.maxGas := by
      rw [hgas, hstd, he]
      omega
    have hmul := Nat.mul_le_mul_right (Transactions.baseFeeOf env) hle
    unfold Transactions.requiredMaxFee at hreq
    omega
  · cases hcheck

/-- Each frame transaction of a body that runs passes its inclusion check. -/
private theorem applyTransactions_checkFrameInclusion {fork : Fork}
    {env : Evm.BlockEnvironment fork} {body : BodyState} {transactions : List Transaction}
    {output : BodyOutput fork} (h : applyTransactions env body transactions = .ok output)
    {frame : FrameTransactions.FrameTransaction} (htx : Transaction.frame frame ∈ transactions) :
    ∃ used state included,
      Transactions.checkFrameInclusion env.chainId env used state frame = .ok included := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem htx
  obtain ⟨-, hSteps⟩ := applyTransactions_steps (fun _ _ => True) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) h
  obtain ⟨_, _, -, hNext, -⟩ := hSteps i hi
  rw [hget] at hNext
  rcases applyBodyTransaction_cases hNext with ⟨hRegular, -⟩ | ⟨_, hf, -, hApply⟩
  · simp [Transaction.isFrame] at hRegular
  · cases hf
    obtain ⟨included, -, hIncluded, -⟩ := applyFrameTransaction_eq_ok hApply
    exact ⟨_, _, included, hIncluded⟩

/-- From London, the base fee times the gas limit of a transaction is below `2^256`.

The transaction is in a block that passes its transition.

Its sender holds its gas limit at a price of at least the base fee, in a balance below `2^256`.

A frame transaction has a gas limit of 0. -/
theorem stateTransition_baseFee_mul_txGas_lt {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post) :
    ∀ tx ∈ block.transactions, block.header.baseFeePerGas hLondon * tx.gas.toNat < 2 ^ 256 := by
  intro tx htx
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
  obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
  rcases applyTransactions_checkInclusion hTxs tx htx with
    ⟨frame, rfl, -⟩ | ⟨_, state, included, hIncluded⟩
  · simp [Transaction.gas]
  -- The base fee of the block is the base fee that the check reads.
  have hBase := Transactions.checkInclusion_baseFee_le hIncluded
  simp only [Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment] at hBase
  -- The sender holds the gas limit at the price, which is at least the base fee.
  have hPaid := Transactions.checkInclusion_no_overdraw hIncluded
  -- The balance is a word.
  have hBalance := BitVec.isLt (state.getAccount included.sender).balance
  have hMul := Nat.mul_le_mul_right tx.gas.toNat hBase
  rw [Nat.mul_comm included.gasPrice] at hMul
  omega

/-- The base fee that a block passes on is at most its own, or what the supply before it pays.

What the supply pays is the fee after a full block at `S / (t + 1)`.

Here `S` is the supply before the block plus the ether it creates, and `t` is its target.

The block passes the transition, from London to before Glamsterdam. -/
theorem stateTransition_expectedBaseFee_le {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post) :
    expectedBaseFee hLondon block.header ≤
      max (block.header.baseFeePerGas hLondon)
        (calculateBaseFeePerGas block.header.gasLimit block.header.gasLimit
          ((chain.state.supply + createdWei block) /
            (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1))) :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_le_of_mul_le used paid

/-- The base fee that a block passes on is below `2^64` while the supply over the target is small.

The block's own base fee is below `2^64`.

The supply before it plus the ether it creates, over its target plus one, is below `2^63`.

The block passes the transition, from London to before Glamsterdam. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_64 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (hFork : fork < .glamsterdam)
    (h : stateTransition chain block checkSeal = .ok post)
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 64)
    (small : (chain.state.supply + createdWei block) /
      (block.header.gasLimit / ELASTICITY_MULTIPLIER + 1) < 2 ^ 63) :
    expectedBaseFee hLondon block.header < 2 ^ 64 :=
  let ⟨used, paid⟩ := paid_of_stateTransition hLondon hFork h
  calculateBaseFeePerGas_lt_two_pow_64 used paid fee small

/-- From London, the base fee that a block passes on is below `2^256` when its own is.

The block passes the transition. -/
theorem stateTransition_expectedBaseFee_lt_two_pow_256 {chain : BlockChain} {fork : Fork}
    {block : Block fork Transaction} {checkSeal : Bool} {post : State}
    (hLondon : .london ≤ fork) (h : stateTransition chain block checkSeal = .ok post)
    (fee : block.header.baseFeePerGas hLondon < 2 ^ 256) :
    expectedBaseFee hLondon block.header < 2 ^ 256 := by
  unfold expectedBaseFee
  -- The block uses at most its gas limit.
  obtain ⟨run, -⟩ := stateTransition_steps h
  obtain ⟨_, _, _, hHead⟩ := checkBlock_checkHeaderWithoutSeal run.checksOk
  obtain ⟨-, -, -, used, -⟩ := checkHeaderWithoutSeal_eq_ok_iff.mp hHead
  rcases Nat.lt_or_ge (block.header.gasLimit / ELASTICITY_MULTIPLIER) block.header.gasUsed with
    above | atMost
  · -- A block above its target uses gas, so it holds a transaction.
    obtain ⟨tx, htx⟩ : ∃ tx, tx ∈ block.transactions := by
      cases hTxs : block.transactions with
      | nil =>
        rw [stateTransition_gasUsed_of_nil h hTxs] at above
        exact absurd above (Nat.not_lt_zero _)
      | cons tx _ => exact ⟨tx, List.mem_cons_self⟩
    -- Its gas limit is at least 12000, so twice the base fee is below `2^256`.
    --
    -- A frame transaction has a maximum fee below `2^256` that pays 12000 gas at the base fee.
    cases hFrame : tx.isFrame
    · have hPaid := stateTransition_baseFee_mul_txGas_lt hLondon h tx htx
      have hGas := Nat.mul_le_mul_left (block.header.baseFeePerGas hLondon)
        (stateTransition_txGas_ge h tx htx hFrame)
      simp only [Evm.GasCosts.TX_BASE_COST] at hGas
      exact calculateBaseFeePerGas_lt_two_pow_256 used (by omega)
    · cases tx with
      | frame frame =>
        obtain ⟨_, -, hApply, -⟩ := runBody_eq_ok.mp run.bodyOk
        obtain ⟨_, _, _, -, -, hTxs, -⟩ := applyBody_receipts hApply
        obtain ⟨_, _, _, hIncluded⟩ := applyTransactions_checkFrameInclusion hTxs htx
        have hBase := checkFrameInclusion_baseFee_lt hIncluded
        simp only [Transactions.baseFeeOf, hLondon, ↓reduceDIte, blockEnvironment,
          Transactions.FRAME_TX_INTRINSIC_COST] at hBase
        exact calculateBaseFeePerGas_lt_two_pow_256 used (by omega)
      | _ => simp [Transaction.isFrame] at hFrame
  · -- At or below its target the base fee does not rise.
    exact Nat.lt_of_le_of_lt (calculateBaseFeePerGas_le_self _ atMost) fee

end EthLib.Execution.Blocks
