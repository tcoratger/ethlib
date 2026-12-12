module

public import EthLib.Consensus.Proofs.PayloadTimeliness
public import EthLib.Consensus.Proofs.Transition.Chain
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance

/-!
# Proofs: chain steps keep the payload timeliness committee of a slot

From Gloas the state keeps a window of payload timeliness committees.

It holds the previous epoch, the current epoch and the lookahead of seeds.

At an epoch boundary a step drops the first epoch of committees and draws one new last epoch.

Take a common state from Gloas, and a slot whose epoch is at most the last of its lookahead.

Two states that chain steps reach from it before PQ give that slot its committee members there.

The upgrade to PQ cuts each committee to the smaller size of PQ.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-- A slot step keeps the committee of each slot that both windows cover.

The epoch of the slot must be at most the last epoch of the lookahead before the step. -/
theorem getPtc_ok_of_advanceSlot {state after : BeaconState preset fork}
    {gloas : .glamsterdam ≤ fork} {slot : Slot}
    {committee : PayloadTimelinessCommittee preset fork}
    (ok : advanceSlot config checks state = .ok after)
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config after gloas slot = .ok committee) :
    getPtc config state gloas slot = .ok committee := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have epochedOk := run.epochedOk
  rw [cachedEq] at epochedOk
  rcases processEpochIfLastSlot_cases epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
  · -- At an epoch boundary the window drops its first epoch, after stages that keep it.
    obtain ⟨m, moved, mSlot, mWindow, move, -, afterWindow⟩ :=
      processEpoch_ptcWindow_cut gloas epochOk
    have mEpoch : getCurrentEpoch m = getCurrentEpoch state := by
      simp only [getCurrentEpoch, mSlot]
    have next : (getCurrentEpoch run.result).toNat = (getCurrentEpoch m).toNat + 1 := by
      simp only [getCurrentEpoch_toNat, mSlot]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    rw [mEpoch] at next
    have moved := getPtc_ok_of_processPtcWindow (state := m) (other := run.result) move
      (congrFun afterWindow gloas)
      (by rw [mEpoch]; exact next) (by rw [mEpoch]; exact lookahead) (by rw [mEpoch]; exact fits)
      windowFits computed
    exact getPtc_ok_of_window mEpoch (congrFun mWindow gloas) moved
  · -- Inside an epoch the slot step keeps the epoch and the window.
    have epoch : getCurrentEpoch run.result = getCurrentEpoch state := by
      apply UInt64.toNat_inj.mp
      simp only [getCurrentEpoch_toNat]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    rw [AdvanceSlotRun.result, same] at computed
    exact getPtc_ok_of_window (other := { run.epoched with slot := run.next })
      (by rw [← epoch]) (by rw [same]) (by rw [same]; exact computed)

/-- From Gloas, an upgrade to a fork before PQ keeps the members of each committee of the window.

The upgrade to PQ cuts each committee instead. -/
theorem upgradeNext_ptcWindow {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (gloas : .glamsterdam ≤ pre.fork)
    (beforePq : post.val.fork < .pq) (position : Nat)
    (inside : position < (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat) :
    (post.val.state.ptcWindow (Nat.le_trans gloas (Nat.le_of_lt post.property))).elements[
        position].toArray =
      (pre.state.ptcWindow gloas).elements[position].toArray := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  -- The upgrade from Heze is to PQ.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, _, rfl⟩ := computed
    exact absurd beforePq (Nat.lt_irrefl _)
  -- Every earlier fork is before Gloas, and PQ and the blob forks have no next fork.
  all_goals first
    | exact absurd gloas (by dsimp only; decide)
    | (simp only [upgradeNext] at computed; cases computed)

/-- A chain step from Gloas keeps the committee members of each slot that both windows cover.

The epoch of the slot must be at most the last epoch of the lookahead before the step.

The step ends before PQ, whose upgrade cuts each committee. -/
theorem ChainStep.getPtc_ok {x y : ForkedBeaconState preset} (step : ChainStep config checks x y)
    {gloas : .glamsterdam ≤ x.fork} {gloas' : .glamsterdam ≤ y.fork} (beforePq : y.fork < .pq)
    {slot : Slot} {committee : PayloadTimelinessCommittee preset y.fork}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    (fits : (getCurrentEpoch x.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config y.state gloas' slot = .ok committee) :
    (getPtc config x.state gloas slot).map Vector.toArray = .ok committee.toArray := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    -- Each upgrade after the slot step keeps the epoch and the members of the window.
    have back := processUpgrades_induction_within (config := config) (checks := checks)
      (forked := ⟨x.fork, advanced⟩)
      (property := fun u => ∃ late : .glamsterdam ≤ u.fork,
        ∀ c, getPtc config u.state late slot = .ok c →
          (getPtc config advanced gloas slot).map Vector.toArray = .ok c.toArray)
      (by
        intro pre post ⟨late, held⟩ stepOk early
        refine ⟨Nat.le_trans late (Nat.le_of_lt post.property), fun c read => ?_⟩
        have carried := getPtc_toArray_of_window (state := pre.state) (gloas := late)
          (by simp only [getCurrentEpoch, (upgradeFrame_upgradeNext stepOk).slot])
          (upgradeNext_ptcWindow stepOk late early) read
        cases preOk : getPtc config pre.state late slot with
        | error _ => simp [preOk, Except.map] at carried
        | ok preCommittee =>
          simp only [preOk, Except.map, Except.ok.injEq] at carried
          rw [held preCommittee preOk, carried])
      ⟨gloas, fun _ read => by rw [read]; rfl⟩ upgraded (.inl beforePq)
    obtain ⟨_, held⟩ := back
    have advancedRead := held _ computed
    cases advancedOk' : getPtc config advanced gloas slot with
    | error _ => simp [advancedOk', Except.map] at advancedRead
    | ok c =>
      simp only [advancedOk', Except.map, Except.ok.injEq] at advancedRead
      rw [getPtc_ok_of_advanceSlot advancedOk lookahead fits windowFits advancedOk', ← advancedRead]
      rfl
  | block engine signed validated ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    have processed := blockRun.processedOk
    rw [getPtc_ok_of_window
      (by simp only [getCurrentEpoch, (frame_processBlock processed).slot])
      (congrFun (processBlock_ptcWindow processed) gloas) computed]
    rfl

/-- Along chain steps from Gloas, a committee of the last window has the members of the first.

The epoch of the slot must be at most the last epoch of the lookahead of the first state.

The steps end before PQ, whose upgrade cuts each committee. -/
theorem getPtc_ok_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (gloas : .glamsterdam ≤ first.fork) {gloas' : .glamsterdam ≤ last.fork}
    (beforePq : last.fork < .pq) {slot : Slot}
    {committee : PayloadTimelinessCommittee preset last.fork}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch first.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of the last lookahead, and the length of the window, fit in 64 bits.
    (fits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (computed : getPtc config last.state gloas' slot = .ok committee) :
    (getPtc config first.state gloas slot).map Vector.toArray = .ok committee.toArray := by
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => rw [computed]; rfl
  | head step more held =>
    -- The current epoch and the fork never go back along a chain.
    have later := UInt64.le_iff_toNat_le.mp step.currentEpoch_le
    have rest := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps more)
    have midRead := held (Nat.le_trans gloas step.fork_le) (by omega)
    rename_i mid
    cases midOk : getPtc config mid.state (Nat.le_trans gloas step.fork_le) slot with
    | error _ => simp [midOk, Except.map] at midRead
    | ok c =>
      simp only [midOk, Except.map, Except.ok.injEq] at midRead
      rw [step.getPtc_ok (Nat.lt_of_le_of_lt (fork_le_of_chainSteps more) beforePq) lookahead
        (by omega) windowFits midOk, midRead]

/-- Two states that chain steps reach from one state before PQ give a slot the same members.

The common state is from Gloas.

The epoch of the slot is at most the last epoch of the lookahead of that state. -/
theorem getPtc_eq_of_chainSteps {base duty last : ForkedBeaconState preset}
    (toDuty : Relation.ReflTransGen (ChainStep config checks) base duty)
    (toLast : Relation.ReflTransGen (ChainStep config checks) base last)
    (gloas : .glamsterdam ≤ base.fork) {dutyGloas : .glamsterdam ≤ duty.fork}
    {lastGloas : .glamsterdam ≤ last.fork} (dutyBeforePq : duty.fork < .pq)
    (lastBeforePq : last.fork < .pq) {slot : Slot}
    {assigned : PayloadTimelinessCommittee preset duty.fork}
    {seated : PayloadTimelinessCommittee preset last.fork}
    (lookahead : (computeEpochAtSlot preset slot).toNat ≤
      (getCurrentEpoch base.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat)
    -- The last epoch of each lookahead, and the length of the window, fit in 64 bits.
    (dutyFits : (getCurrentEpoch duty.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (lastFits : (getCurrentEpoch last.state).toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (windowFits :
      (preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    (dutyOk : getPtc config duty.state dutyGloas slot = .ok assigned)
    (lastOk : getPtc config last.state lastGloas slot = .ok seated) :
    seated.toArray = assigned.toArray :=
  Except.ok.inj
    ((getPtc_ok_of_chainSteps toLast gloas lastBeforePq lookahead lastFits windowFits
      lastOk).symm.trans
      (getPtc_ok_of_chainSteps toDuty gloas dutyBeforePq lookahead dutyFits windowFits dutyOk))

end EthLib.Consensus
