/-
The levels of the classes of the hat complex of a grid diagram of the double of the trefoil.
-/
import Canon.Lemmas.Grid.AlexanderCount
import Canon.Lemmas.Grid.CodeCertificate
import Canon.Lemmas.Grid.HatTauAscent
import Canon.Lemmas.Grid.HatTauColumn
import Canon.Lemmas.Grid.ShiftedUnknot
import Canon.Lemmas.Knot.TrefoilDouble.GridStates

/-!
# `τ` of a grid diagram of the twice twisted double of the trefoil

The diagram has grid number eleven.  Its states in `Knot.TrefoilDouble.lowStates` form a cycle of
the complex with all variables set to zero in the level `-10`.  Ascending by removing ten variables
gives a class of the hat complex in the level `0`: the cocycle `Knot.TrefoilDouble.topStates` takes
the value one on it.  As this cocycle lives in the levels `≥ 0` and the class is unique, no lower
level has one.  The two finite facts behind this are checked in the kernel on coded states.

* `Knot.TrefoilDouble.hasHatCycle_grid_zero`, `Knot.TrefoilDouble.not_hasHatCycle_grid_neg_one`.
-/

namespace Knot.TrefoilDouble

open Grid Grid.Diagram Grid.CodedState

/-- A grid diagram of the twice twisted positive double of the right-handed trefoil. -/
def grid : Diagram 11 :=
  ⟨⟨![3, 9, 7, 1, 4, 10, 2, 8, 0, 6, 5], ![8, 3, 6, 0, 4, 10, 9, 2, 7, 1, 5], by decide, by decide⟩,
    ⟨![10, 2, 0, 8, 9, 6, 7, 3, 5, 4, 1], ![2, 10, 1, 7, 9, 8, 5, 6, 3, 4, 0], by decide,
      by decide⟩, by decide⟩

/-- The columns of the diagram lie on one component. -/
theorem grid_comp_eq (i j : Fin 11) : grid.comp i = grid.comp j := by
  have h : ∀ j : Fin 11, ∃ k : Fin 11, (grid.next ^ (k : ℕ)) 0 = j := by decide +kernel
  have h' : ∀ j, grid.comp 0 = grid.comp j := fun j => by
    obtain ⟨k, hk⟩ := h j
    exact Quotient.sound ⟨((k : ℕ) : ℤ), by rw [zpow_natCast]; exact hk⟩
  rw [← h' i, ← h' j]

/-- The code of the `O`s. -/
theorem code_grid_O : code grid.O = 0x56082a41793 := by decide +kernel

/-- The weight of the state with a code. -/
def codeWeight (k : ℕ) : ℕ :=
  ∑ i : Fin 11, if h : digit k i < 11 then grid.weight i ⟨digit k i, h⟩ else 0

theorem stateWeight_eq_codeWeight (x : Equiv.Perm (Fin 11)) :
    grid.stateWeight x = codeWeight (code x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [digit_code (by norm_num : 11 ≤ 16)]

/-- Whether a number is the code of a state. -/
def IsCode (k : ℕ) : Prop :=
  (∀ i : Fin 11, digit k i < 11) ∧ (∀ i j : Fin 11, digit k i = digit k j → i = j) ∧
    ∑ i : Fin 11, digit k i * 16 ^ i.val = k

instance (k : ℕ) : Decidable (IsCode k) := by
  unfold IsCode; infer_instance

theorem exists_code_eq {k : ℕ} (h : IsCode k) : ∃ x : Equiv.Perm (Fin 11), code x = k := by
  obtain ⟨h1, h2, h3⟩ := h
  have hinj : Function.Injective fun i : Fin 11 => (⟨digit k i, h1 i⟩ : Fin 11) :=
    fun i j e => h2 i j (congrArg Fin.val e)
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), h3⟩

theorem lowStates_spec : ∀ k ∈ lowStates, IsCode k ∧ 63 ≤ codeWeight k := by decide +kernel

theorem topStates_spec : ∀ k ∈ topStates, codeWeight k ≤ 53 := by decide +kernel

/-- A state at which the sum of the level and the weight is evaluated. -/
def baseState : Equiv.Perm (Fin 11) := grid.O * Equiv.swap 0 1

theorem alexander_eq (x : Equiv.Perm (Fin 11)) (c : grid.Component) :
    grid.alexander x c = 53 - (codeWeight (code x) : ℚ) := by
  have hb : ∀ c : grid.Component,
      grid.alexander baseState c + (grid.stateWeight baseState : ℚ) = 53 := by decide +kernel
  have h := grid.alexander_add_stateWeight grid_comp_eq x baseState c
  rw [hb c, stateWeight_eq_codeWeight] at h
  linarith

theorem targets_lowStates :
    cancelPairs (lowStates.flatMap (targets 11 (code grid.O) 11)) = [] := by
  rw [code_grid_O]
  decide +kernel

theorem sources_topStates :
    cancelPairs (topStates.flatMap (sources 11 (code grid.O) 11)) = [] := by
  rw [code_grid_O]
  decide +kernel

/-- The image of the low cycle under the maps of two columns. -/
noncomputable def forwardList : List ℕ :=
  [2, 10].foldl (fun L s => cancelPairs (L.flatMap (targets 11 (code grid.O) s))) lowStates

/-- The pullback of the cocycle under the maps of the next eight columns. -/
noncomputable def backwardList : List ℕ :=
  [9, 6, 7, 0, 4, 3, 1, 8].foldl
    (fun T s => cancelPairs (T.flatMap (sources 11 (code grid.O) s))) topStates

/-- The two lists meet an odd number of times. -/
theorem lists_meet_oddly :
    (isIncreasing forwardList && isIncreasing backwardList &&
      decide (forwardList.length + backwardList.length < 8000) &&
      countCommon 8000 forwardList backwardList % 2 == 1) = true := by
  rw [forwardList, backwardList, code_grid_O]
  decide +kernel

/-- A list of codes of states of weight at least `63` is the code of a combination of states of
the level `-10`. -/
theorem exists_codeVec_eq : ∀ {L : List ℕ}, (∀ k ∈ L, IsCode k ∧ 63 ≤ codeWeight k) →
    ∃ v ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {x | ∀ comp, grid.alexander x comp ≤ ((-10 : ℤ) : ℚ)},
      codeVec v = listVec L
  | [], _ => ⟨0, zero_mem _, by rw [codeVec, Finsupp.mapDomain_zero, listVec_nil]⟩
  | k :: L, h => by
    obtain ⟨v, hv, hcode⟩ := exists_codeVec_eq fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨hk, h63⟩ := h k List.mem_cons_self
    obtain ⟨x, rfl⟩ := exists_code_eq hk
    refine ⟨Finsupp.single x 1 + v, add_mem (Finsupp.single_mem_supported _ _ fun c => ?_) hv, ?_⟩
    · rw [alexander_eq]
      have h63' : (63 : ℚ) ≤ (codeWeight (code x) : ℚ) := by exact_mod_cast h63
      push_cast
      linarith
    · rw [codeVec, Finsupp.mapDomain_add, Finsupp.mapDomain_single, listVec_cons, ← hcode, codeVec]

/-- A class in the level `0`, and a functional that is one on it, kills boundaries and vanishes in
the negative levels. -/
theorem exists_ascent : ∃ v : Equiv.Perm (Fin 11) →₀ ZMod 2,
    grid.IsPartialCycle {5} 0 v ∧
      (∀ x, listFunctional 11 topStates (grid.rectCount ∅ (Finsupp.single x 1)) = 0) ∧
        listFunctional 11 topStates v ≠ 0 := by
  have hn : (11 : ℕ) ≤ 16 := by norm_num
  obtain ⟨v₀, hsupp, hcode⟩ := exists_codeVec_eq lowStates_spec
  have hnone : marked 11 11 = ∅ := by decide
  have h0 : grid.rectCount ∅ v₀ = 0 := by
    refine Finsupp.mapDomain_injective (code_injective hn) ?_
    rw [← hnone]
    change codeVec _ = _
    rw [rectCount_codeVec hn grid 11 le_rfl hcode, targets_lowStates, Finsupp.mapDomain_zero]
    rfl
  have p0 := grid.isPartialCycle_univ hsupp h0
  have p := (((((((((p0.erase grid_comp_eq (i := 2) (by decide)).erase grid_comp_eq (i := 10)
    (by decide)).erase grid_comp_eq (i := 8) (by decide)).erase grid_comp_eq (i := 1)
    (by decide)).erase grid_comp_eq (i := 3) (by decide)).erase grid_comp_eq (i := 4)
    (by decide)).erase grid_comp_eq (i := 0) (by decide)).erase grid_comp_eq (i := 7)
    (by decide)).erase grid_comp_eq (i := 6) (by decide)).erase grid_comp_eq (i := 9) (by decide)
  have hmk : ∀ (i : Fin 11) (j : ℕ), (i : ℕ) = j → ({i} : Finset (Fin 11)) = marked 11 j := by
    rintro i j rfl
    ext k
    simp [marked, Fin.ext_iff]
  have hε : ∀ x, listFunctional 11 topStates (grid.rectCount ∅ (Finsupp.single x 1)) = 0 := by
    intro x
    rw [← hnone, listFunctional_rectCount hn grid 11 le_rfl, sources_topStates]
    simp [listFunctional, listVec_nil]
  have hset : ((((((((((Finset.univ : Finset (Fin 11)).erase 2).erase 10).erase 8).erase 1).erase
      3).erase 4).erase 0).erase 7).erase 6).erase 9 = {5} := by decide +kernel
  rw [hset, show (-10 : ℤ) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 0 by norm_num] at p
  refine ⟨_, p, hε, ?_⟩
  rw [hmk 9 9 rfl, hmk 6 6 rfl, hmk 7 7 rfl, hmk 0 0 rfl, hmk 4 4 rfl, hmk 3 3 rfl, hmk 1 1 rfl,
    hmk 8 8 rfl, hmk 10 10 rfl, hmk 2 2 rfl]
  simp only [listFunctional_rectCount hn grid 9 (by norm_num),
    listFunctional_rectCount hn grid 6 (by norm_num),
    listFunctional_rectCount hn grid 7 (by norm_num),
    listFunctional_rectCount hn grid 0 (by norm_num),
    listFunctional_rectCount hn grid 4 (by norm_num),
    listFunctional_rectCount hn grid 3 (by norm_num),
    listFunctional_rectCount hn grid 1 (by norm_num),
    listFunctional_rectCount hn grid 8 (by norm_num)]
  have hL : codeVec (grid.rectCount (marked 11 10) (grid.rectCount (marked 11 2) v₀)) =
      listVec forwardList := by
    simp only [forwardList, List.foldl_cons, List.foldl_nil]
    exact rectCount_codeVec hn grid 10 (by norm_num)
      (rectCount_codeVec hn grid 2 (by norm_num) hcode)
  have hspec := lists_meet_oddly
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hspec
  obtain ⟨⟨⟨hiL, hiT⟩, hlen⟩, hodd⟩ := hspec
  refine ne_of_eq_of_ne (b := (1 : ZMod 2)) ?_ one_ne_zero
  have hb := listFunctional_of_codeVec backwardList hL
  conv_lhs at hb => simp only [backwardList, List.foldl_cons, List.foldl_nil]
  refine hb.trans ?_
  rw [← countCommon_eq 8000 _ _ hlen (pairwise_of_isIncreasing hiL)
    (pairwise_of_isIncreasing hiT), ← ZMod.natCast_mod, hodd, Nat.cast_one]

/-- **The level `0` has a class.** -/
theorem hasHatCycle_grid_zero (i : Fin 11) : grid.HasHatCycle i 0 := by
  obtain ⟨v, hp, hε, hv⟩ := exists_ascent
  exact (grid.hasHatCycle_iff_of_forall_comp_eq grid_comp_eq i 5 0).2 (hp.hasHatCycle _ hε hv)

/-- **The level `-1` has no class.** -/
theorem not_hasHatCycle_grid_neg_one (i : Fin 11) : ¬ grid.HasHatCycle i (-1) := by
  obtain ⟨v, hp, hε, hv⟩ := exists_ascent
  rw [grid.hasHatCycle_iff_of_forall_comp_eq grid_comp_eq i 5]
  refine not_hasHatCycle_of_functional (grid.hasUniqueHatClass 5) hp _ hε hv fun x hx => ?_
  rw [listFunctional, Finsupp.linearCombination_single, one_smul, listVec_apply,
    List.count_eq_zero.2, Nat.cast_zero]
  intro hmem
  have h1 := hx (grid.comp 0)
  rw [alexander_eq] at h1
  have h2 : (codeWeight (code x) : ℚ) ≤ 53 := by exact_mod_cast topStates_spec _ hmem
  push_cast at h1
  linarith

end Knot.TrefoilDouble
