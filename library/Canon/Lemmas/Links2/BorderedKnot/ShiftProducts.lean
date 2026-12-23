import Canon.Lemmas.BorderedKnot.GenCentral
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Canon.Published2.BorderedKnot.IdempotentState
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Products of shifts in complementary algebras

A shift `L_i` or `R_i` of the algebra of a slice changes a state at the two intervals `i - 1` and
`i` when exactly one of them is occupied.  The complementary state changes at the same time, in the
opposite direction.

## Main statements

* `Published2.BorderedKnot.monomial_mul`: products of monomials without exterior generators.
* `Published2.BorderedKnot.leftShift_mul_idempotent`,
  `Published2.BorderedKnot.rightShift_mul_idempotent`: the shifts that end at a state.
* `Published2.BorderedKnot.IsStep.comm`, `Published2.BorderedKnot.IsStep.far`: two steps commute, or
  lead too far in one of the two complementary algebras.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot SliceAlgebra SliceState

variable {m k : ℕ} {S : Finset ℕ}

/-- The monomial of doubled weight `W` between two states, or zero. -/
noncomputable def monomial (S : Finset ℕ) (x y : IdemState m k) (W : ℕ → ℕ) :
    SliceAlgebra m k S :=
  ofOption (PureElement.ofData x y W ∅)

/-- The conditions on the weight of a monomial, apart from vanishing. -/
structure IsWeight (x y : IdemState m k) (W : ℕ → ℕ) : Prop where
  min_le : ∀ t, |countFrom x.1 t - countFrom y.1 t| ≤ W t
  parity : ∀ t, Even ((W t : ℤ) - (countFrom x.1 t - countFrom y.1 t))
  support : ∀ t, t = 0 ∨ m < t → W t = 0

theorem monomial_mul {x y z : IdemState m k} {V W : ℕ → ℕ} (hV : IsWeight x y V)
    (hW : IsWeight y z W) :
    monomial S x y V * monomial S y z W = monomial S x z fun t => V t + W t := by
  classical
  have hc : IsWeight x z fun t => V t + W t := by
    refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
    · refine (abs_sub_le _ (countFrom y.1 t) _).trans ?_
      push_cast
      exact add_le_add (hV.min_le t) (hW.min_le t)
    · have h := (hV.parity t).add (hW.parity t)
      rw [Int.even_iff] at h ⊢
      push_cast
      omega
    · simp [hV.support t ht, hW.support t ht]
  rw [monomial, monomial, ofOption_mul_ofOption, monomial]
  congr 1
  refine PureElement.option_ext ?_
  rw [PureElement.map_bind_mul,
    PureElement.map_ofData _ _ _ _ hV.min_le hV.parity hV.support (by simp),
    PureElement.map_ofData _ _ _ _ hW.min_le hW.parity hW.support (by simp),
    PureElement.map_ofData _ _ _ _ hc.min_le hc.parity hc.support (by simp)]
  have pV : SlicePure.IsPure m ⟨x.1, y.1, V, ∅⟩ :=
    ⟨x.le, y.le, x.card.trans y.card.symm, hV.min_le⟩
  have pW : SlicePure.IsPure m ⟨y.1, z.1, W, ∅⟩ :=
    ⟨y.le, z.le, y.card.trans z.card.symm, hW.min_le⟩
  have v1 := SlicePure.vanishes_comp_left pV pW rfl
  have v2 := SlicePure.vanishes_comp_right pV pW rfl
  simp only at v1 v2
  unfold SlicePure.keep
  by_cases n1 : Vanishes m x.1 y.1 V <;> by_cases n2 : Vanishes m y.1 z.1 W <;>
    simp_all [SlicePure.mul, SlicePure.keep]

theorem monomial_mul_of_ne {x y y' z : IdemState m k} {V W : ℕ → ℕ} (h : y ≠ y') :
    monomial S x y V * monomial S y' z W = 0 := by
  unfold monomial
  cases hu : PureElement.ofData (S := S) y' z W ∅ with
  | none => simp [ofOption]
  | some u =>
    exact ofData_mul_of_ne V ∅ u ((PureElement.states_of_ofData hu).1 ▸ h)

theorem idempotent_eq (x : IdemState m k) :
    (idempotent x : SliceAlgebra m k S) = monomial S x x fun _ => 0 :=
  congrArg ofOption (PureElement.ofData_self (S := S) (PureElement.idem x)).symm

theorem isWeight_zero (x : IdemState m k) : IsWeight x x fun _ => 0 :=
  ⟨fun t => by simp, fun t => by simp, fun _ _ => rfl⟩

/-- The state `y` arises from `x` by moving an occupied interval `i - 1` to the free interval
`i`. -/
def IsRightStep (i : ℕ) (x y : IdemState m k) : Prop :=
  1 ≤ i ∧ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1))

theorem isRightStep_iff {i : ℕ} {x y : IdemState m k} : IsRightStep i x y ↔
    1 ≤ i ∧ (i - 1 ∈ x.1 ∧ i ∉ x.1) ∧ (i - 1 ∉ y.1 ∧ i ∈ y.1) ∧
      ∀ t, t ≠ i - 1 → t ≠ i → (t ∈ x.1 ↔ t ∈ y.1) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨h2, h3⟩, ?_, fun t ht ht' => ?_⟩ <;> rw [h4] <;> simp <;> grind
  · rintro ⟨h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
    refine ⟨h1, h2, h3, Finset.ext fun t => ?_⟩
    have := h6 t
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases ht : t = i
    · simp [ht, h5]
    · by_cases ht' : t = i - 1
      · simp [ht', h4]
        omega
      · simp [ht, ht', this ht' ht]

theorem IsRightStep.isWeight {i : ℕ} {x y : IdemState m k} (h : IsRightStep i x y) :
    IsWeight x y (Pi.single i 1) ∧ IsWeight y x (Pi.single i 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm : i ≤ m := y.le i (by simp [h4])
  have key : ∀ u, countFrom y.1 u = countFrom x.1 u + if u = i then 1 else 0 := fun u => by
    rw [h4, countFrom_move h2 h3]
    split_ifs <;> omega
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩, ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩⟩
  all_goals first
    | rw [Pi.single_apply, if_neg (by omega)]
    | (rw [key, Pi.single_apply]; split_ifs <;> simp)

theorem pureOf_single (x y : IdemState m k) (i : ℕ) :
    (pureOf x y (Pi.single i 1) ∅ : SliceAlgebra m k S) = monomial S x y (Pi.single i 1) :=
  pureOf_eq _ _ _ _ _ fun t => by by_cases h : t = i <;> simp [h]

open Classical in
theorem leftShift_eq (i : ℕ) : (leftShift i : SliceAlgebra m k S) =
    ∑ u : IdemState m k, ∑ v : IdemState m k,
      if IsRightStep i v u then monomial S u v (Pi.single i 1) else 0 := by
  simp only [leftShift, pureOf_single]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => if_congr Iff.rfl rfl rfl

open Classical in
theorem rightShift_eq (i : ℕ) : (rightShift i : SliceAlgebra m k S) =
    ∑ u : IdemState m k, ∑ v : IdemState m k,
      if IsRightStep i u v then monomial S u v (Pi.single i 1) else 0 := by
  simp only [rightShift, pureOf_single]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => if_congr Iff.rfl rfl rfl

theorem IsRightStep.right_unique {i : ℕ} {x y z : IdemState m k} (h : IsRightStep i x y)
    (h' : IsRightStep i x z) : y = z :=
  Subtype.ext (h.2.2.2.trans h'.2.2.2.symm)

theorem IsRightStep.left_unique {i : ℕ} {x y z : IdemState m k} (h : IsRightStep i x z)
    (h' : IsRightStep i y z) : x = y := by
  rw [isRightStep_iff] at h h'
  refine Subtype.ext (Finset.ext fun t => ?_)
  have h1 := h.2.2.2 t
  have h2 := h'.2.2.2 t
  grind

/-- A shift, cut off at the state where it ends. -/
theorem leftShift_mul_idempotent {i : ℕ} {x y : IdemState m k} (h : IsRightStep i x y) :
    (leftShift i : SliceAlgebra m k S) * idempotent x = monomial S y x (Pi.single i 1) := by
  classical
  rw [leftShift_eq, idempotent_eq, Finset.sum_mul, Finset.sum_eq_single y, Finset.sum_mul,
    Finset.sum_eq_single x, if_pos h, monomial_mul h.isWeight.2 (isWeight_zero x)]
  · rfl
  · intro v _ hv
    split_ifs
    · exact monomial_mul_of_ne hv
    · exact zero_mul _
  · simp
  · intro u _ hu
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h'
    · by_cases hv : v = x
      · exact absurd (h.right_unique (hv ▸ h')).symm hu
      · exact monomial_mul_of_ne hv
    · exact zero_mul _
  · simp

theorem leftShift_mul_idempotent_eq_zero {i : ℕ} {x : IdemState m k}
    (h : ∀ y, ¬ IsRightStep i x y) : (leftShift i : SliceAlgebra m k S) * idempotent x = 0 := by
  classical
  rw [leftShift_eq, idempotent_eq, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h'
  · exact monomial_mul_of_ne fun hv => h u (hv ▸ h')
  · exact zero_mul _

theorem rightShift_mul_idempotent {i : ℕ} {x y : IdemState m k} (h : IsRightStep i y x) :
    (rightShift i : SliceAlgebra m k S) * idempotent x = monomial S y x (Pi.single i 1) := by
  classical
  rw [rightShift_eq, idempotent_eq, Finset.sum_mul, Finset.sum_eq_single y, Finset.sum_mul,
    Finset.sum_eq_single x, if_pos h, monomial_mul h.isWeight.1 (isWeight_zero x)]
  · rfl
  · intro v _ hv
    split_ifs
    · exact monomial_mul_of_ne hv
    · exact zero_mul _
  · simp
  · intro u _ hu
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with h'
    · by_cases hv : v = x
      · exact absurd (h.left_unique (hv ▸ h')).symm hu
      · exact monomial_mul_of_ne hv
    · exact zero_mul _
  · simp

theorem rightShift_mul_idempotent_eq_zero {i : ℕ} {x : IdemState m k}
    (h : ∀ y, ¬ IsRightStep i y x) : (rightShift i : SliceAlgebra m k S) * idempotent x = 0 := by
  classical
  rw [rightShift_eq, idempotent_eq, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h'
  · exact monomial_mul_of_ne fun hv => h u (hv ▸ h')
  · exact zero_mul _

/-- Complementary states move in opposite directions. -/
theorem IsRightStep.complement {i : ℕ} {x y : IdemState m k} (h : IsRightStep i x y) :
    IsRightStep i (complement y) (complement x) := by
  have hx := x.le
  have hy := y.le i (by simp [h.2.2.2])
  rw [isRightStep_iff] at h ⊢
  simp only [Published2.BorderedKnot.complement, Finset.mem_sdiff, Finset.mem_range]
  refine ⟨h.1, ⟨⟨by omega, h.2.2.1.1⟩, fun h' => h'.2 h.2.2.1.2⟩, ⟨fun h' => h'.2 h.2.1.1,
    ⟨by omega, h.2.1.2⟩⟩, fun t ht ht' => ?_⟩
  rw [h.2.2.2 t ht ht']

/-! ### Steps in either direction -/

/-- The states `x` and `y` differ by a step between the intervals `i - 1` and `i`. -/
def IsStep (i : ℕ) (x y : IdemState m k) : Prop :=
  IsRightStep i x y ∨ IsRightStep i y x

theorem IsStep.symm {i : ℕ} {x y : IdemState m k} (h : IsStep i x y) : IsStep i y x :=
  Or.symm h

theorem isStep_iff {i : ℕ} {x y : IdemState m k} : IsStep i x y ↔
    1 ≤ i ∧ (i - 1 ∈ x.1 ↔ i ∉ x.1) ∧ (i - 1 ∈ y.1 ↔ i ∈ x.1) ∧ (i ∈ y.1 ↔ i - 1 ∈ x.1) ∧
      ∀ t, t ≠ i - 1 → t ≠ i → (t ∈ x.1 ↔ t ∈ y.1) := by
  rw [IsStep, isRightStep_iff, isRightStep_iff]
  constructor
  · rintro (h | h)
    · exact ⟨h.1, by tauto, by tauto, by tauto, h.2.2.2⟩
    · exact ⟨h.1, by tauto, by tauto, by tauto, fun t ht ht' => (h.2.2.2 t ht ht').symm⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    by_cases h : i ∈ x.1
    · exact Or.inr ⟨h1, by tauto, by tauto, fun t ht ht' => (h5 t ht ht').symm⟩
    · exact Or.inl ⟨h1, by tauto, by tauto, h5⟩

theorem IsStep.unique {i : ℕ} {x y z : IdemState m k} (h : IsStep i x y) (h' : IsStep i x z) :
    y = z := by
  rw [isStep_iff] at h h'
  refine Subtype.ext (Finset.ext fun t => ?_)
  have h1 := h.2.2.2.2 t
  have h2 := h'.2.2.2.2 t
  grind

theorem IsStep.isWeight {i : ℕ} {x y : IdemState m k} (h : IsStep i x y) :
    IsWeight x y (Pi.single i 1) :=
  h.elim (fun h => h.isWeight.1) fun h => h.isWeight.2

theorem IsStep.complement {i : ℕ} {x y : IdemState m k} (h : IsStep i x y) :
    IsStep i (complement x) (complement y) :=
  h.symm.imp IsRightStep.complement IsRightStep.complement

/-- A state has a step at `i` when exactly one of the intervals `i - 1` and `i` is occupied. -/
theorem exists_isStep {i : ℕ} (hi : i ∈ Finset.Icc 1 m) {x : IdemState m k}
    (h : i - 1 ∈ x.1 ↔ i ∉ x.1) : ∃ y, IsStep i x y := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have hx := x.le
  have key : ∀ a b, a ∈ x.1 → b ∉ x.1 → b ≤ m →
      insert b (x.1.erase a) ∈ (Finset.range (m + 1)).powersetCard k := fun a b ha hb hbm => by
    refine Finset.mem_powersetCard.2 ⟨fun t ht => ?_, ?_⟩
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact Finset.mem_range.2 (by omega)
      · exact Finset.mem_range.2 (by have := hx t (Finset.mem_of_mem_erase ht); omega)
    · rw [Finset.card_insert_of_notMem (by simp [hb]), Finset.card_erase_add_one ha, x.card]
  by_cases hi' : i ∈ x.1
  · refine ⟨⟨_, key i (i - 1) hi' (by tauto) (by omega)⟩,
      isStep_iff.2 ⟨h1, h, ?_, ?_, ?_⟩⟩ <;> grind
  · refine ⟨⟨_, key (i - 1) i (by tauto) hi' (by omega)⟩,
      isStep_iff.2 ⟨h1, h, ?_, ?_, ?_⟩⟩ <;> grind

/-- Steps that do not touch commute. -/
theorem IsStep.comm {i j : ℕ} {x y z : IdemState m k} (hij : i + 1 < j ∨ j + 1 < i)
    (hj : j ∈ Finset.Icc 1 m) (h : IsStep i x y) (h' : IsStep j y z) :
    ∃ w, IsStep j x w ∧ IsStep i w z := by
  rw [isStep_iff] at h h'
  have e1 := h.2.2.2.2 (j - 1) (by omega) (by omega)
  have e2 := h.2.2.2.2 j (by omega) (by omega)
  obtain ⟨w, hw⟩ := exists_isStep hj (x := x) (by rw [e1, e2]; exact h'.2.1)
  refine ⟨w, hw, ?_⟩
  rw [isStep_iff] at hw ⊢
  have f1 := hw.2.2.2.2 (i - 1) (by omega) (by omega)
  have f2 := hw.2.2.2.2 i (by omega) (by omega)
  have g1 := h'.2.2.2.2 (i - 1) (by omega) (by omega)
  have g2 := h'.2.2.2.2 i (by omega) (by omega)
  refine ⟨h.1, by rw [← f1, ← f2]; exact h.2.1, by rw [← g1, ← f2]; exact h.2.2.1,
    by rw [← g2, ← f1]; exact h.2.2.2.1, fun t ht ht' => ?_⟩
  by_cases t1 : t = j - 1
  · rw [t1, hw.2.2.1, h'.2.2.1, e2]
  · by_cases t2 : t = j
    · rw [t2, hw.2.2.2.1, h'.2.2.2.1, e1]
    · rw [← hw.2.2.2.2 t t1 t2, h.2.2.2.2 t ht ht', h'.2.2.2.2 t t1 t2]

theorem monomial_eq_zero {x y : IdemState m k} (W : ℕ → ℕ) (h : ¬ Close x.1 y.1) :
    monomial S x y W = 0 := by
  rw [monomial, PureElement.ofData, dif_neg fun h' => h'.2.2.2.2 (Or.inl h)]
  rfl

/-- Two states are too far apart when one interval moves by two steps over free intervals. -/
theorem not_close {x z : Finset ℕ} {c : ℕ} (h1 : c + 1 ∉ x) (h2 : c + 2 ∉ x) (h3 : c + 2 ∈ z)
    (h : ∀ t, c + 3 ≤ t → (t ∈ x ↔ t ∈ z)) : ¬ Close x z := by
  intro hc
  have e1 : countFrom x (c + 1) = countFrom x (c + 2) + ind x (c + 1) :=
    countFrom_eq_succ_add_ind x (c + 1)
  have e2 : countFrom x (c + 2) = countFrom x (c + 3) + ind x (c + 2) :=
    countFrom_eq_succ_add_ind x (c + 2)
  have e3 : countFrom z (c + 2) = countFrom z (c + 3) + ind z (c + 2) :=
    countFrom_eq_succ_add_ind z (c + 2)
  have e4 : countFrom x (c + 3) = countFrom z (c + 3) := by
    unfold countFrom
    congr 2
    ext t
    simp only [Finset.mem_filter]
    constructor
    · exact fun a => ⟨(h t a.2).1 a.1, a.2⟩
    · exact fun a => ⟨(h t a.2).2 a.1, a.2⟩
  simp only [ind, h1, h2, h3, if_true, if_false] at e1 e2 e3
  have : countFrom z (c + 2) ≤ countFrom x (c + 1) := (hc (c + 1)).2
  omega

/-- Steps at neighbouring points lead too far, in one of the two complementary algebras. -/
theorem IsStep.far {i j : ℕ} {x y z : IdemState m k} (hij : i + 1 = j ∨ j + 1 = i)
    (h : IsStep i x y) (h' : IsStep j y z) :
    ¬ Close z.1 x.1 ∨ ¬ Close (Published2.BorderedKnot.complement z).1
      (Published2.BorderedKnot.complement x).1 := by
  have mx : ∀ t, t ∈ (Published2.BorderedKnot.complement x).1 ↔ t < m + 1 ∧ t ∉ x.1 := fun t => by
    simp [Published2.BorderedKnot.complement]
  have mz : ∀ t, t ∈ (Published2.BorderedKnot.complement z).1 ↔ t < m + 1 ∧ t ∉ z.1 := fun t => by
    simp [Published2.BorderedKnot.complement]
  have hx := x.le
  have hz := z.le
  rw [isStep_iff] at h h'
  obtain ⟨c, hc⟩ : ∃ c, i = c + 1 ∧ j = c + 2 ∨ i = c + 2 ∧ j = c + 1 := by
    rcases hij with hij | hij
    · exact ⟨i - 1, by omega⟩
    · exact ⟨j - 1, by omega⟩
  have hfar : ∀ t, c + 3 ≤ t → (t ∈ x.1 ↔ t ∈ z.1) := fun t ht =>
    (h.2.2.2.2 t (by omega) (by omega)).trans (h'.2.2.2.2 t (by omega) (by omega))
  have hfar' : ∀ t, c + 3 ≤ t → (t ∈ (Published2.BorderedKnot.complement x).1 ↔
      t ∈ (Published2.BorderedKnot.complement z).1) := fun t ht => by rw [mx, mz, hfar t ht]
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have a1 := h.2.2.2.2 (c + 2) (by omega) (by omega)
    have a2 := h'.2.2.2.2 c (by omega) (by omega)
    simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega] at h h'
    obtain ⟨-, b1, -, b3, -⟩ := h
    obtain ⟨-, d1, -, d3, -⟩ := h'
    by_cases hcx : c ∈ x.1
    · have f1 : c + 1 ∈ y.1 := b3.2 hcx
      exact Or.inl fun hc => not_close (b1.1 hcx) (fun f => d1.1 f1 (a1.1 f)) (d3.2 f1) hfar hc.symm
    · have f1 : c + 1 ∉ y.1 := fun f => hcx (b3.1 f)
      have f2 : c + 1 ∈ x.1 := by tauto
      have f3 : c + 2 ∈ x.1 := a1.2 (by tauto)
      refine Or.inr fun hc => not_close (fun f => ((mx _).1 f).2 f2) (fun f => ((mx _).1 f).2 f3)
        ((mz _).2 ⟨by have := hx _ f3; omega, fun f => f1 (d3.1 f)⟩) hfar' hc.symm
  · have a1 := h.2.2.2.2 c (by omega) (by omega)
    have a2 := h'.2.2.2.2 (c + 2) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega] at h h'
    obtain ⟨-, b1, b2, b3, -⟩ := h
    obtain ⟨-, d1, -, d3, -⟩ := h'
    by_cases hcx : c + 2 ∈ x.1
    · have f1 : c + 1 ∈ y.1 := b2.2 hcx
      exact Or.inl (not_close (fun f => absurd f1 (d1.1 (d3.1 f)))
        (fun f => absurd hcx (b1.1 (b3.1 (a2.2 f)))) hcx fun t ht => (hfar t ht).symm)
    · have f1 : c + 1 ∉ y.1 := fun f => hcx (b2.1 f)
      have f2 : c + 1 ∈ z.1 := d3.2 (d1.2 f1)
      have f3 : c + 2 ∈ z.1 := a2.1 (b3.2 (b1.2 hcx))
      exact Or.inr (not_close (fun f => ((mz _).1 f).2 f2) (fun f => ((mz _).1 f).2 f3)
        ((mx _).2 ⟨by have := hz _ f3; omega, hcx⟩) fun t ht => (hfar' t ht).symm)

/-- The variable of a point whose two intervals are free vanishes at the state. -/
theorem monomial_single_two_eq_zero {i : ℕ} (hi : i ∈ Finset.Icc 1 m) {x : IdemState m k}
    (h1 : i - 1 ∉ x.1) (h2 : i ∉ x.1) : monomial S x x (Pi.single i 2) = 0 := by
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hi
  rw [monomial, PureElement.ofData, dif_neg fun h' => h'.2.2.2.2 (Or.inr ⟨i - 1, i, by omega, h4,
    by simp [h1], by simp [h2], fun t ht ht' => ⟨rfl, by
      obtain rfl : t = i := by omega
      simp⟩⟩)]
  rfl

/-- The variable `U_i`, cut off at a state. -/
theorem varU_mul_idempotent {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (x : IdemState m k) :
    (varU i : SliceAlgebra m k S) * idempotent x = monomial S x x (Pi.single i 2) := by
  have h := sum_ofData_mul (S := S) (PureElement.idem x) (fun t => if t = i then 2 else 0) ∅
    (fun t => by split_ifs <;> simp) (support_point hi) (by simp) (by simp)
  rw [varU_eq_sum]
  refine h.trans (congrArg ofOption ?_)
  congr 1
  funext t
  by_cases ht : t = i <;> simp [ht, PureElement.idem]

/-! ### Elements that are not zero -/

theorem monomial_ne_zero {x y : IdemState m k} {W : ℕ → ℕ} (h : IsWeight x y W)
    (hv : ¬ Vanishes m x.1 y.1 W) : monomial S x y W ≠ 0 := by
  rw [monomial, PureElement.ofData, dif_pos ⟨h.min_le, h.parity, h.support, by simp, hv⟩]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem idempotent_ne_zero (x : IdemState m k) : (idempotent x : SliceAlgebra m k S) ≠ 0 :=
  Finsupp.single_ne_zero.2 one_ne_zero

theorem IsRightStep.close {i : ℕ} {x y : IdemState m k} (h : IsRightStep i x y) :
    Close x.1 y.1 := by
  intro a
  have key : ∀ u, countFrom y.1 u = countFrom x.1 u + if u = i then 1 else 0 := fun u => by
    rw [h.2.2.2, countFrom_move h.2.1 h.2.2.1]
    have := h.1
    split_ifs <;> omega
  have h3 := countFrom_eq_succ_add_ind x.1 a
  have h4 : 0 ≤ ind x.1 a := by unfold ind; split <;> norm_num
  rw [key, key]
  by_cases ha : a + 1 = i
  · have : ind x.1 a = 1 := if_pos (by have := h.2.1; rwa [← ha, Nat.add_sub_cancel] at this)
    rw [if_pos ha, if_neg (by omega)]
    omega
  · rw [if_neg ha]
    split_ifs <;> omega

/-- The terms of the shifts are not zero. -/
theorem IsStep.monomial_ne_zero {i : ℕ} {x y : IdemState m k} (h : IsStep i x y) :
    monomial S x y (Pi.single i 1) ≠ 0 := by
  refine Published2.BorderedKnot.monomial_ne_zero h.isWeight ?_
  rintro (hc | ⟨a, b, hab, -, -, -, hW⟩)
  · exact hc (h.elim IsRightStep.close fun h => h.close.symm)
  · have := (hW b hab le_rfl).2
    rw [Pi.single_apply] at this
    split at this <;> omega

/-- An element that is not zero has the value one under some linear form. -/
theorem exists_form {v : SliceAlgebra m k S} (hv : v ≠ 0) :
    ∃ c : Module.Dual SliceField (SliceAlgebra m k S), c v = 1 := by
  obtain ⟨c, hc⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff SliceField v).1 hv)
  exact ⟨c, (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ hc⟩

/-! ### Small algebras -/

theorem differential_one : differential (1 : SliceAlgebra m k S) = 0 := by
  rw [one_def, map_sum]
  exact Finset.sum_eq_zero fun x _ => differential_idem x

/-- Without exterior generators the differential of the algebra is zero. -/
theorem differential_eq_zero (a : SliceAlgebra m k ∅) : differential a = 0 := by
  induction a using induction_linear with
  | zero => rw [map_zero]
  | add a b h1 h2 => rw [map_add, h1, h2, add_zero]
  | single p r =>
    have h : p.gens = ∅ := Finset.subset_empty.1 (by simpa using p.gens_subset)
    rw [map_smul, differential_basisElem, h, Finset.sum_empty, smul_zero]

/-- The algebra of a state without intervals has no shifts. -/
theorem shift_eq_zero : (leftShift 1 : SliceAlgebra m 0 S) = 0 ∧
    (rightShift 1 : SliceAlgebra m 0 S) = 0 := by
  classical
  have h : ∀ x y : IdemState m 0, ¬ IsRightStep 1 x y := fun x y h => by
    have := Finset.card_eq_zero.1 x.card
    simpa [this] using h.2.1
  rw [leftShift_eq, rightShift_eq]
  exact ⟨Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => if_neg (h v u),
    Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => if_neg (h u v)⟩

/-- The variable vanishes at the state without intervals. -/
theorem varU_eq_zero : (varU 1 : SliceAlgebra 1 0 S) = 0 := by
  rw [← mul_one (varU 1), one_def, Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h : x.1 = ∅ := Finset.card_eq_zero.1 x.card
  exact (varU_mul_idempotent (by simp) x).trans
    (monomial_single_two_eq_zero (by simp) (by simp [h]) (by simp [h]))

theorem one_ne_zero_of_state (x : IdemState m k) : (1 : SliceAlgebra m k S) ≠ 0 := fun h =>
  idempotent_ne_zero (S := S) x (by rw [← one_mul (idempotent x), h, zero_mul])

theorem genC_ne_zero {j : ℕ} (hj : j ∈ S) (hj' : j ∈ Finset.Icc 1 m) (x : IdemState m k) :
    (genC j : SliceAlgebra m k S) ≠ 0 := by
  intro h
  have e := sum_ofData_mul (S := S) (PureElement.idem x) (fun _ => 0) {j} (fun t => by simp)
    (fun _ _ => rfl) (by simp_all) (Finset.disjoint_empty_right _)
  rw [← genC_eq_sum, h, zero_mul, PureElement.ofData, dif_pos] at e
  · exact Finsupp.single_ne_zero.2 one_ne_zero e.symm
  · exact ⟨fun t => by simp [PureElement.idem], fun t => by simp [PureElement.idem],
      fun _ _ => rfl, by simp_all [PureElement.idem], not_vanishes_zero m x.1⟩

/-- The state with both intervals of one point. -/
def fullState : IdemState 1 2 :=
  ⟨{0, 1}, by decide⟩

theorem varU_ne_zero : (varU 1 : SliceAlgebra 1 2 S) ≠ 0 := by
  intro h
  have e := varU_mul_idempotent (S := S) (i := 1) (by simp) fullState
  rw [h, zero_mul] at e
  refine monomial_ne_zero (S := S) (x := fullState) (y := fullState) (W := Pi.single 1 2)
    ⟨fun t => by simp, fun t => ?_, fun t ht => ?_⟩ ?_ e.symm
  · by_cases ht : t = 1 <;> simp [ht]
  · rw [Pi.single_apply, if_neg (by omega)]
  · rintro (hc | ⟨a, b, hab, hb, ha, -, -⟩)
    · exact hc (Close.refl _)
    · obtain rfl : a = 0 := by omega
      exact ha (by simp [fullState])

end Published2.BorderedKnot
