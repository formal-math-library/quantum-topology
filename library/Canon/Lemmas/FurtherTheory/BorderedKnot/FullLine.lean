/-
Differential modules over the line whose intervals are all occupied.
-/
import Canon.BorderedKnot.SliceAlgebra
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Linarith

/-!
# The line whose intervals are all occupied

When every interval of a line is occupied, the algebra is the polynomial algebra on the variables of
its points with the exterior generators of the upward points adjoined.  We give the action on a free
module of rank two over `F[v]`, with basis `x`, `y` and differential `x ↦ v ^ 2 y`.

## Main definitions

* `FurtherTheory.FullLine.act`: the variables at the points in `I` act by `v ^ 2` and the others by
  zero, and the exterior generators at the points in `J` send `x` to `y`.
* `FurtherTheory.FullLine.diff`: the differential.

## Main results

* `FurtherTheory.FullLine.act_assoc`, `FurtherTheory.FullLine.act_leibniz`: the laws of a module.
* `FurtherTheory.FullLine.of_coeff_act`, `FurtherTheory.FullLine.gradings`: its gradings.
-/

namespace FurtherTheory.FullLine

open BorderedKnot SliceAlgebra SliceState Polynomial

variable {m : ℕ} {S : Finset ℕ}

/-- The state in which every interval is occupied. -/
def full : IdemState m (m + 1) := ⟨Finset.range (m + 1), by simp⟩

/-- There is no other state. -/
theorem state_eq (x y : IdemState m (m + 1)) : x = y := by
  have h : ∀ z : IdemState m (m + 1), z.1 = Finset.range (m + 1) := fun z =>
    Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.1 z.2).1 (by simp [z.card])
  exact Subtype.ext ((h x).trans (h y).symm)

/-- No weight vanishes when every interval is occupied. -/
theorem not_vanishes (x y : IdemState m (m + 1)) (W : ℕ → ℕ) : ¬ Vanishes m x.1 y.1 W := by
  obtain rfl := state_eq x y
  have hx : x.1 = Finset.range (m + 1) :=
    Finset.eq_of_subset_of_card_le (Finset.mem_powersetCard.1 x.2).1 (by simp [x.card])
  rintro (h | ⟨i, j, hij, hj, hi, -, -⟩)
  · exact h (Close.refl _)
  · exact hi (by simp [hx]; omega)

/-- Pure elements without a common exterior generator have a product. -/
theorem exists_mul {a b : PureElement m (m + 1) S} (h : Disjoint a.gens b.gens) :
    ∃ r, PureElement.mul a b = some r := by
  have hr := PureElement.map_mul a b
  rw [SlicePure.mul, if_pos ⟨congrArg Subtype.val (state_eq a.right b.left), h⟩, SlicePure.keep]
    at hr
  erw [if_neg (not_vanishes a.left b.right _)] at hr
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 hr
  exact ⟨r, hr⟩

open Classical in
/-- The factor of a monomial: `v ^ 2` for each variable at a point of `I`, zero for the others. -/
noncomputable def factor (I : Finset ℕ) (W : ℕ → ℕ) : (ZMod 2)[X] :=
  if ∀ t ∉ I, W t = 0 then X ^ ∑ t ∈ I, W t else 0

theorem factor_add (I : Finset ℕ) (V W : ℕ → ℕ) :
    factor I (fun t => V t + W t) = factor I V * factor I W := by
  unfold factor
  have h : (∀ t ∉ I, V t + W t = 0) ↔ (∀ t ∉ I, V t = 0) ∧ ∀ t ∉ I, W t = 0 := by
    simp only [add_eq_zero]
    exact forall₂_and
  rw [Finset.sum_add_distrib, pow_add]
  by_cases hV : ∀ t ∉ I, V t = 0 <;> by_cases hW : ∀ t ∉ I, W t = 0
  · rw [if_pos (h.2 ⟨hV, hW⟩), if_pos hV, if_pos hW]
  · rw [if_neg fun e => hW (h.1 e).2, if_neg hW, mul_zero]
  · rw [if_neg fun e => hV (h.1 e).1, if_neg hV, zero_mul]
  · rw [if_neg fun e => hV (h.1 e).1, if_neg hV, zero_mul]

theorem coeff_factor {I : Finset ℕ} {W : ℕ → ℕ} {n : ℕ} (h : (factor I W).coeff n ≠ 0) :
    (∀ t ∉ I, W t = 0) ∧ n = ∑ t ∈ I, W t := by
  unfold factor at h
  split at h
  · refine ⟨‹_›, ?_⟩
    by_contra hn
    exact h (by rw [coeff_X_pow, if_neg hn])
  · exact absurd (coeff_zero n) h

open Classical in
/-- The action of a product of exterior generators: the identity for none, `x ↦ y` for a single one
at a point of `J`, and zero otherwise. -/
noncomputable def step (J K : Finset ℕ) (x : Bool) : Bool →₀ (ZMod 2)[X] :=
  if K = ∅ then Finsupp.single x 1
  else if x = false ∧ ∃ j ∈ J, K = {j} then Finsupp.single true 1 else 0

theorem step_step (J K L : Finset ℕ) (x : Bool) :
    ((step J K x).sum fun y r => r • step J L y) =
      if Disjoint K L then step J (K ∪ L) x else 0 := by
  by_cases hK : K = ∅
  · simp [step, hK]
  by_cases hL : L = ∅
  · by_cases h : x = false ∧ ∃ j ∈ J, K = {j} <;> simp [step, hK, hL, h]
  · have h1 : ((step J K x).sum fun y r => r • step J L y) = 0 := by
      by_cases h : x = false ∧ ∃ j ∈ J, K = {j} <;> simp [step, hK, hL, h]
    rw [h1]
    split
    · rename_i hd
      rw [step, if_neg (by simp [hK]), if_neg]
      rintro ⟨-, j, -, hj⟩
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hK
      obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hL
      have h1 : s ∈ K ∪ L := Finset.mem_union_left _ hs
      have h2 : t ∈ K ∪ L := Finset.mem_union_right _ ht
      rw [hj, Finset.mem_singleton] at h1 h2
      subst h1 h2
      exact Finset.disjoint_left.1 hd hs ht
    · rfl

/-- On a vector `x` and a second vector `y`, the variables of the points in `I` act by `v ^ 2`, all
others by zero, and the exterior generators of those in `J` send `x` to `y`. -/
noncomputable def act (I J : Finset ℕ) (x : Bool) (a : PureElement m (m + 1) S) :
    Bool →₀ (ZMod 2)[X] :=
  factor I a.weight • step J a.gens x

/-- The differential `x ↦ v ^ 2 y`. -/
noncomputable def diff (x : Bool) : Bool →₀ (ZMod 2)[X] :=
  if x then 0 else Finsupp.single true (X ^ 2)

variable {I J : Finset ℕ}

theorem act_assoc (x : Bool) (a b : PureElement m (m + 1) S) :
    ((act I J x a).sum fun y r => r • act I J y b) =
      extend (act I J x) (basisElem a * basisElem b) := by
  have h : ((act I J x a).sum fun y r => r • act I J y b) =
      (factor I a.weight * factor I b.weight) •
        (step J a.gens x).sum fun y r => r • step J b.gens y := by
    rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [act, act, Finsupp.smul_apply, smul_eq_mul, smul_smul, smul_smul, mul_right_comm]
  rw [h, step_step, mul_def, mulHom_basisElem]
  split
  · rename_i hd
    obtain ⟨r, hr⟩ := exists_mul hd
    obtain ⟨-, -, -, -, hw, hg⟩ := PureElement.of_mul_eq_some hr
    rw [hr, ofOption, extend_basisElem, act, hw, factor_add, hg]
  · rename_i hd
    rw [PureElement.mul, if_neg fun e => hd e.2, ofOption, map_zero, smul_zero]

theorem act_idem (x : Bool) (s : IdemState m (m + 1)) :
    act I J x (PureElement.idem s : PureElement m (m + 1) S) = Finsupp.single x 1 := by
  simp [act, factor, step, PureElement.idem]

/-- Derivatives act by zero when no point of `I` is upward. -/
theorem act_differential (hI : Disjoint I S) (x : Bool) (a : PureElement m (m + 1) S) :
    extend (act I J x) (differential (basisElem a)) = 0 := by
  rw [differential, extend_basisElem, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  cases hd : PureElement.deriv j a with
  | none => rw [ofOption, map_zero]
  | some u =>
    rw [ofOption, extend_basisElem, act, factor, if_neg, zero_smul]
    intro h
    have h0 := h j fun h => Finset.disjoint_left.1 hI h (Finset.mem_inter.1 (a.gens_subset hj)).1
    unfold PureElement.deriv PureElement.ofData at hd
    rw [if_pos hj] at hd
    split at hd <;> cases hd
    simp [SlicePure.raise] at h0

theorem act_leibniz (hI : Disjoint I S) (x : Bool) (a : PureElement m (m + 1) S) :
    ((diff x).sum fun y r => r • act I J y a) + extend (act I J x) (differential (basisElem a)) =
      (act I J x a).sum fun y r => r • diff y := by
  rw [act_differential hI, add_zero]
  by_cases ha : a.gens = ∅
  · cases x <;> simp [diff, act, step, ha, mul_comm]
  · cases x <;> by_cases h : ∃ j ∈ J, a.gens = {j} <;> simp [diff, act, step, ha, h]

/-- When one vector occurs in the product of another with a pure element. -/
theorem of_coeff_act {x y : Bool} {a : PureElement m (m + 1) S} {n : ℕ}
    (h : (act I J x a y).coeff n ≠ 0) : (∀ t ∉ I, a.weight t = 0) ∧ n = ∑ t ∈ I, a.weight t ∧
      (a.gens = ∅ ∧ y = x ∨ x = false ∧ y = true ∧ ∃ j ∈ J, a.gens = {j}) := by
  rw [act, Finsupp.smul_apply, smul_eq_mul] at h
  have h1 : ∀ z, (factor I a.weight * Finsupp.single z (1 : (ZMod 2)[X]) y).coeff n ≠ 0 →
      y = z ∧ (factor I a.weight).coeff n ≠ 0 := fun z hz => by
    by_cases e : y = z
    · subst e
      exact ⟨rfl, by simpa using hz⟩
    · rw [Finsupp.single_eq_of_ne e, mul_zero, coeff_zero] at hz
      exact absurd rfl hz
  unfold step at h
  split at h
  · obtain ⟨h2, h3⟩ := h1 _ h
    exact ⟨(coeff_factor h3).1, (coeff_factor h3).2, .inl ⟨‹_›, h2⟩⟩
  · split at h
    · rename_i hx
      obtain ⟨h2, h3⟩ := h1 _ h
      exact ⟨(coeff_factor h3).1, (coeff_factor h3).2, .inr ⟨hx.1, h2, hx.2⟩⟩
    · simp at h

/-- The gradings of a pure element whose weight lies in `I`. -/
theorem gradings (hI : Disjoint I S) {a : PureElement m (m + 1) S}
    (ha : ∀ t ∉ I, a.weight t = 0) : a.maslov = -a.gens.card ∧
      a.alexander = ((∑ t ∈ I, a.weight t : ℕ) : ℚ) / 2 - a.gens.card := by
  have hS : ∀ t ∈ S, a.weight t = 0 := fun t ht =>
    ha t fun h => Finset.disjoint_left.1 hI h ht
  have hg : ∀ t ∈ a.gens, t ∈ S ∧ t ∈ Finset.Icc 1 m := fun t ht =>
    Finset.mem_inter.1 (a.gens_subset ht)
  constructor
  · have h : ∑ t ∈ S ∩ Finset.Icc 1 m, (a.totalWeight t : ℤ) = 2 * a.gens.card := by
      rw [← Finset.sum_subset a.gens_subset]
      · rw [Finset.sum_congr rfl fun t ht => show (a.totalWeight t : ℤ) = 2 by
          simp [PureElement.totalWeight, hS t (hg t ht).1, ht]]
        simp [mul_comm]
      · intro t ht ht'
        simp [PureElement.totalWeight, hS t (Finset.mem_inter.1 ht).1, ht']
    rw [PureElement.maslov, h]
    ring
  · have h : ∀ t ∈ Finset.Icc 1 m, (if t ∈ S then -1 else 1) * ((a.totalWeight t : ℚ) / 2) =
        (a.weight t : ℚ) / 2 - if t ∈ a.gens then 1 else 0 := fun t _ => by
      by_cases ht : t ∈ a.gens
      · simp [PureElement.totalWeight, hS t (hg t ht).1, ht, (hg t ht).1]
      · by_cases hS' : t ∈ S <;> simp [PureElement.totalWeight, ht, hS', hS]
    rw [PureElement.alexander, Finset.sum_congr rfl h, Finset.sum_sub_distrib,
      Finset.sum_ite_mem, Finset.inter_eq_right.2 fun t ht => (hg t ht).2, ← Finset.sum_div]
    have h1 : ∑ t ∈ Finset.Icc 1 m, (a.weight t : ℚ) = ∑ t ∈ I, (a.weight t : ℚ) := by
      refine Finset.sum_congr_of_eq_on_inter (fun t _ ht => by rw [ha t ht, Nat.cast_zero])
        (fun t _ ht => ?_) fun _ _ _ => rfl
      rw [a.support t (by simp at ht; omega), Nat.cast_zero]
    simp [h1]

/-- The action respects the gradings in which `x` has bidegree `(1, 1)` and `y` bidegree zero. -/
theorem act_graded (hI : Disjoint I S) {x y : Bool} {a : PureElement m (m + 1) S} {n : ℕ}
    (h : (act I J x a y).coeff n ≠ 0) :
    (if y then 0 else 1 : ℤ) = (if x then 0 else 1) + a.maslov ∧
      (if y then 0 else 1 : ℚ) + n / 2 = (if x then 0 else 1) + a.alexander := by
  obtain ⟨ha, hn, h⟩ := of_coeff_act h
  rw [(gradings hI ha).1, (gradings hI ha).2, ← hn]
  obtain ⟨hg, rfl⟩ | ⟨rfl, rfl, j, -, hg⟩ := h
  · simp [hg]
  · simp [hg]

/-- The differential respects the same gradings. -/
theorem diff_graded {x y : Bool} {n : ℕ} (h : (diff x y).coeff n ≠ 0) :
    (if y then 0 else 1 : ℤ) = (if x then 0 else 1) - 1 ∧
      (if y then 0 else 1 : ℚ) + n / 2 = if x then 0 else 1 := by
  cases x <;> cases y <;> simp [diff, coeff_X_pow] at h ⊢
  simp [h]

/-- The variable of a point. -/
def pointU (i : ℕ) (hi : i ∈ Finset.Icc 1 m) : PureElement m (m + 1) S where
  left := full
  right := full
  weight t := if t = i then 2 else 0
  gens := ∅
  min_le t := by split <;> simp
  parity t := by split <;> simp
  support t ht := if_neg fun e => by simp at hi; omega
  gens_subset := Finset.empty_subset _
  not_vanishes := not_vanishes _ _ _

/-- The exterior generator of an upward point. -/
def pointC (j : ℕ) (hj : j ∈ S ∩ Finset.Icc 1 m) : PureElement m (m + 1) S where
  left := full
  right := full
  weight _ := 0
  gens := {j}
  min_le _ := by simp
  parity _ := by simp
  support _ _ := rfl
  gens_subset := Finset.singleton_subset_iff.2 hj
  not_vanishes := not_vanishes _ _ _

/-- The variables at the points in `I` act by `v ^ 2`. -/
theorem coeff_act_pointU {i : ℕ} (hi : i ∈ Finset.Icc 1 m) (hI : i ∈ I) (x : Bool) :
    (act I J x (pointU i hi : PureElement m (m + 1) S) x).coeff 2 ≠ 0 := by
  have h : ∀ t ∉ I, t ≠ i := fun t ht e => ht (e ▸ hI)
  simp +contextual [act, factor, step, pointU, h, hI]

/-- The exterior generators at the points in `J` send `x` to `y`. -/
theorem coeff_act_pointC {j : ℕ} (hj : j ∈ S ∩ Finset.Icc 1 m) (hJ : j ∈ J) :
    (act I J false (pointC j hj) true).coeff 0 ≠ 0 := by
  simp [act, factor, step, pointC, hJ]

/-- The differential sends `x` to `v ^ 2 y`. -/
theorem coeff_diff : (diff false true).coeff 2 ≠ 0 := by
  simp [diff]

theorem of_coeff_diff {x y : Bool} {n : ℕ} (h : (diff x y).coeff n ≠ 0) :
    x = false ∧ y = true ∧ n = 2 := by
  cases x <;> cases y <;> simp [diff, coeff_X_pow] at h ⊢
  exact h

end FurtherTheory.FullLine
