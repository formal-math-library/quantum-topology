/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.MixedCorrections.Entries
import Canon.MatrixFactorization.Equivariant.Sections

/-!
# The unit on three strands has corrections that mix the copies

A basis on which the differential is the Koszul differential of the entries of `g` below the
diagonal has corrections with forms.  If none of them mixed the two copies of the Borel group, then
their entries would solve a system of equations between polynomials that has no solution.

## Main results

* `FurtherNotions.MixedCorrections.IsUnitBasis.exists_mixed`: a correction mixes the copies.
-/

noncomputable section

open MatrixFactorization FurtherTheory OblomkovRozansky MvPolynomial

namespace FurtherNotions.MixedCorrections

/-- The generator of the equation `u 1 0`. -/
abbrev g₁ : Root 3 1 := ⟨0, 0, 1, by decide⟩

/-- The generator of the equation `u 2 0`. -/
abbrev g₂ : Root 3 1 := ⟨0, 0, 2, by decide⟩

/-- The generator of the equation `u 2 1`. -/
abbrev g₃ : Root 3 1 := ⟨0, 1, 2, by decide⟩

/-- A sum over the sets of generators. -/
theorem sum_sets (f : Finset (Root 3 1) → ℂ) : ∑ B, f B = f ∅ + f {g₁} + f {g₂} + f {g₃} +
    f {g₁, g₂} + f {g₁, g₃} + f {g₂, g₃} + f {g₁, g₂, g₃} := by
  have hu : (Finset.univ : Finset (Finset (Root 3 1))) =
      {∅, {g₁}, {g₂}, {g₃}, {g₁, g₂}, {g₁, g₃}, {g₂, g₃}, {g₁, g₂, g₃}} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- A regular function that vanishes after multiplication with an entry of `u` vanishes. -/
theorem eq_zero_of_mul {f : ReducedPoint 3 → ℂ} (hf : f ∈ reducedRing 3) {i j : Fin 3}
    (h : ∀ v w, f (point v w) * v.val i j = 0) (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    f (point v w) = 0 := by
  obtain ⟨N, P, hP⟩ := exists_isNumerator hf
  have h1 : P * u i j = 0 := eq_zero_of_eval fun v w => by
    rw [map_mul, ← hP v w, eval_X, mul_right_comm]
    exact mul_eq_zero_of_left (h v w) _
  have h2 := hP v w
  rw [(mul_eq_zero.1 h1).resolve_right (X_ne_zero _), map_zero] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ v.det.ne_zero)

/-- Finitely many regular functions have numerators over one power of the determinant. -/
theorem exists_isNumerator_all {J : Type*} [Fintype J] {f : J → ReducedPoint 3 → ℂ}
    (hf : ∀ j, f j ∈ reducedRing 3) :
    ∃ N, ∃ P : J → Poly, ∀ j, IsNumerator (f j) (N + 1) (P j) := by
  classical
  choose N P hP using fun j => exists_isNumerator (hf j)
  refine ⟨∑ j, N j, fun j => P j * det ^ (∑ i ∈ Finset.univ.erase j, N i + 1), fun j => ?_⟩
  rw [← Finset.add_sum_erase _ N (Finset.mem_univ j), add_assoc]
  exact (hP j).mul_det _

/-- The derivative of an equation. -/
theorem lie_row {r : Root 3 2} {D : Derivation ℂ Poly Poly} (hr : IsFlow r D) (k : Root 3 1)
    (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    IsUnitBasis.lie r (row k) (pt v w) = eval (coords v.val w) (D (u k.col k.row)) := by
  have h := hr.lie (g_mem_reducedRing k.col k.row) (N := 0) (P := u k.col k.row)
    (fun v w => by simp [point_g, coords]) v w
  rw [pow_zero, mul_one] at h
  exact h

/-- The equation of a generator at the points `(E₁₁, u, Y)`. -/
theorem row_pt (k : Root 3 1) (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    row k (pt v w) = v.val k.col k.row :=
  rfl

namespace IsUnitBasis

variable {F : (reducedSpace 3).Point → ℂ} {X : MixedFactorization (reducedSpace 3) F}
  {e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier} {b : Root 3 1 → (reducedSpace 3).Point → ℂ}
  {χ₀ : StrongGroup Unit 3 2 → ℂˣ} {χ : Root 3 1 → StrongGroup Unit 3 2 → ℂˣ} {p₀ : ℕ}

/-- No correction with one form ends at `1`. -/
theorem entry_empty (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) (A : Finset (Root 3 1))
    (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : e.repr (X.diff {r} (pt v w) (e A)) ∅ = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact h.entry_self (Finset.singleton_ne_empty r) _ _
  · exact h.entry_of_card_lt r (by simpa using hA) v w

/-- The corrections with one form express the derivatives of the equations by the equations. -/
theorem lie_row_eq (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2) (k : Root 3 1)
    (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) : lie r (row k) (pt v w) =
      e.repr (X.diff {r} (pt v w) (e {k})) {g₁} * v.val 1 0 +
      e.repr (X.diff {r} (pt v w) (e {k})) {g₂} * v.val 2 0 +
      e.repr (X.diff {r} (pt v w) (e {k})) {g₃} * v.val 2 1 := by
  have h1 := h.lie_diff r (pt v w) {k} ∅
  have h2 : (fun y => e.repr (X.diff ∅ y (e {k})) ∅) = row k := funext fun y => by
    simp [h.diff, koszulCoeff]
  simp only [h2, h.entry_empty, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  rw [h1, sum_sets]
  simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt]

/-- The corrections with one form do not reach the first generator from other generators, or they do
not reach the third one. -/
theorem unreached (h : IsUnitBasis X e b χ₀ χ p₀) :
    (∀ r j v w, e.repr (X.diff {r} (pt v w) (e {j})) {g₁} = 0) ∨
      ∀ r j v w, e.repr (X.diff {r} (pt v w) (e {j})) {g₃} = 0 := by
  obtain ⟨level, hl⟩ := h.exists_level
  have hr : ∀ r : Root 3 2, ({r} : Finset (Root 3 2)) ≠ ∅ := Finset.singleton_ne_empty
  by_contra hno
  push Not at hno
  obtain ⟨⟨r, j, v, w, h1⟩, r', j', v', w', h3⟩ := hno
  replace h1 := hl _ (hr r) _ _ _ h1
  replace h3 := hl _ (hr r') _ _ _ h3
  have h2 : level {g₃} < level {g₂} := by
    let x : GL (Fin 3) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; 0, 1, 0; 1, 0, 1]
      (by simp [Matrix.det_fin_three])
    have e1 := h.lie_row_eq firstRoot g₃ x 0
    rw [lie_row isFlow_rightFirst, h.entry_self (hr _)] at e1
    refine hl _ (hr firstRoot) (pt x 0) _ _ fun h0 => ?_
    rw [h0] at e1
    simp [rightFirst, coords, x] at e1
  have hj : ∀ j : Root 3 1, j = g₁ ∨ j = g₂ ∨ j = g₃ := by decide
  rcases hj j with rfl | rfl | rfl <;> rcases hj j' with rfl | rfl | rfl <;> omega

/-- An entry of a correction that vanishes after multiplication with an entry of `u` vanishes. -/
theorem entry_eq_zero_of_mul (e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier) (r : Root 3 2)
    (A A' : Finset (Root 3 1)) (i j : Fin 3)
    (h : ∀ v w, e.repr (X.diff {r} (pt v w) (e A)) A' * v.val i j = 0) (v : GL (Fin 3) ℂ)
    (w : Fin 3 → ℂ) : e.repr (X.diff {r} (pt v w) (e A)) A' = 0 :=
  eq_zero_of_mul (entry_mem e {r} A A') h v w

/-- The corrections along a root that fixes `u 2 0`, between products of two generators. -/
theorem entry_pair (h : IsUnitBasis X e b χ₀ χ p₀) {r : Root 3 2} {D : Derivation ℂ Poly Poly}
    (hr : IsFlow r D) (hD : D (u 2 0) = 0) :
    (∀ v w, e.repr (X.diff {r} (pt v w) (e {g₁, g₂})) {g₁, g₃} = 0) ∧
      ∀ v w, e.repr (X.diff {r} (pt v w) (e {g₂, g₃})) {g₁, g₃} = 0 := by
  have hne : ({r} : Finset (Root 3 2)) ≠ ∅ := Finset.singleton_ne_empty r
  have hlie : ∀ c v w, lie r (fun y => c * row g₂ y) (pt v w) = 0 := fun c v w => by
    have h := hr.lie (Subalgebra.smul_mem _ (g_mem_reducedRing g₂.col g₂.row) c) (N := 0)
      (P := C c * u 2 0) (fun v w => by simp [point_g, coords]) v w
    rw [pow_zero, mul_one, Derivation.leibniz, hD, derivation_C] at h
    exact h.trans (by simp)
  -- the product of all generators
  have hT : ∀ v w, e.repr (X.diff {r} (pt v w) (e {g₂, g₃})) {g₁, g₃} * v.val 1 0 +
      e.repr (X.diff {r} (pt v w) (e {g₁, g₂})) {g₁, g₃} * v.val 2 1 = 0 := fun v w => by
    have h1 := h.lie_diff r (pt v w) {g₁, g₂, g₃} {g₁, g₃}
    have h2 : (fun y => e.repr (X.diff ∅ y (e {g₁, g₂, g₃})) {g₁, g₃}) = fun y => -1 * row g₂ y :=
      funext fun y => by simp +decide [h.diff, koszulCoeff, Forms.shuffle]
    rw [h2, hlie, sum_sets, sum_sets] at h1
    simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt] at h1
    rw [h.entry_of_card_lt r (A := {g₁, g₂, g₃}) (A' := {g₁}) (by decide),
      h.entry_of_card_lt r (A := {g₁, g₂, g₃}) (A' := {g₃}) (by decide), h.entry_self hne,
      h.entry_self hne] at h1
    linear_combination h1
  rcases h.unreached with hg | hg
  · have h12 := entry_eq_zero_of_mul e r {g₁, g₂} {g₁, g₃} 2 1 fun v w => by
      have h1 := h.lie_diff r (pt v w) {g₁, g₂} {g₁}
      have h2 : (fun y => e.repr (X.diff ∅ y (e {g₁, g₂})) {g₁}) = fun y => -1 * row g₂ y :=
        funext fun y => by simp +decide [h.diff, koszulCoeff, Forms.shuffle]
      rw [h2, hlie, sum_sets, sum_sets] at h1
      simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt, hg, h.entry_self hne,
        h.entry_empty] at h1
      rw [h.entry_of_card_lt r (A := {g₁, g₂, g₃}) (A' := {g₁}) (by decide)] at h1
      linear_combination h1
    refine ⟨h12, entry_eq_zero_of_mul e r {g₂, g₃} {g₁, g₃} 1 0 fun v w => ?_⟩
    have h1 := hT v w
    rwa [h12, zero_mul, add_zero] at h1
  · have h23 := entry_eq_zero_of_mul e r {g₂, g₃} {g₁, g₃} 1 0 fun v w => by
      have h1 := h.lie_diff r (pt v w) {g₂, g₃} {g₃}
      have h2 : (fun y => e.repr (X.diff ∅ y (e {g₂, g₃})) {g₃}) = fun y => 1 * row g₂ y :=
        funext fun y => by simp +decide [h.diff, koszulCoeff, Forms.shuffle]
      rw [h2, hlie, sum_sets, sum_sets] at h1
      simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt, hg, h.entry_self hne,
        h.entry_empty] at h1
      rw [h.entry_of_card_lt r (A := {g₁, g₂, g₃}) (A' := {g₃}) (by decide)] at h1
      linear_combination -h1
    refine ⟨entry_eq_zero_of_mul e r {g₁, g₂} {g₁, g₃} 2 1 fun v w => ?_, h23⟩
    have h1 := hT v w
    rwa [h23, zero_mul, zero_add] at h1

/-- Where no correction mixes two roots that fix `u 2 0`, the derivatives of their corrections on
`1` agree at one product of two generators. -/
theorem lie_entry_eq (h : IsUnitBasis X e b χ₀ χ p₀) {r s : Root 3 2}
    {D D' : Derivation ℂ Poly Poly} (hr : IsFlow r D) (hD : D (u 2 0) = 0) (hs : IsFlow s D')
    (hD' : D' (u 2 0) = 0) (hrs : r.copy < s.copy) (h0 : X.diff {r, s} = 0) (v : GL (Fin 3) ℂ)
    (w : Fin 3 → ℂ) :
    lie r (fun y => e.repr (X.diff {s} y (e ∅)) {g₁, g₃}) (pt v w) =
      lie s (fun y => e.repr (X.diff {r} y (e ∅)) {g₁, g₃}) (pt v w) := by
  have key : ∀ {r s : Root 3 2} {D : Derivation ℂ Poly Poly}, IsFlow s D → D (u 2 0) = 0 →
      ∑ B, e.repr (X.diff {r} (pt v w) (e ∅)) B * e.repr (X.diff {s} (pt v w) (e B)) {g₁, g₃} = 0 :=
    fun {r s D} hs hD => by
      have h1 := h.entry_pair hs hD
      rw [sum_sets, h1.1, h1.2, h.entry_self (Finset.singleton_ne_empty r),
        h.entry_self (Finset.singleton_ne_empty s), h.entry_of_odd r _ (A' := {g₁}) (by decide),
        h.entry_of_odd r _ (A' := {g₂}) (by decide), h.entry_of_odd r _ (A' := {g₃}) (by decide),
        h.entry_of_odd r _ (A' := {g₁, g₂, g₃}) (by decide)]
      ring
  have h1 := h.lie_correction hrs h0 (pt v w) ∅ {g₁, g₃}
  rw [key hs hD', key hr hD, sub_zero] at h1
  exact sub_eq_zero.1 h1

/-- The derivative of the first function of the second column. -/
theorem lie_first (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2)
    (hg : ∀ j v w, e.repr (X.diff {r} (pt v w) (e {j})) {g₁} = 0) (v : GL (Fin 3) ℂ)
    (w : Fin 3 → ℂ) : lie r (b g₁) (pt v w) =
      -(e.repr (X.diff {r} (pt v w) (e ∅)) {g₁, g₂} * v.val 2 0) -
        e.repr (X.diff {r} (pt v w) (e ∅)) {g₁, g₃} * v.val 2 1 := by
  have h1 := h.lie_diff r (pt v w) ∅ {g₁}
  have h2 : (fun y => e.repr (X.diff ∅ y (e ∅)) {g₁}) = b g₁ :=
    funext fun y => by simp +decide [h.diff, koszulCoeff, Forms.shuffle]
  rw [h2, sum_sets, sum_sets] at h1
  simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt, hg,
    h.entry_self (Finset.singleton_ne_empty r)] at h1
  rw [h1]
  ring

/-- The derivative of the third function of the second column. -/
theorem lie_third (h : IsUnitBasis X e b χ₀ χ p₀) (r : Root 3 2)
    (hg : ∀ j v w, e.repr (X.diff {r} (pt v w) (e {j})) {g₃} = 0) (v : GL (Fin 3) ℂ)
    (w : Fin 3 → ℂ) : lie r (b g₃) (pt v w) =
      e.repr (X.diff {r} (pt v w) (e ∅)) {g₂, g₃} * v.val 2 0 +
        e.repr (X.diff {r} (pt v w) (e ∅)) {g₁, g₃} * v.val 1 0 := by
  have h1 := h.lie_diff r (pt v w) ∅ {g₃}
  have h2 : (fun y => e.repr (X.diff ∅ y (e ∅)) {g₃}) = b g₃ :=
    funext fun y => by simp +decide [h.diff, koszulCoeff, Forms.shuffle]
  rw [h2, sum_sets, sum_sets] at h1
  simp +decide [h.diff, koszulCoeff, Forms.shuffle, row_pt, hg,
    h.entry_self (Finset.singleton_ne_empty r)] at h1
  rw [h1]
  ring

/-- The two columns have the potential as product. -/
theorem sum_mul_eq (h : IsUnitBasis X e b χ₀ χ p₀) (z : (reducedSpace 3).Point) :
    row g₁ z * b g₁ z + row g₂ z * b g₂ z + row g₃ z * b g₃ z = F z := by
  have h1 := congrArg (fun v => e.repr v ∅)
    (diff_diff_empty X (const_mem_regularMaps (R := (reducedSpace 3).ring) (e ∅)) z)
  simp only [repr_apply e (X.diff ∅ z) (X.diff ∅ z (e ∅)), sum_sets] at h1
  simp +decide [h.diff, koszulCoeff, Forms.shuffle] at h1
  linear_combination h1

end IsUnitBasis

/-- The numerator of the potential at the points `(E₁₁, u, Y)`. -/
theorem potential_pt (v : GL (Fin 3) ℂ) (w : Fin 3 → ℂ) :
    reducedPotential 3 (pt v w) * v.val.det = eval (coords v.val w) potentialNum := by
  have h1 : (v⁻¹).val = (v.val.det)⁻¹ • v.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
  show (Matrix.single 1 1 1 * (v.val * !![0, w 0, w 1; 0, 0, w 2; 0, 0, 0] * (v⁻¹).val)).trace *
    v.val.det = _
  have hd : v.val.det ≠ 0 := v.det.ne_zero
  rw [h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ hd, one_mul, Matrix.adjugate_fin_three]
  simp [potentialNum, coords, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply]
  ring

theorem eval_u (v : Matrix (Fin 3) (Fin 3) ℂ) (w : Fin 3 → ℂ) (i j : Fin 3) :
    eval (coords v w) (u i j) = v i j := by
  simp [coords]

/-- Functions that agree at the points `(E₁₁, u, Y)` have the same numerator. -/
theorem IsNumerator.eq {f g : ReducedPoint 3 → ℂ} {N : ℕ} {P Q : Poly} (hf : IsNumerator f N P)
    (hg : IsNumerator g N Q) (h : ∀ v w, f (point v w) = g (point v w)) : P = Q :=
  sub_eq_zero.1 <| eq_zero_of_eval fun v w => by rw [map_sub, ← hf, ← hg, h, sub_self]

variable {X : MixedFactorization (reducedSpace 3) fun z => -reducedPotential 3 z}
  {e : Module.Basis (Finset (Root 3 1)) ℂ X.carrier} {b : Root 3 1 → (reducedSpace 3).Point → ℂ}
  {χ₀ : StrongGroup Unit 3 2 → ℂˣ} {χ : Root 3 1 → StrongGroup Unit 3 2 → ℂˣ} {p₀ : ℕ}

/-- **The unit on three strands has a correction that mixes the copies.** -/
theorem IsUnitBasis.exists_mixed (h : IsUnitBasis X e b χ₀ χ p₀) :
    X.diff {leftRoot, firstRoot} ≠ 0 ∨ X.diff {leftRoot, secondRoot} ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨N, P, hP⟩ := exists_isNumerator_all
    (f := fun (j : Finset (Root 3 2) × Finset (Root 3 1)) z => e.repr (X.diff j.1 z (e ∅)) j.2)
    fun j => entry_mem e j.1 ∅ j.2
  have hbe : ∀ k, (fun y => e.repr (X.diff ∅ y (e ∅)) {k}) = b k := fun k => funext fun y => by
    simp [h.diff, koszulCoeff]
  have hbm : ∀ k, b k ∈ reducedRing 3 := fun k => hbe k ▸ entry_mem e ∅ ∅ {k}
  have hb : ∀ k, IsNumerator (b k) (N + 1) (P (∅, {k})) := fun k => hbe k ▸ hP (∅, {k})
  have hl : leftTop (u 2 0) = 0 := by simp [leftTop]
  have h1 : rightFirst (u 2 0) = 0 := by simp [rightFirst]
  have h2 : rightSecond (u 2 0) = 0 := by simp [rightSecond]
  have hF : u 1 0 * P (∅, {g₁}) + u 2 0 * P (∅, {g₂}) + u 2 1 * P (∅, {g₃}) =
      -(det ^ N * potentialNum) := sub_eq_zero.1 <| eq_zero_of_eval fun v w => by
    have e0 := h.sum_mul_eq (pt v w)
    have e1 := potential_pt v w
    have e2 : ∀ k, b k (pt v w) * v.val.det ^ (N + 1) = _ := fun k => hb k v w
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, ← e2, ← e1, eval_det, eval_u]
    simp only [row_pt] at e0
    linear_combination v.val.det ^ (N + 1) * e0
  have hc₁ : leftTop (P ({firstRoot}, {g₁, g₃})) = rightFirst (P ({leftRoot}, {g₁, g₃})) :=
    (isFlow_leftTop.lie (entry_mem e _ _ _) (hP ({firstRoot}, {g₁, g₃}))).eq
      (isFlow_rightFirst.lie (entry_mem e _ _ _) (hP ({leftRoot}, {g₁, g₃})))
      (h.lie_entry_eq isFlow_leftTop hl isFlow_rightFirst h1 (by decide) hno.1)
  have hc₂ : leftTop (P ({secondRoot}, {g₁, g₃})) = rightSecond (P ({leftRoot}, {g₁, g₃})) :=
    (isFlow_leftTop.lie (entry_mem e _ _ _) (hP ({secondRoot}, {g₁, g₃}))).eq
      (isFlow_rightSecond.lie (entry_mem e _ _ _) (hP ({leftRoot}, {g₁, g₃})))
      (h.lie_entry_eq isFlow_leftTop hl isFlow_rightSecond h2 (by decide) hno.2)
  rcases h.unreached with hg | hg
  · have key : ∀ {r D}, IsFlow r D → D (P (∅, {g₁})) =
        u 2 0 * -P ({r}, {g₁, g₂}) + u 2 1 * -P ({r}, {g₁, g₃}) := fun {r D} hr =>
      sub_eq_zero.1 <| eq_zero_of_eval fun v w => by
        have e1 : lie r (b g₁) (pt v w) * v.val.det ^ (N + 1) = _ :=
          hr.lie (hbm g₁) (hb g₁) v w
        have e2 : ∀ A, e.repr (X.diff {r} (pt v w) (e ∅)) A * v.val.det ^ (N + 1) = _ :=
          fun A => hP ({r}, A) v w
        rw [h.lie_first r (hg r)] at e1
        simp only [map_sub, map_add, map_mul, map_neg, ← e1, ← e2, eval_u]
        ring
    exact false_of_first hF (key isFlow_leftTop) (key isFlow_rightFirst) (key isFlow_rightSecond)
      (by rw [map_neg, map_neg, hc₁]) (by rw [map_neg, map_neg, hc₂])
  · have key : ∀ {r D}, IsFlow r D → D (P (∅, {g₃})) =
        u 2 0 * P ({r}, {g₂, g₃}) + u 1 0 * P ({r}, {g₁, g₃}) := fun {r D} hr =>
      sub_eq_zero.1 <| eq_zero_of_eval fun v w => by
        have e1 : lie r (b g₃) (pt v w) * v.val.det ^ (N + 1) = _ :=
          hr.lie (hbm g₃) (hb g₃) v w
        have e2 : ∀ A, e.repr (X.diff {r} (pt v w) (e ∅)) A * v.val.det ^ (N + 1) = _ :=
          fun A => hP ({r}, A) v w
        rw [h.lie_third r (hg r)] at e1
        simp only [map_sub, map_add, map_mul, ← e1, ← e2, eval_u]
        ring
    exact false_of_second (b₁ := P (∅, {g₂})) (b₂ := P (∅, {g₁})) (by rw [← hF]; ring)
      (key isFlow_leftTop) (key isFlow_rightFirst) (key isFlow_rightSecond) hc₁ hc₂

end FurtherNotions.MixedCorrections
