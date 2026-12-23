/-
The values of the characters of graded spaces.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The values of characters

A space with the action of a torus whose parts of one degree have finite dimension may have infinite
dimension.  Its character is a formal series.  It has a value in a field with the characters of the
axes if a Laurent polynomial takes it to a Laurent polynomial.

## Main definitions and results

* `Supplements.HilbertKTheory.HasCharacter q t h x`: the series with the coefficients `h` has the
  value `x`.
* `Supplements.HilbertKTheory.HasCharacter.unique`: it has at most one value.
-/

noncomputable section

namespace Supplements.HilbertKTheory

/-- Products of series with Laurent polynomials: `P` takes the coefficients of a series to those of
its product with `P`. -/
def mulSeries : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₐ[ℤ] Module.End ℤ (ℤ × ℤ → ℤ) :=
  AddMonoidAlgebra.lift ℤ _ (ℤ × ℤ)
    { toFun := fun v => LinearMap.funLeft ℤ ℤ fun w => w - v.toAdd
      map_one' := LinearMap.ext fun h => funext fun w => by simp [LinearMap.funLeft]
      map_mul' := fun u v => LinearMap.ext fun h => funext fun w => by
        simp [LinearMap.funLeft, sub_sub] }

theorem mulSeries_single (v : ℤ × ℤ) (c : ℤ) (h : ℤ × ℤ → ℤ) (w : ℤ × ℤ) :
    mulSeries (.single v c) h w = c * h (w - v) := by
  rw [mulSeries, AddMonoidAlgebra.lift_single]
  rfl

/-- The coefficients of a product of Laurent polynomials. -/
theorem mulSeries_coeff (P Q : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    mulSeries P Q.coeff = (P * Q).coeff := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' h h' => rw [map_add, LinearMap.add_apply, h, h', add_mul]; rfl
  | single v c =>
    funext w
    rw [mulSeries_single, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (w - v)]
    exact fun u _ => eq_sub_iff_add_eq'.symm

variable {K : Type*} [Field K] (q t : K)

/-- The value of a Laurent polynomial in the characters `q⁻¹` and `t⁻¹` of the functions `x` and
`y`. -/
def laurentValue : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₗ[ℤ] K :=
  (Finsupp.linearCombination ℤ fun w : ℤ × ℤ => q ^ (-w.1) * t ^ (-w.2)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem laurentValue_single (w : ℤ × ℤ) (c : ℤ) :
    laurentValue q t (.single w c) = c * (q ^ (-w.1) * t ^ (-w.2)) :=
  (Finsupp.linearCombination_single ℤ c w).trans (zsmul_eq_mul _ _)

variable {q t}

theorem laurentValue_mul (hq : q ≠ 0) (ht : t ≠ 0) (P Q : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    laurentValue q t (P * Q) = laurentValue q t P * laurentValue q t Q := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | single v c =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Q Q' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | single w d =>
      rw [AddMonoidAlgebra.single_mul_single, laurentValue_single, laurentValue_single,
        laurentValue_single, Prod.fst_add, Prod.snd_add, neg_add, neg_add, zpow_add₀ hq,
        zpow_add₀ ht, Int.cast_mul]
      ring

variable (q t) in
/-- The series `∑ h (a, b) * q ^ (-a) * t ^ (-b)` has the **value** `x`: its product with a Laurent
polynomial is a Laurent polynomial, and `x` is the quotient of their values. -/
def HasCharacter (h : ℤ × ℤ → ℤ) (x : K) : Prop :=
  ∃ P Q : AddMonoidAlgebra ℤ (ℤ × ℤ), laurentValue q t P ≠ 0 ∧ mulSeries P h = Q.coeff ∧
    x * laurentValue q t P = laurentValue q t Q

namespace HasCharacter

variable {h h' : ℤ × ℤ → ℤ} {x x' : K}

/-- A series has at most one value. -/
theorem unique (hq : q ≠ 0) (ht : t ≠ 0) (hx : HasCharacter q t h x)
    (hx' : HasCharacter q t h x') : x = x' := by
  obtain ⟨P, Q, hP, hPQ, hx⟩ := hx
  obtain ⟨P', Q', hP', hPQ', hx'⟩ := hx'
  have h1 : P' * Q = P * Q' := by
    refine AddMonoidAlgebra.ext (DFunLike.coe_injective ?_)
    rw [← mulSeries_coeff, ← mulSeries_coeff, ← hPQ, ← hPQ', ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have h2 := congrArg (laurentValue q t) h1
  rw [laurentValue_mul hq ht, laurentValue_mul hq ht, ← hx, ← hx'] at h2
  exact mul_right_cancel₀ (mul_ne_zero hP hP') (by linear_combination h2)

/-- The values of series with finitely many terms. -/
theorem of_finsupp (Q : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    HasCharacter q t Q.coeff (laurentValue q t Q) := by
  have h1 : laurentValue q t 1 = 1 := by
    rw [AddMonoidAlgebra.one_def, laurentValue_single]
    simp
  exact ⟨1, Q, by rw [h1]; exact one_ne_zero, by rw [map_one]; rfl, by rw [h1, mul_one]⟩

/-- A series has a value if a multiple of it has one. -/
theorem of_mulSeries (hq : q ≠ 0) (ht : t ≠ 0) {D : AddMonoidAlgebra ℤ (ℤ × ℤ)}
    (hD : laurentValue q t D ≠ 0) (hx : HasCharacter q t (mulSeries D h) x) :
    HasCharacter q t h (x / laurentValue q t D) := by
  obtain ⟨P, Q, hP, hPQ, hx⟩ := hx
  refine ⟨P * D, Q, ?_, by rw [map_mul, Module.End.mul_apply, hPQ], ?_⟩
  · rw [laurentValue_mul hq ht]
    exact mul_ne_zero hP hD
  · rw [laurentValue_mul hq ht, ← hx]
    field_simp

/-- The value of a multiple. -/
theorem mulSeries (hq : q ≠ 0) (ht : t ≠ 0) (hx : HasCharacter q t h x)
    (D : AddMonoidAlgebra ℤ (ℤ × ℤ)) :
    HasCharacter q t (mulSeries D h) (laurentValue q t D * x) := by
  obtain ⟨P, Q, hP, hPQ, hx⟩ := hx
  refine ⟨P, D * Q, hP, ?_, ?_⟩
  · rw [← mulSeries_coeff, ← hPQ, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
      ← map_mul, mul_comm]
  · rw [laurentValue_mul hq ht, ← hx, mul_assoc]

theorem add (hq : q ≠ 0) (ht : t ≠ 0) (hx : HasCharacter q t h x) (hx' : HasCharacter q t h' x') :
    HasCharacter q t (h + h') (x + x') := by
  obtain ⟨P, Q, hP, hPQ, hx⟩ := hx
  obtain ⟨P', Q', hP', hPQ', hx'⟩ := hx'
  refine ⟨P * P', P' * Q + P * Q', ?_, ?_, ?_⟩
  · rw [laurentValue_mul hq ht]
    exact mul_ne_zero hP hP'
  · rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, ← mulSeries_coeff, ← mulSeries_coeff,
      ← hPQ, ← hPQ', ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm]
  · rw [map_add, laurentValue_mul hq ht, laurentValue_mul hq ht, laurentValue_mul hq ht, ← hx,
      ← hx']
    ring

theorem smul (hx : HasCharacter q t h x) (c : ℤ) : HasCharacter q t (c • h) (c • x) := by
  obtain ⟨P, Q, hP, hPQ, hx⟩ := hx
  exact ⟨P, c • Q, hP, by rw [map_smul, hPQ]; rfl, by rw [map_smul, ← hx, smul_mul_assoc]⟩

theorem sum (hq : q ≠ 0) (ht : t ≠ 0) {ι : Type*} {s : Finset ι} {h : ι → ℤ × ℤ → ℤ} {x : ι → K}
    (hx : ∀ i ∈ s, HasCharacter q t (h i) (x i)) :
    HasCharacter q t (∑ i ∈ s, h i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using of_finsupp (q := q) (t := t) 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self i s)).add hq ht
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

end HasCharacter

end Supplements.HilbertKTheory

end
