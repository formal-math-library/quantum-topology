/-
Values of series on a torus.
-/
import Canon.Lemmas.FurtherNotions.TransferMatrix.TorusFraction
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Values of series on a torus

A series `∑_λ u^λ T_λ` that expands a fraction `A / B` of finite sums has the value `A(u) / B(u)` at
the points `u` of the torus with `B(u) ≠ 0`, whatever `A` and `B` are.

## Main definitions

* `FurtherNotions.TransferMatrix.IsTorusValue`: the value of a series at a point of the torus.

## Main statements

* `FurtherNotions.TransferMatrix.isTorusValue_unique`: there is at most one.
* `FurtherNotions.TransferMatrix.isTorusValue_add`, `isTorusValue_sum`, `isTorusValue_map`: sums and
  linear images.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace FurtherNotions.TransferMatrix

variable {I : Type} [Fintype I] {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `X` is the value at `u` of the series `T = ∑_λ u^λ T_λ`, read as a fraction: `B T = A` for
finite sums `A` and `B` with `B(u) ≠ 0`, and `B(u) X = A(u)`. -/
def IsTorusValue (T : (I → ℤ) → M) (u : I → ℂˣ) (X : M) : Prop :=
  ∃ (A : (I → ℤ) →₀ M) (B : (I → ℤ) →₀ ℂ),
    (∀ y, (B.sum fun z b => b • T (y - z)) = A y) ∧
      torusSum B u ≠ 0 ∧ torusSum B u • X = torusSum A u

/-- The sum over the torus of a finite sum. -/
theorem torusSum_coe (A : (I → ℤ) →₀ M) (u : I → ℂˣ) :
    torusSum A u = A.sum fun y t => ((∏ i, u i ^ y i : ℂˣ) : ℂ) • t :=
  finsum_smul_coe A u

/-- A series has at most one value at a point of the torus. -/
theorem isTorusValue_unique {T : (I → ℤ) → M} {u : I → ℂˣ} {X X' : M} (h : IsTorusValue T u X)
    (h' : IsTorusValue T u X') : X = X' := by
  obtain ⟨A, B, hT, hB, hX⟩ := h
  obtain ⟨A', B', hT', hB', hX'⟩ := h'
  have e : torusSum B' u • torusSum A u = torusSum B u • torusSum A' u := smul_finsum_comm hT hT' u
  rw [← hX, ← hX', smul_comm] at e
  exact smul_right_injective M hB' (smul_right_injective M hB e)

/-- The value of a product. -/
theorem torusSum_mulFinite (B : (I → ℤ) →₀ ℂ) (A : (I → ℤ) →₀ M) (u : I → ℂˣ) :
    torusSum (mulFinite B A) u = torusSum B u • torusSum A u := by
  rw [torusSum_coe, torusSum_coe, torusSum_coe, sum_mulFinite]

/-- The value of a sum. -/
theorem torusSum_add (A A' : (I → ℤ) →₀ M) (u : I → ℂˣ) :
    torusSum (A + A' : (I → ℤ) →₀ M) u = torusSum A u + torusSum A' u := by
  simp only [torusSum_coe]
  exact Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ => smul_add _

/-- The value of a sum of series. -/
theorem isTorusValue_add {T T' : (I → ℤ) → M} {u : I → ℂˣ} {X X' : M} (h : IsTorusValue T u X)
    (h' : IsTorusValue T' u X') : IsTorusValue (fun y => T y + T' y) u (X + X') := by
  obtain ⟨A, B, hT, hB, hX⟩ := h
  obtain ⟨A', B', hT', hB', hX'⟩ := h'
  refine ⟨mulFinite B' A + mulFinite B A', mulFinite B' B, fun y => ?_, ?_, ?_⟩
  · simp only [smul_add, Finsupp.sum_add, Finsupp.add_apply, mulFinite_sum_smul, hT]
    rw [← mulFinite_apply]
    congr 1
    simp only [mulFinite_apply, ← hT', Finsupp.smul_sum]
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun z _ => Finsupp.sum_congr fun z' _ => ?_
    rw [smul_comm, sub_right_comm]
  · rw [torusSum_mulFinite, smul_eq_mul]
    exact mul_ne_zero hB' hB
  · rw [torusSum_add, torusSum_mulFinite, torusSum_mulFinite, torusSum_mulFinite, ← hX, ← hX',
      smul_eq_mul, smul_add, mul_smul, mul_comm, mul_smul]

/-- The value of the image of a series under a linear map. -/
theorem isTorusValue_map {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (f : M →ₗ[ℂ] M')
    {T : (I → ℤ) → M} {u : I → ℂˣ} {X : M} (h : IsTorusValue T u X) :
    IsTorusValue (fun y => f (T y)) u (f X) := by
  obtain ⟨A, B, hT, hB, hX⟩ := h
  refine ⟨A.mapRange f (map_zero f), B, fun y => ?_, hB, ?_⟩
  · simp [← hT, map_finsuppSum]
  · rw [← map_smul, hX, torusSum_coe, torusSum_coe, Finsupp.sum_mapRange_index (by simp),
      map_finsuppSum]
    simp only [map_smul]

/-- The value of a finite sum of series. -/
theorem isTorusValue_sum {ι : Type*} {s : Finset ι} {T : ι → (I → ℤ) → M} {u : I → ℂˣ} {X : ι → M}
    (h : ∀ i ∈ s, IsTorusValue (T i) u (X i)) :
    IsTorusValue (fun y => ∑ i ∈ s, T i y) u (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finsupp.single 0 1, by simp, by simp [torusSum_coe], by simp [torusSum]⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact isTorusValue_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end FurtherNotions.TransferMatrix
