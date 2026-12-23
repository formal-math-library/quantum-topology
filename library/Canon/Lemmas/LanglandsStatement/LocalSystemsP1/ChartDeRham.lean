/-
The de Rham complexes of the charts of the projective line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.CechDeRham
import Mathlib.Algebra.Module.Rat

/-!
# de Rham cohomology of the line and of the punctured line

For a module `M` with a `ℚ`-structure the derivative on `M[t]` and that from `M[t⁻¹]` to
`t⁻² M[t⁻¹] dt` are surjective with the constants as kernel, and on `M[t, t⁻¹]` the kernel is the
constants and the image is the kernel of the residue. So the trivial local system on either chart
and the universal connection on the overlap give isomorphisms on cohomology, chart by chart.

## Main results

* `LanglandsStatement.ProjectiveLineDeRham.ker_deriv`
* `LanglandsStatement.ProjectiveLineDeRham.range_deriv`
* `LanglandsStatement.ProjectiveLineDeRham.exists_deriv_eq_of_mem_zeroChart`,
  `LanglandsStatement.ProjectiveLineDeRham.exists_deriv_eq_of_mem_infinityForms`
-/

noncomputable section

namespace LanglandsStatement.ProjectiveLineDeRham

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] [Module ℚ M]

/-- The primitive without constant term of a Laurent polynomial, ignoring the residue. -/
def primitive (l : ℤ →₀ M) : ℤ →₀ M :=
  l.sum fun j m ↦ Finsupp.single (j + 1) (((j + 1 : ℤ) : ℚ)⁻¹ • m)

omit [Module R M] in
/-- The coefficients of the primitive. -/
theorem primitive_apply (l : ℤ →₀ M) (i : ℤ) :
    primitive M l i = (i : ℚ)⁻¹ • l (i - 1) := by
  classical
  induction l using Finsupp.induction_linear with
  | zero => simp [primitive]
  | add a b ha hb =>
    have h : primitive M (a + b) = primitive M a + primitive M b :=
      Finsupp.sum_add_index' (fun j ↦ by simp) (fun j m m' ↦ by simp)
    simp [h, ha, hb]
  | single j m =>
    rw [primitive, Finsupp.sum_single_index (by simp)]
    by_cases h : i = j + 1
    · subst h
      rw [Finsupp.single_eq_same, add_sub_cancel_right, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (by omega), smul_zero]

/-- A Laurent polynomial without residue is the derivative of its primitive. -/
theorem deriv_primitive {l : ℤ →₀ M} (h : l (-1) = 0) : deriv R M (primitive M l) = l := by
  ext j
  rw [deriv_apply, primitive_apply, add_sub_cancel_right]
  by_cases hj : j + 1 = 0
  · rw [hj, zero_smul, show j = -1 by omega, h]
  · rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hj), one_smul]

/-- The kernel of the derivative is the constants. -/
theorem ker_deriv : LinearMap.ker (deriv R M) = LinearMap.range (Finsupp.lsingle 0) := by
  classical
  apply le_antisymm
  · intro l hl
    refine ⟨l 0, Finsupp.ext fun j ↦ ?_⟩
    by_cases hj : j = 0
    · simp [hj]
    · have h := DFunLike.congr_fun (LinearMap.mem_ker.1 hl) (j - 1)
      rw [deriv_apply, sub_add_cancel, Finsupp.zero_apply, ← Int.cast_smul_eq_zsmul ℚ] at h
      rw [Finsupp.lsingle_apply, Finsupp.single_eq_of_ne hj,
        (smul_eq_zero_iff_right (Int.cast_ne_zero.2 hj)).1 h]
  · rintro _ ⟨m, rfl⟩
    rw [LinearMap.mem_ker]
    simp [deriv]

/-- The image of the derivative is the kernel of the residue. -/
theorem range_deriv : LinearMap.range (deriv R M) = LinearMap.ker (residue R M) := by
  apply le_antisymm
  · rintro _ ⟨l, rfl⟩
    simp [residue]
  · intro l hl
    exact ⟨primitive M l, deriv_primitive R M hl⟩

/-- On the line every differential is exact. -/
theorem exists_deriv_eq_of_mem_zeroChart {a : ℤ →₀ M} (ha : a ∈ zeroChart R M) :
    ∃ p ∈ zeroChart R M, deriv R M p = a := by
  rw [zeroChart, Finsupp.mem_supported'] at ha
  refine ⟨primitive M a, ?_, deriv_primitive R M (ha (-1) (by simp))⟩
  rw [zeroChart, Finsupp.mem_supported']
  intro i hi
  rw [Set.mem_Ici, not_le] at hi
  rw [primitive_apply, ha (i - 1) (by simp; omega), smul_zero]

/-- At infinity every differential is exact. -/
theorem exists_deriv_eq_of_mem_infinityForms {b : ℤ →₀ M} (hb : b ∈ infinityForms R M) :
    ∃ q ∈ infinityChart R M, deriv R M q = b := by
  rw [infinityForms, Finsupp.mem_supported'] at hb
  refine ⟨primitive M b, ?_, deriv_primitive R M (hb (-1) (by simp))⟩
  rw [infinityChart, Finsupp.mem_supported']
  intro i hi
  rw [Set.mem_Iic, not_le] at hi
  rw [primitive_apply, hb (i - 1) (by simp; omega), smul_zero]

end LanglandsStatement.ProjectiveLineDeRham
