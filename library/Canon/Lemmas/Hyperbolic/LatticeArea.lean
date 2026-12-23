/-
Fundamental parallelograms of lattices of the complex plane and their areas.
-/
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Fundamental parallelograms of plane lattices

For two complex numbers `w₁`, `w₂` that are linearly independent over `ℝ`, the half-open
parallelogram `{x w₁ + y w₂ | 0 ≤ x < 1, 0 ≤ y < 1}` is a measurable set of area
`|Im (conj w₁ * w₂)|` that meets every class modulo the lattice `ℤ w₁ + ℤ w₂` exactly once
(`Complex.exists_measurableSet_volume_eq_of_linearIndependent`).
-/

open ComplexConjugate MeasureTheory

noncomputable section

namespace Complex

/-- The half-open unit square of the complex plane has area one. -/
theorem volume_fundamentalDomain_basisOneI :
    volume (ZSpan.fundamentalDomain basisOneI) = 1 := by
  have h : ZSpan.fundamentalDomain basisOneI =
      measurableEquivRealProd ⁻¹' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    ext z
    rw [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two, coe_basisOneI_repr]
    simp [measurableEquivRealProd]
  rw [h, volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet), Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico]
  simp

/-- A fundamental parallelogram of a lattice of the complex plane: for `w₁`, `w₂` linearly
independent over `ℝ` there is a measurable set of area `|Im (conj w₁ * w₂)|` that contains
exactly one point of every class modulo the integer combinations of `w₁` and `w₂`. -/
theorem exists_measurableSet_volume_eq_of_linearIndependent {w₁ w₂ : ℂ}
    (hli : LinearIndependent ℝ ![w₁, w₂]) :
    ∃ A : Set ℂ, MeasurableSet A ∧ volume A = ENNReal.ofReal |(conj w₁ * w₂).im| ∧
      (∀ z : ℂ, ∃ m n : ℤ, z + (m * w₁ + n * w₂) ∈ A) ∧
      ∀ z ∈ A, ∀ m n : ℤ, z + (m * w₁ + n * w₂) ∈ A → m = 0 ∧ n = 0 := by
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  have hb0 : b 0 = w₁ := by rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hb1 : b 1 = w₂ := by rw [hb, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hrepr : ∀ (z : ℂ) (m n : ℤ) (i : Fin 2),
      b.repr (z + (m * w₁ + n * w₂)) i = b.repr z i + ![(m : ℝ), (n : ℝ)] i := by
    intro z m n i
    have e : z + (m * w₁ + n * w₂) = z + ((m : ℝ) • b 0 + (n : ℝ) • b 1) := by
      rw [hb0, hb1, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    rw [e, map_add, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
    fin_cases i <;> simp
  refine ⟨ZSpan.fundamentalDomain b, ZSpan.fundamentalDomain_measurableSet b, ?_, fun z => ?_,
    fun z hz m n hmn => ?_⟩
  · rw [ZSpan.measure_fundamentalDomain b volume basisOneI, volume_fundamentalDomain_basisOneI,
      mul_one]
    congr 2
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, coe_basisOneI_repr, hb0, hb1]
    simp
    ring
  · refine ⟨-⌊b.repr z 0⌋, -⌊b.repr z 1⌋, ?_⟩
    rw [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two, hrepr, hrepr]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg]
    exact ⟨⟨by linarith [Int.floor_le (b.repr z 0)], by linarith [Int.lt_floor_add_one (b.repr z 0)]⟩,
      ⟨by linarith [Int.floor_le (b.repr z 1)], by linarith [Int.lt_floor_add_one (b.repr z 1)]⟩⟩
  · rw [ZSpan.mem_fundamentalDomain, Fin.forall_fin_two] at hz hmn
    rw [hrepr, hrepr] at hmn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmn
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hmn
    constructor
    · have h9 : (-1 : ℝ) < m := by linarith
      have h10 : (m : ℝ) < 1 := by linarith
      have h11 : -1 < m := by exact_mod_cast h9
      have h12 : m < 1 := by exact_mod_cast h10
      omega
    · have h9 : (-1 : ℝ) < n := by linarith
      have h10 : (n : ℝ) < 1 := by linarith
      have h11 : -1 < n := by exact_mod_cast h9
      have h12 : n < 1 := by exact_mod_cast h10
      omega

end Complex
