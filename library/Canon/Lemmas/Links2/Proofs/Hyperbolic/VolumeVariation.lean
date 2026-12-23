/-
The terms in the variation of hyperbolic volume: the notions of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Ptolemy.Minor
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Variation
import Canon.Published2.RegulatorForm

/-!
# The variation of hyperbolic volume

The proof of the formula for the derivative of the volume in a family of representations uses a
function of the eigenvalues of the meridian and the longitude and of their derivatives, and
determinants of pairs of vertices.  They are the official 1-form of the variation of the volume and
official Ptolemy coordinates.

## Main results

* `Published2.Links.Hyperbolic.volumeVariation_apply`, `peripheralForm_eq_regulatorForm`.
* `Published2.Links.Hyperbolic.vertexDet_eq_minor`, `exists_vertexDet_eq_coordinate`.
-/

open Matrix
open scoped Manifold MatrixGroups

namespace Published2.Links.Hyperbolic

/-- Twice the official regulator form of two functions `m` and `l` on a real normed space is, on a
vector `v`, the function of the proofs of the values of `m` and `l` and of their derivatives in the
direction of `v`. -/
theorem two_smul_regulatorForm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l m : E → ℂ) (x v : E) : (2 • RegulatorForm.regulatorForm m l x) v =
      Canon.peripheralForm (m x) (l x) (fderiv ℝ m x v) (fderiv ℝ l x v) := by
  simp only [RegulatorForm.regulatorForm, Canon.peripheralForm, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, Complex.imCLM_apply, smul_eq_mul, nsmul_eq_mul, div_eq_inv_mul]
  norm_cast

/-- **The variation of the volume.**  For every map `p` of a real normed space to the curve of the
A-polynomial of a knot, the official 1-form of the variation of the volume is, on a vector `v`, the
function of the proofs of the eigenvalues at `p` and of their derivatives in the direction of
`v`. -/
theorem volumeVariation_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (p : E → RegulatorForm.eigenvalueCurve K) (x v : E) : RegulatorForm.volumeVariation p x v =
      Canon.peripheralForm ((p x).1 1) ((p x).1 0) (fderiv ℝ (fun y => (p y).1 1) x v)
        (fderiv ℝ (fun y => (p y).1 0) x v) :=
  two_smul_regulatorForm_apply _ _ x v

/-- For all complex numbers the function of the proofs is a value of twice the official regulator
form, taken for functions with these values and derivatives. -/
theorem peripheralForm_eq_regulatorForm (M L M' L' : ℂ) :
    Canon.peripheralForm M L M' L' =
      2 * RegulatorForm.regulatorForm (fun s : ℝ => M + s * M') (fun s => L + s * L') 0 1 := by
  have h (a b : ℂ) : fderiv ℝ (fun s : ℝ => a + s * b) 0 1 = b := by
    have hd := (((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).mul_const b).const_add a).fderiv
    refine (DFunLike.congr_fun hd 1).trans ?_
    simp
  have h2 := two_smul_regulatorForm_apply (fun s : ℝ => L + s * L') (fun s => M + s * M') 0 1
  rw [h, h] at h2
  simpa using h2.symm

section Determinant

variable {G : Type*} [Group G] (ρ : ℝ → G →* SL(2, ℂ))

/-- **Determinants of two vertices.**  For every path of representations, all elements `x` and `y`
of the group and every vector, the determinant that the proofs use is the official one of the first
columns of two matrices, for any matrix `B` whose first column is the vector. -/
theorem vertexDet_eq_minor (B : Matrix (Fin 2) (Fin 2) ℂ) (x y : G) (s : ℝ) :
    Canon.PeripheralVariation.vertexDet ρ (fun i => B i 0) x y s =
      Ptolemy.minor (k := 1) ![(ρ s x).1 * B, (ρ s y).1 * B] (fun _ => 1) (by simp) := by
  rw [Ptolemy.minor_eq_listDet]
  simp [List.ofFn_succ, Ptolemy.columns, Ptolemy.listDet, det_fin_two, Ptolemy.column,
    Canon.PeripheralVariation.vertexDet, Canon.IdealTetrahedron.vecDet, mulVec, mul_apply,
    dotProduct, mul_comm]

/-- If the vector is not zero, these determinants are official Ptolemy coordinates, of the cosets of
`ρ s x * g` and of `ρ s y * g` for a fixed matrix `g`. -/
theorem exists_vertexDet_eq_coordinate {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃ g : SL(2, ℂ), ∀ (x y : G) (s : ℝ), Canon.PeripheralVariation.vertexDet ρ v x y s =
      Ptolemy.coordinate (k := 1) (n := 2) (fun i => (![ρ s x * g, ρ s y * g] i : SL(2, ℂ)))
        (fun _ => 1) (by simp) := by
  have hc : IsCoprime (v 0) (v 1) := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨0, (v 1)⁻¹, by simp [h1]⟩
    · exact ⟨(v 0)⁻¹, 0, by simp [h0]⟩
  obtain ⟨g, h0, h1⟩ := hc.exists_SL2_col 0
  refine ⟨g, fun x y s => ?_⟩
  obtain rfl : (fun i => g.1 i 0) = v := funext fun i => by fin_cases i <;> assumption
  rw [vertexDet_eq_minor ρ g.1, Ptolemy.coordinate_mk]
  congr 1
  ext i : 1
  fin_cases i <;> simp

end Determinant

end Published2.Links.Hyperbolic
