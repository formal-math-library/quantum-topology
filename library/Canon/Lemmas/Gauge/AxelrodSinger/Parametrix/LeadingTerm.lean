/-
The leading term of a parametrix of a first order system of Dirac type on three-space.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Dirac
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.RadialCutoff

/-!
# The leading term

For a system with principal part `∑ aᵢ ∂ᵢ`, whose coefficients at `y` satisfy the Clifford
relations of the inverse of the inner product `g y`, the leading term is the frozen system applied
to `c / r` with `r` the radius and `c = √(det g) / 4π`, the fundamental solution of minus the
Laplacian.  Contracted with the gradient of `r ^ 2 / 2` on the left it is `c / r`.

## Main definitions

* `Gauge.AxelrodSinger.Parametrix.leadingTerm`: the leading term.

## Main results

* `Gauge.AxelrodSinger.Parametrix.isSymbol_leadingTerm`: it is a symbol of degree `-2`.
* `Gauge.AxelrodSinger.Parametrix.sum_pairing_smul_comp_leadingTerm`: the contraction.
-/

open Set Filter Gauge.Symbol
open scoped ContDiff

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set Y}
  {g G : Y → Fin 3 → Fin 3 → ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coefficient `√(det g) / 4π` of the fundamental solution. -/
def leadingCoeff (g : Y → Fin 3 → Fin 3 → ℝ) (y : Y) : ℝ :=
  √(Matrix.of (g y)).det / (4 * Real.pi)

/-- The frozen system `∑ aᵢ y ∂ᵢ` applied to `√(det g) / (4π r)`. -/
def leadingTerm (g : Y → Fin 3 → Fin 3 → ℝ) (a : Fin 3 → Y → F →L[ℝ] F) :
    Y → EuclideanSpace ℝ (Fin 3) → F →L[ℝ] F :=
  Symbol.dirac (fun i x => ContinuousLinearMap.compL ℝ F F F (a i x))
    fun y z => radius g y z ^ (-1 : ℤ) • leadingCoeff g y • ContinuousLinearMap.id ℝ F

/-- The coefficient of the fundamental solution is smooth. -/
theorem contDiffOn_leadingCoeff (hg : IsFrozenMetric U g G) :
    ContDiffOn ℝ ∞ (leadingCoeff g) U := by
  have hdet : ContDiffOn ℝ ∞ (fun y => (Matrix.of (g y)).det) U := by
    simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun i _ => hg.smooth (σ i) i)
  exact (hdet.sqrt fun y hy => (det_pos_of_isFrozenMetric hg hy).ne').div_const _

/-- The leading term is a symbol of degree `-2`. -/
theorem isSymbol_leadingTerm (hg : IsFrozenMetric U g G) {a : Fin 3 → Y → F →L[ℝ] F}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) : IsSymbol U g (-2) (leadingTerm g a) := by
  have h : IsPolySymbol (n := 3) U 0 fun y _ =>
      leadingCoeff g y • ContinuousLinearMap.id ℝ F :=
    .const ((contDiffOn_leadingCoeff hg).smul contDiffOn_const)
  exact (IsSymbol.term (m := -1) h (N := -1) (by decide) (by simp)).dirac hg fun i =>
    (ContinuousLinearMap.compL ℝ F F F).contDiff.comp_contDiffOn (ha i)

/-- The leading term is `-c r ^ (-3)` times Clifford multiplication by the covector of `z`. -/
theorem leadingTerm_eq (hg : IsFrozenMetric U g G) (a : Fin 3 → Y → F →L[ℝ] F) {y : Y}
    (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    leadingTerm g a y z = (-(leadingCoeff g y * radius g y z ^ (-3 : ℤ))) •
      ∑ i, pairing g y z (EuclideanSpace.single i 1) • a i y := by
  have hd : ∀ i, fderiv ℝ (fun w => radius g y w ^ (-1 : ℤ) • leadingCoeff g y •
      ContinuousLinearMap.id ℝ F) z (EuclideanSpace.single i 1) =
        (-(radius g y z ^ (-3 : ℤ)) * pairing g y z (EuclideanSpace.single i 1)) •
          leadingCoeff g y • ContinuousLinearMap.id ℝ F := fun i => by
    have h := (hg.fderiv_radius_zpow hy hz (-1)).1.hasFDerivAt.smul_const
      (leadingCoeff g y • ContinuousLinearMap.id ℝ F : F →L[ℝ] F)
    rw [h.fderiv, ContinuousLinearMap.smulRight_apply, (hg.fderiv_radius_zpow hy hz (-1)).2]
    norm_num
  simp only [leadingTerm, Symbol.dirac]
  rw [Finset.sum_congr rfl fun i _ => by rw [hd i]]
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_id, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by congr 1; ring

/-- **Contracting the leading term with the covector of `z` gives `c / r`.** -/
theorem sum_pairing_smul_comp_leadingTerm (hg : IsFrozenMetric U g G)
    {a : Fin 3 → Y → F →L[ℝ] F}
    (hcl : ∀ y ∈ U, ∀ i j v, a i y (a j y v) + a j y (a i y v) = (-2 * G y i j) • v) {y : Y}
    (hy : y ∈ U) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    ∑ i, pairing g y z (EuclideanSpace.single i 1) • (a i y).comp (leadingTerm g a y z) =
      (leadingCoeff g y / radius g y z) • ContinuousLinearMap.id ℝ F := by
  set b : Fin 3 → ℝ := fun i => pairing g y z (EuclideanSpace.single i 1)
  set K : F →L[ℝ] F := ∑ i, b i • a i y with hK
  have hq : ∑ i, ∑ j, G y i j * (b i * b j) = pairing g y z z := by
    have : ∀ i, ∑ j, G y i j * (b i * b j) = b i * z i := fun i => by
      rw [← hg.sum_inv_mul_pairing hy z i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp only [b, pairing_single, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  have hKK : K.comp K = (-pairing g y z z) • ContinuousLinearMap.id ℝ F := by
    ext v
    have hexp : K (K v) = ∑ i, ∑ j, (b i * b j) • a i y (a j y v) := by
      simp [hK, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
    refine smul_right_injective F (two_ne_zero : (2 : ℝ) ≠ 0) ?_
    show (2 : ℝ) • K (K v) = (2 : ℝ) • ((-pairing g y z z) • v)
    calc (2 : ℝ) • K (K v)
        = ∑ i, ∑ j, (b i * b j) • (a i y (a j y v) + a j y (a i y v)) := by
          rw [two_smul, hexp]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          simp only [smul_add, Finset.sum_add_distrib]
          exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [mul_comm])
      _ = (-2 * ∑ i, ∑ j, G y i j * (b i * b j)) • v := by
          simp only [hcl y hy, Finset.mul_sum, Finset.sum_smul, smul_smul]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring_nf
      _ = (2 : ℝ) • ((-pairing g y z z) • v) := by rw [hq, smul_smul]; ring_nf
  calc ∑ i, b i • (a i y).comp (leadingTerm g a y z)
      = K.comp (leadingTerm g a y z) := by
        rw [hK, ContinuousLinearMap.finsetSum_comp]
        exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.smul_comp _ _ _).symm
    _ = (leadingCoeff g y / radius g y z) • ContinuousLinearMap.id ℝ F := by
        rw [leadingTerm_eq hg a hy hz, ContinuousLinearMap.comp_smul, ← hK, hKK, smul_smul,
          ← hg.radius_sq hy]
        congr 1
        have hr : radius g y z ≠ 0 := (hg.radius_pos hy hz).ne'
        rw [zpow_neg, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
        field_simp

end Gauge.AxelrodSinger.Parametrix
