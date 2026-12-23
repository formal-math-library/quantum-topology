/-
The adjoint and the star of the extended Hessian in a conformally flat chart.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The operators of the complex in a conformally flat chart

Where the Gram matrix is `φ² · 1` with `φ > 0` the density is `φ³`, the star of 2-forms divides by
`φ` and the adjoint of the covariant derivative is `-φ⁻³` times the covariant divergence of
`φ b`.  These values fix the factors `√g` and the indices raised.

## Main results

* `GaugeAnalysis.starTwo_of_conformal`, `GaugeAnalysis.covAdjoint_of_conformal`: the two formulas.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {i : A.Index} {φ : Coord 3 → ℝ}
  {x : Coord 3}

/-- The volume density of `φ² · 1` is `φ³`. -/
theorem sqrt_det_of_conformal (hφ : 0 < φ x) (hg : g.gram i x = φ x ^ 2 • 1) :
    Real.sqrt (g.gram i x).det = φ x ^ 3 := by
  rw [hg, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  rw [show (φ x ^ 2) ^ 3 = (φ x ^ 3) ^ 2 by ring, Real.sqrt_sq (pow_nonneg hφ.le 3)]

/-- For the metric `φ² · 1` the star of a 2-form divides by `φ`. -/
theorem starTwo_of_conformal (hφ : 0 < φ x) (hg : g.gram i x = φ x ^ 2 • 1) (β : FrameTwoForm A)
    (μ : Fin 3) : starTwo g β i x μ = (φ x)⁻¹ • β i x (μ + 1) (μ + 2) := by
  have hr := sqrt_det_of_conformal hφ hg
  simp only [starTwo, hr]
  rw [hg, Finset.sum_eq_single μ (fun d _ hd => by
    simp [Matrix.one_apply_ne' hd, zero_smul_end]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [show (φ x)⁻¹ = (φ x ^ 3)⁻¹ * φ x ^ 2 by field_simp]
  exact smul_smul _ _ _

/-- For the metric `φ² · 1` near `x` the raised density is `φ b`. -/
theorem raised_of_conformal (hφ : 0 < φ x) (hg : g.gram i x = φ x ^ 2 • 1) (b : FrameOneForm A)
    (μ : Fin 3) : raised g b i μ x = φ x • b i x μ := by
  have hr := sqrt_det_of_conformal hφ hg
  have hinv : (φ x ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (φ x ^ 2)⁻¹ • 1 :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, one_mul, mul_inv_cancel₀ (by positivity), one_smul])
  simp only [raised, hr]
  rw [hg, hinv, Finset.sum_eq_single μ (fun d _ hd => by
    simp [Matrix.one_apply_ne' hd, zero_smul_end]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [show φ x = φ x ^ 3 * (φ x ^ 2)⁻¹ by field_simp]
  exact (smul_smul _ _ _).trans (by field_simp)

/-- For the metric `φ² · 1` near `x` the adjoint of `d_B` is `-φ⁻³` times the covariant divergence
of `φ b`. -/
theorem covAdjoint_of_conformal (hφ : ∀ᶠ y in 𝓝 x, 0 < φ y ∧ g.gram i y = φ y ^ 2 • 1)
    (B b : FrameOneForm A) :
    covAdjoint g B b i x = -((φ x ^ 3)⁻¹ • ∑ μ, (pderiv μ (fun y => φ y • b i y μ) x +
      φ x • (B i x μ * b i x μ - b i x μ * B i x μ))) := by
  obtain ⟨h0, hg0⟩ := hφ.self_of_nhds
  have hp : ∀ μ, pderiv μ (raised g b i μ) x = pderiv μ (fun y => φ y • b i y μ) x := fun μ => by
    have e : raised g b i μ =ᶠ[𝓝 x] fun y => φ y • b i y μ :=
      hφ.mono fun y hy => raised_of_conformal hy.1 hy.2 b μ
    simp only [pderiv, e.fderiv_eq]
  simp only [covAdjoint, sqrt_det_of_conformal h0 hg0, hp, raised_of_conformal h0 hg0]
  refine congrArg Neg.neg (congrArg _ (Finset.sum_congr rfl fun μ _ => congrArg _ ?_))
  show B i x μ * (φ x • b i x μ) - (φ x • b i x μ) * B i x μ = _
  rw [show B i x μ * (φ x • b i x μ) = φ x • (B i x μ * b i x μ) from (B i x μ).comp_smul _ _,
    show (φ x • b i x μ) * B i x μ = φ x • (b i x μ * B i x μ) from
      ContinuousLinearMap.smul_comp _ _ _]
  exact (smul_sub _ _ _).symm

/-- At the trivial connection a constant 1-form `e` has the adjoint derivative
`-φ⁻³ ∑ ∂_μ φ · e_μ`, which the density and the raised index make non-zero where `φ` varies. -/
theorem covAdjoint_of_conformal_const (hφ : ∀ᶠ y in 𝓝 x, 0 < φ y ∧ g.gram i y = φ y ^ 2 • 1)
    (hd : DifferentiableAt ℝ φ x) {B b : FrameOneForm A} {e : Fin 3 → End3} (hB : B i x = 0)
    (hb : ∀ y, b i y = e) :
    covAdjoint g B b i x = -((φ x ^ 3)⁻¹ • ∑ μ, pderiv μ φ x • e μ) := by
  rw [covAdjoint_of_conformal hφ]
  have hp : ∀ μ, pderiv μ (fun y => φ y • b i y μ) x = pderiv μ φ x • e μ := fun μ => by
    have hder : HasFDerivAt (fun y => φ y • e μ) ((fderiv ℝ φ x).smulRight (e μ)) x :=
      hd.hasFDerivAt.smul_const (e μ)
    simp only [pderiv, hb, hder.fderiv]
    rfl
  simp [hp, hB]

end GaugeAnalysis
