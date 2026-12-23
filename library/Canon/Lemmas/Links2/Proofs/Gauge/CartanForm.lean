import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Links2.Proofs.Gauge.MaurerCartan
import Canon.Published2.CartanForm.Cubic

/-!
# Periods of the Cartan three-form

For a smooth map `g` from a manifold to `SL(n, ℂ)` the integrals of `trace (g⁻¹ dg)³` over smooth
singular chains, `Gauge.cubicPeriod g`, are `24 π²` times the periods of the Cartan three-form along
`g`, `Published2.CartanForm.cubicPeriod`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.Gauge

open _root_.Gauge GaugeTheory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pull-back of the Cartan three-form is the three-form `trace (g⁻¹ dg)³`, divided by
`24 π²`. -/
theorem cubicForm_eq (g : GaugeTransformation I M (specialLinearMker n)) :
    CartanForm.cubicForm I g =
      (1 / (24 * π ^ 2) : ℝ) • g.maurerCartan.cubicFormOf (traceCLM n) := by
  have h : g.maurerCartan.toFun = pureGauge I g := funext (maurerCartan_eq_pureGauge g)
  funext x
  unfold Connection.cubicFormOf CartanForm.cubicForm
  rw [h]
  rfl

/-- **The integrals of `trace (g⁻¹ dg)³`** over smooth chains are `24 π²` times the periods of the
Cartan three-form. -/
theorem cubicPeriod_eq (g : GaugeTransformation I M (specialLinearMker n))
    (c : Manifold.SmoothSimplex I M 3 →₀ ℤ) :
    cubicPeriod g c = 24 * π ^ 2 * CartanForm.cubicPeriod I g c := by
  have h : ∀ L : ℂ →L[ℝ] ℝ,
      (fun x => L.compContinuousAlternatingMap (CartanForm.cubicForm I g x)) =
        (1 / (24 * π ^ 2) : ℝ) • realCubicForm L g := fun L => by
    rw [cubicForm_eq]
    exact funext fun x => ContinuousAlternatingMap.ext fun v => map_smul L _ _
  have h₁ : CartanForm.cubicPeriod I g c = (1 / (24 * π ^ 2) : ℝ) * cubicPeriod g c := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul]
      exact (congrArg (fun η => Manifold.chainIntegral I η c) (h Complex.reCLM)).trans
        (Manifold.chainIntegral_const_smul _ _ c)
    · rw [Complex.im_ofReal_mul]
      exact (congrArg (fun η => Manifold.chainIntegral I η c) (h Complex.imCLM)).trans
        (Manifold.chainIntegral_const_smul _ _ c)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h₁]
  push_cast
  field_simp

end Published2.Links.Gauge
