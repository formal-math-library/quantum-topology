/-
The moment map of the gauge action on the Chern–Simons lines.
-/
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.GaugePathDerivative
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.InfinitesimalAction
import Canon.FurtherTheorems.ChernSimonsMomentMap

/-!
# The moment map induced by the lifted action

A path of gauge transformations that starts at the identity with the velocity `ζ` acts on the
Chern–Simons lines; the vertical part of this action at the start is `2πi` times the moment map
`2 ∫ ⟨Ω(A) ∧ ζ⟩`.

## Main results

* `FurtherTheorems.ChernSimonsMomentMap.IsGaugePath.variation_eq`: the action on connections.
* `FurtherTheorems.ChernSimonsMomentMap.IsGaugePath.hasDerivAt_liftPhase`: the action on lines.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {A : P.Connection} {Φ : ℝ → P.Gauge}

/-- The lift of a gauge transformation that acts as the identity is the identity. -/
theorem isGaugeLift_apply_eq_self {φ : P.Gauge} (hφ : ∀ q, φ.toDiffeomorph q = q)
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field A).surface.orientation (P.field A).connection}
    (hΨ : IsGaugeLift D P φ Ψ)
    (σ : D.line (P.field A).surface.orientation (P.field A).connection) : Ψ σ = σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  exact lineOf_ext_apply (F := F) (y := y)
    (hΨ.apply_eq σ F F (fun q => congrArg F.1 (hφ q).symm) y)

end FurtherTheorems.ClassicalChernSimons

namespace FurtherTheorems.ChernSimonsMomentMap

open ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {ζ : infinitesimalGauge P} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
  (h : IsGaugePath P ζ Φ γ)

include h

omit [FiniteDimensional ℝ E] in
/-- The velocity at the start. -/
theorem IsGaugePath.gaugeVelocity_zero (A : P.Connection) (q : P.bundle.E) :
    gaugeVelocity A Φ (0, q) = ζ.1 q := by
  have hA : P.bundle.IsConnection I P.IQ P.isSmooth A.1 := A.2
  have key : ∀ (p : P.bundle.E) (v : P.EQ), p = q →
      v = (mfderiv I P.IQ (fun g : G => op g • q) 1 (ζ.1 q) : P.EQ) → A.1 p v = ζ.1 q := by
    rintro _ _ rfl rfl
    exact hA.vertical _ _
  exact key _ _ (h.2.1 q) ((mfderiv_gaugePathMap_line h.1 0 q).trans (h.2.2.1 q))

/-- The infinitesimal action on connections of a path with the velocity `ζ` is `d_A ζ`. -/
theorem IsGaugePath.variation_eq {a : P.Variation} (ha : P.HasVariation γ 0 1 a) (q : P.bundle.E)
    (w : TangentSpace P.IQ q) :
    a.1 q w = @id (GroupLieAlgebra I G) (mfderiv P.IQ 𝓘(ℝ, E) (fun q => @id E (ζ.1 q)) q w) +
      ⁅(γ 0).1 q w, ζ.1 q⁆ := by
  rw [← funext fun q => h.gaugeVelocity_zero (γ 0) q]
  exact variation_gaugePath h.1 h.2.2.2 ha q w

/-- **The moment map induced by the lifted action.** Seen from the parallel transports, the lifts of
a path of gauge transformations with the velocity `ζ` have at the start the derivative `2πi μ`, with
`μ = 2 ∫ ⟨Ω(A) ∧ ζ⟩`. -/
theorem IsGaugePath.hasDerivAt_liftPhase [IsTopologicalGroup G]
    {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
    {β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsCurvaturePairing D.form (γ 0) ζ.1 β)
    (y : SmoothFundamentalCycle P.surface.orientation 2)
    {Ψ T : ∀ t, D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ]
      D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    (hΨ : ∀ t, IsGaugeLift D P (Φ t) (Ψ t)) (hT : ∀ t, IsTransport D P γ 0 t (T t))
    {σ : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection} (hσ : σ ≠ 0)
    {c : ℝ → ℂ} (hc : ∀ t, Ψ t σ = c t • T t σ) :
    HasDerivAt c (2 * Real.pi * Complex.I * ((2 * chainIntegral (𝓡 2) β y.chain : ℝ) : ℂ)) 0 := by
  have hv := contMDiff_gaugeVelocity (γ 0) h.1
  choose β' hβ' using fun t => exists_isCurvaturePairing D.form (γ t)
    (ζ := fun q => gaugeVelocity (γ 0) Φ (t, q))
    (hv.comp (contMDiff_const.prodMk contMDiff_id)) fun g q => gaugeVelocity_smul h.1 g t q
  obtain rfl : β' 0 = β := (hβ' 0).eq (by
    rwa [show (fun q => gaugeVelocity (γ 0) Φ (0, q)) = ζ.1 from
      funext fun q => h.gaugeVelocity_zero (γ 0) q])
  exact hasDerivAt_gaugeLift h.1 h.2.2.2 hβ' y hΨ hT hσ fun t => by
    rw [isGaugeLift_apply_eq_self h.2.1 (hΨ 0), hc t]

end FurtherTheorems.ChernSimonsMomentMap

end
