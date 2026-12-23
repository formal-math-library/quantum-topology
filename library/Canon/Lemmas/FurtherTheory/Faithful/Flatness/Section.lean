/-
Hitchin's operator read in a local section of the circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Germ
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PullForm
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Deformation

/-!
# Hitchin's operator read in a local section of the circle bundle

In a smooth local section of a circle bundle over a chart of the base the sections of the powers of
the line bundle are functions on a vector space, and the derivatives along horizontal lifts are
covariant derivatives of these functions.

## Main definitions and results

* `FurtherTheory.Faithful.IsLocalSection`: local sections;
* `FurtherTheory.Faithful.IsLocalSection.covDeriv_eq`: covariant derivatives.
-/

open Filter Module Set QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P] [TopologicalSpace M]
  [ChartedSpace E M]

variable (F) in
/-- The map `σ` is near `x₀` a smooth local section of `π` over the chart `c`. -/
structure IsLocalSection (π : P → M) (c : OpenPartialHomeomorph M E) (σ : E → P) (x₀ : E) :
    Prop where
  mem_target : x₀ ∈ c.target
  contMDiffAt : ∀ᶠ x in 𝓝 x₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ x
  proj : ∀ᶠ x in 𝓝 x₀, π (σ x) = c.symm x

/-- A submersion has a local section through every point. -/
theorem exists_isLocalSection [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, F) ∞ P] [IsManifold 𝓘(ℝ, E) ∞ M] {π : P → M}
    (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π) {p : P}
    (hp : Function.Surjective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p)) :
    ∃ σ, σ (chartAt E (π p) (π p)) = p ∧
      IsLocalSection F π (chartAt E (π p)) σ (chartAt E (π p) (π p)) := by
  obtain ⟨s, hsp, hs, hπs⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv hπ hp
  set c := chartAt E (π p)
  have hx : π p ∈ c.source := mem_chart_source E (π p)
  have hc : c.symm (c (π p)) = π p := c.left_inv hx
  have h1 : Tendsto c.symm (𝓝 (c (π p))) (𝓝 (π p)) := c.tendsto_symm hx
  refine ⟨s ∘ c.symm, (congrArg s hc).trans hsp, c.map_source hx, ?_, h1.eventually hπs⟩
  filter_upwards [h1.eventually hs, c.open_target.mem_nhds (c.map_source hx)] with x hx hxt
  exact hx.comp x (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hxt))

namespace IsLocalSection

variable {π : P → M} {m₀ : M} {σ : E → P} {x₀ : E}
  (h : IsLocalSection F π (chartAt E m₀) σ x₀)
include h

/-- The covariant derivative of a function without derivative along the fibres. -/
theorem covDeriv_eq (hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π)
    (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) (k : ℕ) :
    ∀ᶠ x in 𝓝 x₀, ∀ f : P → ℂ, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f (σ x) →
      (∀ v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (σ x) v = 0 → covDeriv 𝓘(ℝ, F) θ k f (σ x) v = 0) →
        ∀ w v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (σ x) w =
          rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x v →
            covDeriv 𝓘(ℝ, F) θ k f (σ x) w = frameCov (pullForm θ σ) k (f ∘ σ) x v := by
  filter_upwards [h.contMDiffAt, h.proj.eventually_nhds] with x hx hp f hf hv w v hwv
  have h1 := ((hπ (σ x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hx.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : π ∘ σ =ᶠ[𝓝 x] (chartAt E m₀).symm := hp
  have h3 : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (σ x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x v) =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x v :=
    congrArg (fun L : E →L[ℝ] E => L v) (h1.mfderiv.symm.trans h2.mfderiv_eq)
  have h4 := hv (w - rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x v) (by rw [map_sub, hwv, h3, sub_self])
  rw [← covDerivL_apply, map_sub, sub_eq_zero, covDerivL_apply, covDerivL_apply] at h4
  exact h4.trans (covDeriv_mfderiv θ (hx.mdifferentiableAt (by simp)) hf k v)

end IsLocalSection

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A family of fields of endomorphisms of the tangent spaces, read in a chart. -/
def chartFamily (c : OpenPartialHomeomorph M E) (J : T → M → E →L[ℝ] E) (z : T × E) : E →L[ℝ] E :=
  (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.2).inverse.comp
    ((J z.1 (c.symm z.2)).comp (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.2))

/-- A vector field, read in a chart. -/
def chartField (c : OpenPartialHomeomorph M E) (X : M → E) (x : E) : E :=
  rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c (c.symm x) (X (c.symm x))

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A vector field read in a chart gives the vector field. -/
theorem rawDeriv_chartField {m₀ : M} {x : E} (hx : x ∈ (chartAt E m₀).target) (X : M → E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x (chartField (chartAt E m₀) X x) =
      X ((chartAt E m₀).symm x) := by
  have h := rawDeriv_symm_chart (c := chartAt E m₀) (E := E) contMDiffOn_chart
    contMDiffOn_chart_symm ((chartAt E m₀).map_target hx) (X ((chartAt E m₀).symm x))
  rwa [(chartAt E m₀).right_inv hx] at h

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
/-- In a chart the fields act as on the manifold. -/
theorem rawDeriv_chartFamily {m₀ : M} {z : T × E} (hz : z.2 ∈ (chartAt E m₀).target)
    (J : T → M → E →L[ℝ] E) (v : E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm z.2 (chartFamily (chartAt E m₀) J z v) =
      J z.1 ((chartAt E m₀).symm z.2) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm z.2 v) :=
  rawDeriv_chartEnd contMDiffOn_chart contMDiffOn_chart_symm hz (fun m v => J z.1 m v) v

variable [IsManifold 𝓘(ℝ, F) ∞ P] [FiniteDimensional ℝ F] [T2Space P]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {m₀ : M} {σ : E → P}
  {x₀ : E} (h : IsLocalSection F π (chartAt E m₀) σ x₀)
  (hc : IsCircleConnection (E := E) r π θ) {Ω₀ Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
  (hΩ₀ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
    Ω₀ (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)

include h hc hΩ₀ hΩ

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The curvature in a local section. -/
theorem IsLocalSection.eventually_curvatureOf : ∀ᶠ x in 𝓝 x₀, ∀ v w,
    curvatureOf (pullForm θ σ) x v w = Ω ((chartAt E m₀).symm x)
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x v)
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x w) := by
  filter_upwards [h.contMDiffAt.eventually_nhds, h.proj.eventually_nhds] with x hx hp v w
  have h1 := fderiv_pullForm_sub_of_map hc.contMDiff_form hΩ₀ hx v w
  have h2 := ((hc.contMDiff_proj (σ x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hx.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : π ∘ σ =ᶠ[𝓝 x] (chartAt E m₀).symm := hp
  have h4 : ∀ v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π (σ x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x v) =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E m₀).symm x v := fun v =>
    congrArg (fun L : E →L[ℝ] E => L v) (h2.mfderiv.symm.trans h3.mfderiv_eq)
  rw [curvatureOf_apply, ← neg_sub, h1, pullTwoForm, hΩ, ← hp.self_of_nhds, ← h4, ← h4, neg_mul,
    neg_neg]
  rfl

variable (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {κ : Type*} [Fintype κ] {t₀ : T}
  {J : T → M → E →L[ℝ] E} {ζ : T → M → κ → ℂ}
  (hζ : ∀ᶠ z in 𝓝 (t₀, (chartAt E m₀).symm x₀), ContMDiffAt (𝓘(ℝ, T).prod 𝓘(ℝ, E))
    𝓘(ℝ, κ → ℂ) ∞ (fun z : T × M => ζ z.1 z.2) z)
  (hbij : Function.Bijective
    (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ) (ζ t₀) ((chartAt E m₀).symm x₀)))
  (hJ : ∀ᶠ z in 𝓝 (t₀, (chartAt E m₀).symm x₀), ∀ v,
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ) (ζ z.1) z.2 (J z.1 z.2 v) =
      Complex.I • rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, κ → ℂ) (ζ z.1) z.2 v)
  (hJΩ : ∀ᶠ z in 𝓝 (t₀, (chartAt E m₀).symm x₀), ∀ v w,
    Ω z.2 (J z.1 z.2 v) (J z.1 z.2 w) = Ω z.2 v w)

include hnd hζ hbij hJ hJΩ in
/-- In a chart and a local section a family of complex structures with holomorphic coordinates is a
family of Kähler structures on a vector space. -/
theorem IsLocalSection.isKaehlerFamilyAt :
    IsKaehlerFamilyAt (pullForm θ σ) (chartFamily (chartAt E m₀) J)
      (fun z => ζ z.1 ((chartAt E m₀).symm z.2)) (t₀, x₀) := by
  set c := chartAt E m₀
  have hcurv := h.eventually_curvatureOf hc hΩ₀ hΩ
  have hct : ∀ᶠ z : T × E in 𝓝 (t₀, x₀), z.2 ∈ c.target :=
    continuousAt_snd.eventually (c.open_target.mem_nhds h.mem_target)
  have hcc : Tendsto (fun z : T × E => (z.1, c.symm z.2)) (𝓝 (t₀, x₀)) (𝓝 (t₀, c.symm x₀)) :=
    (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (c.continuousAt_symm h.mem_target)
      continuousAt_snd)).tendsto
  have hci : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_chart_symm
  obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv (c := c) contMDiffOn_chart hci h.mem_target
  have h1 := fun z (hz : z.2 ∈ c.target) hζz => fderiv_comp_chart (ζ := ζ) hci (x := z) hz hζz
  refine ⟨contDiffAt_pullForm hc.contMDiff_form h.contMDiffAt, fun v hv => ?_, ?_, ?_, ?_, ?_⟩
  · have h2 : D v = 0 := hnd (c.symm x₀) _ fun w => by
      have h3 := hv (D.symm w)
      rw [hcurv.self_of_nhds, ← hD] at h3
      simpa using h3
    exact D.injective (h2.trans (map_zero D).symm)
  · filter_upwards [continuousAt_snd.eventually hcurv, hct, hcc.eventually hJΩ] with z hz hzt hzJ v w
    rw [hz, hz, rawDeriv_chartFamily hzt, rawDeriv_chartFamily hzt]
    exact hzJ _ _
  · exact (h1 (t₀, x₀) h.mem_target hζ.self_of_nhds).1
  · rw [funext (h1 (t₀, x₀) h.mem_target hζ.self_of_nhds).2, ← hD]
    exact hbij.comp D.bijective
  · filter_upwards [hcc.eventually hζ, hct, hcc.eventually hJ] with z hz hzt hzJ v
    rw [(h1 z hzt hz).2, (h1 z hzt hz).2, rawDeriv_chartFamily hzt]
    exact hzJ _

end Family

end FurtherTheory.Faithful

end
