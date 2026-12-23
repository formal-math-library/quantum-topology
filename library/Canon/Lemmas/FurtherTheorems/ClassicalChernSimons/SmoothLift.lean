/-
The lifts of a smooth family of gauge transformations to the Chern–Simons lines.
-/
import Canon.Lemmas.ChernSimons.Prequantum.RadialFrame
import Canon.Lemmas.ChernSimons.Prequantum.SmoothBundle
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.GaugePathDerivative
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.InfinitesimalAction
import Canon.Lemmas.FurtherNotions.MongeAmpere.Weights

/-!
# Lifts of smooth families of gauge transformations

The lift of a gauge transformation to the Chern–Simons lines varies smoothly with the
transformation and the connection together: smooth families of lifts carry smooth sections to smooth
sections.

## Main results

* `FurtherTheorems.ClassicalChernSimons.isSmoothSection_of_isGaugeLift_family`
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Gauge transformations act on the connections by affine maps. -/
theorem isPullback_rayPoint {φ : P.Gauge} {A' A B' B : P.Connection} (hA : P.IsPullback φ A' A)
    (hB : P.IsPullback φ B' B) (s : ℝ) : P.IsPullback φ (rayPoint A' B' s) (rayPoint A B s) := by
  show _ = pullForm φ (s • (B.1 - A.1) + A.1)
  rw [map_add, map_smul, map_sub]
  exact congrArg₂ (fun a b => s • (b - a) + a) hA hB

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The velocity of a ray. -/
theorem hasVariation_ray (A B : P.Connection) (t : ℝ) :
    P.HasVariation (rayPoint A B) t 1 (difference B A) := fun q u => by
  have h := (hasVariation_rayPoint (γ := fun _ => B) (d := fun _ => 0)
    (fun t q u => hasDerivAt_const _ _) A (0, t)).2 q u
  simpa using h

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The integral of a smooth one-form over the rays between two smooth paths is smooth. -/
theorem contDiff_integral_ray {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ} (hθ : P.IsSmoothOneForm θ)
    {α γ : ℝ → P.Connection} (hα : P.IsSmoothFamily α) (hγ : P.IsSmoothFamily γ) :
    ContDiff ℝ ∞ fun t =>
      ∫ s in (0 : ℝ)..1, θ (rayPoint (α t) (γ t) s) (difference (γ t) (α t)) := by
  have hΓ : P.IsSmoothFamily fun z : ℝ × ℝ => rayPoint (α z.1) (γ z.1) z.2 :=
    isSmoothFamily_rayPoint (hα.comp contDiff_fst) (hγ.comp contDiff_fst) contDiff_snd
  obtain ⟨d, hd, -⟩ := exists_hasVariation hΓ
  have e : ∀ z : ℝ × ℝ, d z (0, 1) = difference (γ z.1) (α z.1) := fun z =>
    (hd z (0, 1)).unique fun q u => by simpa using hasVariation_ray (α z.1) (γ z.1) z.2 q u
  have h := hθ _ _ (fun z u => d z u) hΓ hd (0, 1)
  simp only [e] at h
  exact contDiff_intervalIntegral_of_contDiff h

/-- A unit vector is not zero. -/
theorem _root_.ChernSimons.IsUnitVector.ne_zero {S : SurfaceField I G}
    {u : D.line S.surface.orientation S.connection} (hu : IsUnitVector D u) : u ≠ 0 := fun h => by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  simpa [h] using hu F y

/-- The lifts of gauge transformations multiply a frame of unit vectors by numbers. -/
theorem exists_liftPhase
    {e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection}
    (he : ∀ A, IsUnitVector D (e A)) :
    ∃ f : P.Gauge → P.Connection → ℂ, ∀ (φ : P.Gauge) (A' A : P.Connection)
      (Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
        D.line (P.field A').surface.orientation (P.field A').connection),
      IsGaugeLift D P φ Ψ → Ψ (e A) = f φ A • e A' := by
  choose A' hA' using fun z : P.Gauge × P.Connection => exists_isPullback z.1 z.2
  choose Ψ hΨ hΨu _ using fun z => exists_isGaugeLift D (hA' z)
  obtain ⟨f, hf⟩ := exists_coefficient (γ := A') (fun z => he (A' z)) fun z => Ψ z (e z.2)
  refine ⟨fun φ A => f (φ, A), fun φ B A Ψ' h => ?_⟩
  obtain rfl : B = A' (φ, A) := Subtype.ext (Eq.trans h.1 (Eq.symm (hA' (φ, A))))
  rw [hΨu (φ, A) _ h]
  exact congrFun hf (φ, A)

variable {e : ∀ A : P.Connection, D.line (P.field A).surface.orientation (P.field A).connection}
  {θ : P.Connection → P.Variation →ₗ[ℝ] ℝ} (he : IsTransportFrame D e θ)
  {f : P.Gauge → P.Connection → ℂ} (hf : ∀ (φ : P.Gauge) (A' A : P.Connection)
    (Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field A').surface.orientation (P.field A').connection),
    IsGaugeLift D P φ Ψ → Ψ (e A) = f φ A • e A')
include he hf

/-- The number by which a path of gauge transformations multiplies the frame at a fixed connection
is smooth. -/
theorem contDiff_liftPhase_const {Φ : ℝ → P.Gauge}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) (A : P.Connection) :
    ContDiff ℝ ∞ fun t => f (Φ t) A := by
  choose γ hγ using fun t => exists_isPullback (Φ t) A
  have hγs := isSmoothFamily_gaugePath hΦ hγ
  obtain ⟨d, hd, -⟩ := exists_hasVariation hγs
  choose β hβ using fun t => exists_isCurvaturePairing D.form (γ t)
    (ζ := fun q => gaugeVelocity A Φ (t, q))
    ((contMDiff_gaugeVelocity A hΦ).comp (contMDiff_const.prodMk contMDiff_id))
    fun g q => gaugeVelocity_smul hΦ g t q
  obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  choose Ψ hΨ _ using fun t => exists_isGaugeLift D (hγ t)
  choose T hT _ using fun t => exists_isTransport (D := D) hγs 0 t
  have h : (fun t => f (Φ t) A) = fun t => Complex.exp (2 * Real.pi * Complex.I *
      ((∫ s in (0 : ℝ)..t, 2 * chainIntegral (𝓡 2) (β s) y.chain : ℝ) : ℂ)) * f (Φ 0) A *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((∫ s in (0 : ℝ)..t, θ (γ s) (d s 1) : ℝ) : ℂ)) := funext fun t => by
    refine smul_left_injective ℂ (he.isUnitVector (γ t)).ne_zero ?_
    have h1 := LinearMap.congr_fun
      (gaugeLift_eq_exp_smul_segment hΦ hγ hβ y (hΨ 0) (hΨ t) (hT t)) (e A)
    rw [hf _ _ _ _ (hΨ t), LinearMap.smul_apply, LinearMap.comp_apply, hf _ _ _ _ (hΨ 0), map_smul,
      he.transport_eq hγs (fun t => hd t 1) (hT t), smul_smul, smul_smul] at h1
    exact h1
  rw [h]
  have hI : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun t => ((∫ s in (0 : ℝ)..t, g s : ℝ) : ℂ) := fun hg =>
    Complex.ofRealCLM.contDiff.comp (FurtherNotions.MongeAmpere.contDiff_integral hg 0).1
  exact ((contDiff_const.mul (hI (contDiff_gaugePairing hΦ hγ hβ y.chain))).cexp.mul
    contDiff_const).mul
      (contDiff_const.mul (hI (contDiff_integrand he.isSmoothOneForm hγs fun t => hd t 1))).cexp

/-- The numbers by which a gauge transformation multiplies the frame at two connections. -/
theorem liftPhase_ray {φ : P.Gauge} {A' A B' B : P.Connection}
    (hA : P.IsPullback φ A' A) (hB : P.IsPullback φ B' B) :
    f φ B = Complex.exp (2 * Real.pi * Complex.I *
      ((∫ s in (0 : ℝ)..1, θ (rayPoint A B s) (difference B A) : ℝ) : ℂ)) * f φ A *
        Complex.exp (-2 * Real.pi * Complex.I *
          ((∫ s in (0 : ℝ)..1, θ (rayPoint A' B' s) (difference B' A') : ℝ) : ℂ)) := by
  have hs : ∀ A B : P.Connection, P.IsSmoothFamily (rayPoint A B) := fun A B =>
    isSmoothFamily_rayPoint (isSmoothFamily_const ℝ A) (isSmoothFamily_const ℝ B) contDiff_id
  have hp := isPullback_rayPoint hA hB
  obtain ⟨K, k, hK, -⟩ := SurfaceBundle.exists_classifyingFamily (D := D) (hs A B)
  obtain ⟨T, h1, -⟩ := exists_isTransport (D := D) (hs A B) 0 1
  obtain ⟨T', h1', -⟩ := exists_isTransport (D := D) (hs A' B') 0 1
  obtain ⟨Ψ₀, h₀, -⟩ := exists_isGaugeLift D (hp 0)
  obtain ⟨Ψ₁, h₁, -⟩ := exists_isGaugeLift D (hp 1)
  have h := LinearMap.congr_fun (IsTransport.comp_isGaugeLift ⟨K, hK⟩ hp h1 h1' h₀ h₁)
    (e (rayPoint A B 0))
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    he.transport_eq (hs A B) (hasVariation_ray A B) h1, map_smul, hf _ _ _ _ h₀, hf _ _ _ _ h₁,
    map_smul, he.transport_eq (hs A' B') (hasVariation_ray A' B') h1', smul_smul, smul_smul] at h
  have h2 := smul_left_injective ℂ (he.isUnitVector _).ne_zero h
  rw [rayPoint_zero, rayPoint_one] at h2
  rw [mul_assoc, ← h2, ← mul_assoc, ← Complex.exp_add]
  simp

/-- The number by which a path of gauge transformations multiplies the frame along a path of
connections is smooth. -/
theorem contDiff_liftPhase {Φ : ℝ → P.Gauge}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) {γ' γ : ℝ → P.Connection}
    (hγ' : P.IsSmoothFamily γ') (hγ : P.IsSmoothFamily γ)
    (h : ∀ t, P.IsPullback (Φ t) (γ' t) (γ t)) : ContDiff ℝ ∞ fun t => f (Φ t) (γ t) := by
  choose α hα using fun t => exists_isPullback (Φ t) (γ 0)
  have hI : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun t => (g t : ℂ) :=
    fun hg => Complex.ofRealCLM.contDiff.comp hg
  simp only [fun t => liftPhase_ray he hf (hα t) (h t)]
  exact ((contDiff_const.mul (hI (contDiff_integral_ray he.isSmoothOneForm
    (isSmoothFamily_const ℝ (γ 0)) hγ))).cexp.mul (contDiff_liftPhase_const he hf hΦ (γ 0))).mul
      (contDiff_const.mul (hI (contDiff_integral_ray he.isSmoothOneForm
        (isSmoothFamily_gaugePath hΦ hα) hγ'))).cexp

omit he hf

/-- **The lifts of a smooth family of gauge transformations** carry smooth sections to smooth
sections. -/
theorem isSmoothSection_of_isGaugeLift_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {φ : V → P.Gauge}
    (hφ : ContMDiff (𝓘(ℝ, V).prod P.IQ) P.IQ ∞
      fun z : V × P.bundle.E => (φ z.1).toDiffeomorph z.2) {γ' γ : V → P.Connection}
    {σ' : ∀ v, D.line (P.field (γ' v)).surface.orientation (P.field (γ' v)).connection}
    {σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection}
    (h : ∀ v, P.IsPullback (φ v) (γ' v) (γ v))
    (hσ : ∀ v (Ψ : D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection →ₗ[ℂ]
        D.line (P.field (γ' v)).surface.orientation (P.field (γ' v)).connection),
      IsGaugeLift D P (φ v) Ψ → Ψ (σ v) = σ' v)
    (hγ' : P.IsSmoothFamily γ') (hσs : IsSmoothSection D P γ σ) : IsSmoothSection D P γ' σ' := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨e, θ, he⟩ := exists_radialFrame (D := D) hw
  obtain ⟨f, hf⟩ := exists_liftPhase he.isUnitVector
  obtain ⟨g, rfl⟩ := exists_coefficient (fun v => he.isUnitVector (γ v)) σ
  have hg := (isSmoothSection_smul_iff (fun v => he.isUnitVector (γ v))
    (he.isSmoothSection hσs.1) g).1 hσs
  have hσ' : σ' = fun v => (g v * f (φ v) (γ v)) • e (γ' v) := funext fun v => by
    obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D (h v)
    rw [← hσ v Ψ hΨ, map_smul, hf _ _ _ _ hΨ, smul_smul]
  rw [hσ']
  exact (he.isSmoothSection hγ').smul fun c hc => (hg c hc).mul <|
    contDiff_liftPhase he hf (Φ := fun t => φ (c t))
      (hφ.comp ((hc.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (hγ'.comp hc)
      (hσs.1.comp hc) fun t => h (c t)

end FurtherTheorems.ClassicalChernSimons

end
