/-
The derivative at the start of the lifts of a path of gauge transformations.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Transport
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.GaugePath

/-!
# The infinitesimal action on the Chern–Simons lines

The lifts of a smooth path of gauge transformations, seen from the transports along the path of
pullbacks of a connection, are a smooth path of numbers of modulus one. Its derivative is `2πi`
times twice the integral of the pairing of the velocity with the curvature.

## Main results

* `FurtherTheorems.ClassicalChernSimons.gaugeLift_eq_exp_smul_segment`: the comparison on an interval.
* `FurtherTheorems.ClassicalChernSimons.hasDerivAt_gaugeLift`: the derivative.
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
  {P : SurfaceBundle I G} {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}

section Pairing

variable {β : ℝ → (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- The integral of the pairing of the velocity with the curvature is smooth in the time. -/
theorem contDiff_gaugePairing (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A)
    (hβ : ∀ t, IsCurvaturePairing D.form (γ t) (fun q => gaugeVelocity A Φ (t, q)) (β t))
    (c : SmoothSimplex (𝓡 2) P.surface.carrier 2 →₀ ℤ) :
    ContDiff ℝ ∞ fun t => 2 * chainIntegral (𝓡 2) (β t) c := by
  obtain ⟨K, k, hK, hk, hkK⟩ :=
    SurfaceBundle.exists_classifyingFamily (D := D) (isSmoothFamily_gaugePath hΦ hγ)
  obtain ⟨⟨F⟩, -⟩ := exists_classifying_cycle D (P.field A)
  obtain ⟨-, w, -, -, hw, -, hcon, -⟩ := exists_interpolation hK.1 hK.2.1
    (SurfaceBundle.isClassifyingFamily_iff.1 hK).slice (J := F.1 ∘ gaugePathMap Φ)
    (F.2.1.comp hΦ) (fun g t q => (congrArg F.1 ((Φ t).map_smul g q)).trans (F.2.2.1 g _))
    fun t => PrincipalBundle.comp_mem_connectionMaps F.2 (hγ t).mem_connectionMaps
  have h := (((D.isSmoothForm.pullback hw).sliceContraction.isSmoothForm 0).sliceContraction
    ).contDiff_chainIntegral c
  refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp h
  rw [hcon 0 t (β t) fun q u v => (hβ t q u v).trans
    (by
      rw [verticalGap_comp_gaugePathMap hΦ hK F, invariantForm_comm]), chainIntegral_const_smul]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The velocity of a path of gauge transformations in another parametrisation. -/
theorem gaugeVelocity_comp (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) (a c t : ℝ)
    (q : P.bundle.E) :
    gaugeVelocity A (fun s => Φ (a + c * s)) (t, q) = c • gaugeVelocity A Φ (a + c * t, q) := by
  have hr : HasDerivAt (fun s : ℝ => a + c * s) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add a
  have e := mfderiv_comp_apply_of_eq (g := gaugePathMap Φ)
    (f := Prod.map (fun s : ℝ => a + c * s) (id : P.bundle.E → P.bundle.E)) (t, q)
    (hΦ.mdifferentiableAt (by simp))
    (hr.differentiableAt.mdifferentiableAt.prodMap mdifferentiableAt_id) rfl ((1, 0) : ℝ × P.EQ)
  have hd : mfderiv (pathModel P) (pathModel P)
      (Prod.map (fun s : ℝ => a + c * s) (id : P.bundle.E → P.bundle.E)) (t, q)
        ((1, 0) : ℝ × P.EQ) = c • ((1, 0) : ℝ × P.EQ) := by
    rw [mfderiv_prodMap hr.differentiableAt.mdifferentiableAt mdifferentiableAt_id]
    refine Prod.ext ?_ ?_
    · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + c * s) t (1 : ℝ) = c • (1 : ℝ)
      rw [mfderiv_eq_fderiv, hr.hasFDerivAt.fderiv]
      exact (ContinuousLinearMap.toSpanSingleton_apply_one ℝ c).trans (mul_one c).symm
    · show mfderiv P.IQ P.IQ (id : P.bundle.E → P.bundle.E) q (0 : P.EQ) = c • (0 : P.EQ)
      rw [smul_zero]
      exact map_zero _
  rw [hd] at e
  refine (congrArg (fun v : P.EQ => A.1 (gaugePathMap Φ (a + c * t, q)) v) e).trans ?_
  exact (congrArg (A.1 (gaugePathMap Φ (a + c * t, q))) (map_smul _ _ _)).trans (map_smul _ _ _)

/-- **The lifts of a path of gauge transformations** on an interval. -/
theorem gaugeLift_eq_exp_smul_segment (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A)
    (hβ : ∀ t, IsCurvaturePairing D.form (γ t) (fun q => gaugeVelocity A Φ (t, q)) (β t))
    (y : SmoothFundamentalCycle P.surface.orientation 2) {a b : ℝ}
    {Ψa : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection}
    {Ψb : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ]
      D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    (hΨa : IsGaugeLift D P (Φ a) Ψa) (hΨb : IsGaugeLift D P (Φ b) Ψb)
    (hT : IsTransport D P γ a b T) :
    Ψb = Complex.exp (2 * Real.pi * Complex.I *
      ((∫ t in a..b, 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) • T.comp Ψa := by
  have hγs := isSmoothFamily_gaugePath hΦ hγ
  have key : ∀ (c a' b' : ℝ), a + c * 0 = a' → a + c * 1 = b' →
      ∀ {Ψa : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
          D.line (P.field (γ a')).surface.orientation (P.field (γ a')).connection}
        {Ψb : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
          D.line (P.field (γ b')).surface.orientation (P.field (γ b')).connection}
        {T : D.line (P.field (γ a')).surface.orientation (P.field (γ a')).connection →ₗ[ℂ]
          D.line (P.field (γ b')).surface.orientation (P.field (γ b')).connection},
        IsGaugeLift D P (Φ a') Ψa → IsGaugeLift D P (Φ b') Ψb → IsTransport D P γ a' b' T →
        Ψb = Complex.exp (2 * Real.pi * Complex.I *
          ((∫ t in a'..b', 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) • T.comp Ψa := by
    rintro c _ _ rfl rfl Ψa Ψb T hΨa hΨb hT
    have hr : ContDiff ℝ ∞ fun s : ℝ => a + c * s :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    obtain ⟨T', hT', -⟩ := (connection_clauses D P _ (hγs.comp hr)).1 0 1
    obtain rfl : T' = T := IsTransport.reparam_eq hγs hr hT' hT
    have h := gaugeLift_eq_exp_smul (Φ := fun s => Φ (a + c * s)) (γ := fun s => γ (a + c * s))
      (β := fun s => c • β (a + c * s))
      (hΦ.comp (((hr.contMDiff.comp contMDiff_fst)).prodMk contMDiff_snd)) (fun s => hγ _)
      (fun t q u v => ?_) y hΨa hΨb hT'
    · rw [h, ← intervalIntegral.smul_integral_comp_add_mul, smul_eq_mul,
        ← intervalIntegral.integral_const_mul]
      simp only [chainIntegral_const_smul, mul_left_comm]
    · show _ = D.form.1 ![_, gaugeVelocity A (fun s => Φ (a + c * s)) (t, q)]
      rw [gaugeVelocity_comp hΦ, invariantForm_comm, invariantForm_smul, invariantForm_comm]
      exact congrArg (c • ·) (hβ (a + c * t) q u v)
  exact key (b - a) a b (by simp) (by simp) hΨa hΨb hT

/-- **The infinitesimal action on the lines.** Seen from the transports, the lifts of a path of
gauge transformations have at the start the derivative `2πi · 2 ∫ ⟨ζ, F⟩`, for the velocity `ζ` at
the start and the curvature `F`. -/
theorem hasDerivAt_gaugeLift (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A)
    (hβ : ∀ t, IsCurvaturePairing D.form (γ t) (fun q => gaugeVelocity A Φ (t, q)) (β t))
    (y : SmoothFundamentalCycle P.surface.orientation 2)
    {Ψ : ∀ t, D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    {T : ∀ t, D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ]
      D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection}
    (hΨ : ∀ t, IsGaugeLift D P (Φ t) (Ψ t)) (hT : ∀ t, IsTransport D P γ 0 t (T t))
    {σ : D.line (P.field A).surface.orientation (P.field A).connection} (hσ : σ ≠ 0) {c : ℝ → ℂ}
    (hc : ∀ t, Ψ t σ = c t • T t (Ψ 0 σ)) :
    HasDerivAt c (2 * Real.pi * Complex.I *
      ((2 * chainIntegral (𝓡 2) (β 0) y.chain : ℝ) : ℂ)) 0 := by
  have hγs := isSmoothFamily_gaugePath hΦ hγ
  have hne : ∀ t, T t (Ψ 0 σ) ≠ 0 := fun t => by
    obtain ⟨T', -, hT', hT'i⟩ := (connection_clauses D P γ hγs).1 0 t
    obtain ⟨Ψ', -, hΨ', hΨ'i⟩ := exists_isGaugeLift D (hγ 0)
    rw [hT' _ (hT t), hΨ' _ (hΨ 0)]
    exact fun h => hσ ((map_eq_zero_iff _ hΨ'i.bijective.1).1
      ((map_eq_zero_iff _ hT'i.bijective.1).1 h))
  have hexp : c = fun t => Complex.exp (2 * Real.pi * Complex.I *
      ((∫ s in (0 : ℝ)..t, 2 * chainIntegral (𝓡 2) (β s) y.chain : ℝ) : ℂ)) := funext fun t => by
    refine smul_left_injective ℂ (hne t) ((hc t).symm.trans ?_)
    rw [gaugeLift_eq_exp_smul_segment hΦ hγ hβ y (hΨ 0) (hΨ t) (hT t)]
    rfl
  have hcont := (contDiff_gaugePairing hΦ hγ hβ y.chain).continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (0 : ℝ) 0)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [hexp]
  have h := ((hd.ofReal_comp.const_mul (2 * Real.pi * Complex.I)).cexp)
  simpa using h

end Pairing

end FurtherTheorems.ClassicalChernSimons

end
