/-
Sections along a holomorphic curve with bounded derivatives.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.SmoothSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CurveBoxes

/-!
# Sections with bounded derivatives

The derivative of a smooth section along a holomorphic curve is bounded by a multiple of that of the
curve, also near the critical points if the section comes from a vector field there.

## Main definitions

* `FarFloer.Taubes.IsTameAt ι v D b z`: the map `D` and its derivative at `z` have size at most `b`.

## Main results

* `FarFloer.Taubes.exists_isTameAt_section`: a criterion for sections.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-- A map that is differentiable in a chart is differentiable. -/
theorem hasMFDerivAt_of_chart {D V : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [IsManifold 𝓘(ℝ, ℂ) ∞ D] [NormedAddCommGroup V] [NormedSpace ℝ V] {F : D → V} {p z : D}
    (hz : z ∈ (chartAt ℂ p).source) {L : ℂ →L[ℝ] V}
    (h : HasFDerivAt (fun y => F ((chartAt ℂ p).symm y)) L (chartAt ℂ p z)) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) F z
      (L.comp (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) z)) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 D := .of_le (n := ∞) (by simp)
  have h1 := ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p).mdifferentiableAt hz).hasMFDerivAt
  refine (h.hasMFDerivAt.comp z h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ p).eventually_left_inverse hz] with y hy
  simp [hy]

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}
  {D : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)}

variable (ι v) in
/-- At `z` the map `D` is at most `b`, and so is its derivative, compared with that of the curve. -/
structure IsTameAt (D : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)) (b : ℝ) (z : v.Domain) :
    Prop where
  mdifferentiableAt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z
  norm_le : ‖D z‖ ≤ b
  norm_mfderiv_le (a : ℂ) : ‖(show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z) a‖ ≤
    b * ‖(show ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N) from
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (ambientCurve ι v) z) a‖

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.mono {b b' : ℝ} {z : v.Domain} (h : IsTameAt ι v D b z) (hb : b ≤ b') :
    IsTameAt ι v D b' z :=
  ⟨h.1, h.2.trans hb, fun a => (h.3 a).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩

section Derivative

variable {D' f' : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)} {b : ℝ} {z : v.Domain}
  (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (ambientCurve ι v) z f')
include hf

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.of_hasMFDerivAt
    (hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z D') (h : ‖D z‖ ≤ b)
    (h' : ∀ a, ‖D' a‖ ≤ b * ‖f' a‖) : IsTameAt ι v D b z :=
  ⟨hD.mdifferentiableAt, h, fun a => by rw [hD.mfderiv, hf.mfderiv]; exact h' a⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.exists_hasMFDerivAt (h : IsTameAt ι v D b z) :
    ∃ D' : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) D z D' ∧
        ∀ a, ‖D' a‖ ≤ b * ‖f' a‖ := by
  refine ⟨_, h.mdifferentiableAt.hasMFDerivAt, fun a => ?_⟩
  have h1 := h.norm_mfderiv_le a
  rwa [hf.mfderiv] at h1

end Derivative

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.add {D' : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} {b b' : ℝ} {z : v.Domain}
    (h : IsTameAt ι v D b z) (h' : IsTameAt ι v D' b' z) :
    IsTameAt ι v (D + D') (b + b') z := by
  have h1 := h.mdifferentiableAt.hasMFDerivAt.add h'.mdifferentiableAt.hasMFDerivAt
  refine ⟨h1.mdifferentiableAt, (norm_add_le _ _).trans (add_le_add h.norm_le h'.norm_le),
    fun a => ?_⟩
  rw [h1.mfderiv, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.norm_mfderiv_le a) (h'.norm_mfderiv_le a))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.sub {D' : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} {b b' : ℝ} {z : v.Domain}
    (h : IsTameAt ι v D b z) (h' : IsTameAt ι v D' b' z) :
    IsTameAt ι v (D - D') (b + b') z := by
  have h1 := h.mdifferentiableAt.hasMFDerivAt.sub h'.mdifferentiableAt.hasMFDerivAt
  refine ⟨h1.mdifferentiableAt, (norm_sub_le _ _).trans (add_le_add h.norm_le h'.norm_le),
    fun a => ?_⟩
  rw [h1.mfderiv, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.norm_mfderiv_le a) (h'.norm_mfderiv_le a))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.const_smul {b : ℝ} {z : v.Domain} (h : IsTameAt ι v D b z) (c : ℝ) :
    IsTameAt ι v (c • D) (|c| * b) z := by
  have h1 := h.mdifferentiableAt.hasMFDerivAt.const_smul c
  refine ⟨h1.mdifferentiableAt, ?_, fun a => ?_⟩
  · exact (norm_smul c (D z)).trans_le (mul_le_mul_of_nonneg_left h.norm_le (abs_nonneg c))
  · rw [h1.mfderiv, mul_assoc]
    refine (norm_smul c _).trans_le ?_
    exact mul_le_mul_of_nonneg_left (h.norm_mfderiv_le a) (abs_nonneg c)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- Local bounds give global ones. -/
theorem exists_isTameAt [CompactSpace v.Domain]
    (h : ∀ p : v.Domain, ∃ b, ∀ᶠ z in 𝓝 p, z ∈ v.interior → IsTameAt ι v D b z) :
    ∃ b, ∀ z ∈ v.interior, IsTameAt ι v D b z := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ z ∈ (univ : Set v.Domain), z ∈ v.interior → IsTameAt ι v D b z := by
    refine isCompact_univ.induction_on (p := fun s => ∃ b, ∀ z ∈ s, z ∈ v.interior →
      IsTameAt ι v D b z) ⟨0, by simp⟩ ?_ ?_ fun p _ => ?_
    · rintro s t hst ⟨b, h⟩
      exact ⟨b, fun z hz => h z (hst hz)⟩
    · rintro s t ⟨b, h⟩ ⟨b', h'⟩
      refine ⟨max b b', ?_⟩
      rintro z (hz | hz) hzi
      exacts [(h z hz hzi).mono (le_max_left _ _), (h' z hz hzi).mono (le_max_right _ _)]
    · obtain ⟨b, hb⟩ := h p
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩
  exact ⟨b, fun z => hb z (mem_univ z)⟩

/-- Smooth maps near a point at which the curve is immersed. -/
theorem exists_isTameAt_of_mem_immersedPart
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
    (hv : v.IsCurve α J.1) {p : v.Domain} (hp : p ∈ immersedPart v)
    (hD : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ D p) :
    ∃ b, ∀ᶠ z in 𝓝 p, IsTameAt ι v D b z := by
  obtain ⟨m, T, K, ε, hε, hm, h⟩ := exists_chartDeriv hι hι2 hα hv hp.1
  have hman : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  set φ := chartAt ℂ p
  have hps := mem_chart_source ℂ p
  have hφp : φ.symm (φ p) = p := φ.left_inv hps
  have h1 : ContDiffAt ℝ ∞ (fun y => D (φ.symm y)) (φ p) := by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ D (φ.symm (φ p)) := by
      rwa [hφp]
    exact (h2.comp _ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hps)))).contDiffAt
  have h2 := (h1.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually_lt_const
    (lt_add_one _)
  have h3 := (h1.of_le (m := 1) (by simp)).eventually (by simp)
  have h4 := hD.continuousAt.norm.eventually_lt_const (lt_add_one _)
  set K₁ := ‖fderiv ℝ (fun y => D (φ.symm y)) (φ p)‖ + 1
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨max (‖D p‖ + 1) (K₁ * K), ?_⟩
  filter_upwards [h4, (φ.continuousAt hps).eventually ((h2.and h3).and (ball_mem_nhds (φ p) hε)),
    φ.open_source.mem_nhds hps] with z h4 ⟨⟨h2, h3⟩, h5⟩ hz
  obtain ⟨-, -, h6, -, h7, -⟩ := h _ h5
  have h8 := hasMFDerivAt_of_chart hz (h3.differentiableAt (by simp)).hasFDerivAt
  have h9 := hasMFDerivAt_of_chart hz h6
  refine ⟨h8.mdifferentiableAt, h4.le.trans (le_max_left _ _), fun a => ?_⟩
  rw [h8.mfderiv, h9.mfderiv]
  set b := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z) a
  have h10 : (T (φ z)).comp ((φ z - φ p) ^ m • ContinuousLinearMap.id ℝ ℂ) b = T (φ z) b := by
    rw [hm.2 hp, pow_zero, one_smul]
    rfl
  calc ‖fderiv ℝ (fun y => D (φ.symm y)) (φ z) b‖ ≤ K₁ * ‖b‖ :=
        ContinuousLinearMap.le_of_opNorm_le _ h2.le _
    _ ≤ K₁ * (K * ‖T (φ z) b‖) := by gcongr; exact h7 b
    _ = K₁ * K * ‖T (φ z) b‖ := by ring
    _ ≤ max (‖D p‖ + 1) (K₁ * K) * ‖T (φ z) b‖ := by gcongr; exact le_max_right _ _
    _ = _ := by rw [← h10]; rfl

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.congr {b : ℝ} {z : v.Domain} (h : IsTameAt ι v D b z)
    {D' : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} (hD : D' =ᶠ[𝓝 z] D) : IsTameAt ι v D' b z := by
  refine ⟨h.1.congr_of_eventuallyEq hD, hD.self_of_nhds ▸ h.2, fun a => ?_⟩
  rw [hD.mfderiv_eq]
  exact h.3 a

/-- Functions of the point of the manifold. -/
theorem exists_isTameAt_comp [CompactSpace M] [T2Space M]
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) {g : M → ℝ × EuclideanSpace ℝ (Fin N)}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ g) :
    ∃ b, ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z →
      IsTameAt ι v (fun z => g (v.map z).2) b z := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨0, fun z => hM.elim (v.map z).2⟩
  obtain ⟨U, r, -, hU, hr, hιU, hrι, -⟩ := exists_retraction hι hι1 hι2
  have h1 : ContDiffOn ℝ ∞ (fun y => g (r y)) U := (hg.comp_contMDiffOn hr).contDiffOn
  have h2 := isCompact_range hι.continuous
  obtain ⟨K₁, hK₁⟩ := h2.exists_bound_of_continuousOn (f := fderiv ℝ fun y => g (r y))
    ((h1.continuousOn_fderiv_of_isOpen hU (by simp)).mono (range_subset_iff.2 hιU))
  obtain ⟨K₂, hK₂⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max K₁ K₂, fun z hz => ?_⟩
  have h3 := (hasMFDerivAt_ambientCurve hι hz).mdifferentiableAt.hasMFDerivAt
  have h4 := (((h1.contDiffAt (hU.mem_nhds (hιU (v.map z).2))).differentiableAt
    (by simp)).hasFDerivAt.comp (ambientCurve ι v z) hasFDerivAt_snd).hasMFDerivAt.comp z h3
  have h5 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) (fun z => g (v.map z).2) z _ :=
    h4.congr_of_eventuallyEq (Eventually.of_forall fun z => congrArg g (hrι _).symm)
  refine ⟨h5.mdifferentiableAt, (hK₂ _ (mem_univ _)).trans (le_max_right _ _), fun a => ?_⟩
  rw [h5.mfderiv]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (hK₁ _ ⟨_, rfl⟩) _).trans ?_
  exact mul_le_mul (le_max_left K₁ K₂) (norm_snd_le _) (norm_nonneg _)
    ((norm_nonneg _).trans ((hK₁ _ ⟨(v.map z).2, rfl⟩).trans (le_max_left _ _)))

section Fields

variable {g : M → ℝ} {V : (x : M) → TangentSpace (𝓡 3) x} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
  (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M))
include hg hV

/-- Smooth vector fields are smooth in the Euclidean space. -/
theorem contMDiff_ambientVector (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ fun x =>
      ambientVector ι x (g x, V x) := by
  refine hg.prodMk_space fun x => ?_
  have h1 := (hι.contMDiff_tangentMap (m := ∞) le_rfl).comp hV x
  have h2 := (Bundle.contMDiffAt_totalSpace.1 h1).2
  simp only [trivializationAt_model_space_apply] at h2
  exact h2

/-- The complex structure takes smooth vector fields to smooth ones. -/
theorem contMDiff_complexStructure (hα : IsContactForm o α) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (complexStructure α J.1 x (g x, V x)).1) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
        (⟨x, (complexStructure α J.1 x (g x, V x)).2⟩ : TangentBundle (𝓡 3) M) := by
  have hS := isStableStructure_of_isContactForm hα J.2
  refine ⟨ContMDiff.neg fun x => ?_, fun x => ?_⟩
  · exact (hα.1.contMDiffAt_along contMDiffAt_id fun _ => hV x).congr_of_eventuallyEq
      (.of_forall fun x => contactCovector_apply _ _)
  · exact Manifold.contMDiffAt_add_along (Manifold.contMDiffAt_smul_along (hg x) (hS.contMDiff x))
      (IsSmoothEndomorphism.contMDiffAt_along J.2.1 (hV x))

end Fields

/-- **Sections with bounded derivatives**: those that come from vector fields near the critical
points and are bounded near the punctures. -/
theorem exists_isTameAt_section [CompactSpace M] [T2Space M]
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hα : IsContactForm o α)
    (hv : v.IsCurve α J.1) {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior)
    (h1 : ∀ p ∈ v.interior \ immersedPart v, ∃ (g : M → ℝ) (V : (x : M) → TangentSpace (𝓡 3) x),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
      ∀ᶠ z in 𝓝 p, η z = (g (v.map z).2, V (v.map z).2))
    (h2 : ∀ p ∈ v.punctures, ∃ b, ∀ᶠ z in 𝓝[≠] p,
      IsTameAt ι v (fun z => ambientVector ι (v.map z).2 (η z)) b z) :
    ∃ b, ∀ z ∈ v.interior, IsTameAt ι v (fun z => ambientVector ι (v.map z).2 (η z)) b z := by
  have hcpt : CompactSpace v.Domain := hv.1
  have hT2 : T2Space v.Domain := hv.2.1
  have hvs := hv.2.2.2.2.1
  refine exists_isTameAt fun p => ?_
  by_cases hp : p ∈ v.interior
  · by_cases hpi : p ∈ immersedPart v
    · obtain ⟨b, hb⟩ := exists_isTameAt_of_mem_immersedPart hι hι2 hα hv hpi
        ((hη.contMDiffOn_ambientVector hι).contMDiffAt (isOpen_punctured.mem_nhds hp))
      exact ⟨b, hb.mono fun z hz _ => hz⟩
    · obtain ⟨g, V, hg, hV, hη'⟩ := h1 p ⟨hp, hpi⟩
      obtain ⟨b, hb⟩ := exists_isTameAt_comp (v := v) hι hι1 hι2 (contMDiff_ambientVector hg hV hι)
      refine ⟨b, ?_⟩
      filter_upwards [hη'.eventually_nhds] with z hz hzi
      refine (hb z ((hvs.contMDiffAt (isOpen_punctured.mem_nhds hzi)).mdifferentiableAt
        (by simp))).congr ?_
      filter_upwards [hz] with y hy
      exact congrArg (ambientVector ι _) hy
  · obtain ⟨b, hb⟩ := h2 p (not_not.1 hp)
    exact ⟨b, (eventually_nhdsWithin_iff.1 hb).mono fun z hz hzi => hz fun h => hp (h ▸ hzi)⟩

end FarFloer.Taubes
