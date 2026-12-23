/-
The circles of a framed Heegaard diagram see the surface and the framing near them only.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseElement
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ZeroChart

/-!
# Circles of a framed diagram and their surroundings

Whether a circle is a lower or an upper circle of a framed Heegaard diagram, with given rotation and
twist, depends on the surface and on the framing near the circle only.  The chart at its base point
is made so small that its image lies near the circle.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isSurfaceChart_range_subset`: charts with a small image.
* `FurtherProofs.KuperbergFramed.exists_isZeroChart_of_eventually_sign`: the charts at a zero of
  the combing.
* `FurtherProofs.KuperbergFramed.isLowerCircle_of_eventually`, `isUpperCircle_of_eventually`: the
  circles.
-/

open Set Filter Metric Kuperberg Manifold
open scoped ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ}
  {χ χ' : EuclideanSpace ℝ (Fin 3) → M} {w : ℤ}

/-- The index of the combing depends on the chart near the unit disc only. -/
theorem hasCombingIndex_congr_chart (hχ : HasCombingIndex F χ w)
    (he : ∀ v ∈ unitDisc, χ' =ᶠ[𝓝 v] χ) : HasCombingIndex F χ' w := by
  obtain ⟨a, ha, hper, hang⟩ := hχ
  refine ⟨a, ha, hper, fun s => ?_⟩
  have h1 := he !₂[Real.cos s, Real.sin s, 0] ⟨by simp, by
    rw [← planePoint_exp, norm_planePoint, Circle.norm_coe]⟩
  have key : ∀ q, q = χ !₂[Real.cos s, Real.sin s, 0] → ∀ w : EuclideanSpace ℝ (Fin 3),
      (F q).symm w = (F (χ !₂[Real.cos s, Real.sin s, 0])).symm w := by
    rintro _ rfl w
    rfl
  have h2 (u : EuclideanSpace ℝ (Fin 3)) : (F (χ' !₂[Real.cos s, Real.sin s, 0])).symm
      (mfderiv (𝓡 3) (𝓡 3) χ' !₂[Real.cos s, Real.sin s, 0] u) =
      (F (χ !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) (𝓡 3) χ !₂[Real.cos s, Real.sin s, 0] u) :=
    (key _ h1.eq_of_nhds _).trans (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) => (F (χ !₂[Real.cos s, Real.sin s, 0])).symm (L u)) h1.mfderiv_eq)
  rw [h2, h2]
  exact hang s

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The image of a chart of a surface can be made small** without a change on a given ball. -/
theorem exists_isSurfaceChart_range_subset (hχ : IsSurfaceChart o h χ) {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) : ∃ χ', IsSurfaceChart o h χ' ∧ (∀ v, ‖v‖ ≤ r → χ' v = χ v) ∧
      range χ' ⊆ χ '' ball 0 R := by
  obtain ⟨h1, h2, h3, h4⟩ := hχ
  obtain ⟨ψ, σ, hψ, hσ, hψR, hσψ, -, hψr, hray⟩ :=
    exists_radialSqueeze (E := EuclideanSpace ℝ (Fin 3)) hr.le hrR
  have hψo : (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) ψ := fun v =>
    Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun v _ => (hψ.contMDiff v).of_le (by simp)) (fun v _ => bijective_mfderiv_of_leftInverse
        (hψ.contMDiff.mdifferentiableAt (by simp)) ((hσ.contDiffAt (isOpen_ball.mem_nhds
          (mem_ball_zero_iff.2 (hψR v)))).contMDiffAt.mdifferentiableAt (by simp))
        (.of_forall hσψ) rfl) (mem_univ 0) (Orientation.preservesAt_of_eventuallyEq_id _
          (eventually_of_mem (ball_mem_nhds 0 hr) fun v hv =>
            hψr v (mem_ball_zero_iff.1 hv).le)) (mem_univ v)
  refine ⟨fun v => χ (ψ v), ⟨h1.comp hψ.contMDiff,
    h2.comp (Function.LeftInverse.injective hσψ), h3.comp hψo (h1.mdifferentiable (by simp))
      (hψ.contMDiff.mdifferentiable (by simp)), fun v => ?_⟩,
    fun v hv => congrArg χ (hψr v hv), ?_⟩
  · obtain ⟨a, ha, e⟩ := hray v
    rw [h4, e, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos ha, one_mul]
  · rintro _ ⟨v, rfl⟩
    exact ⟨ψ v, mem_ball_zero_iff.2 (hψR v), rfl⟩

/-- **The image of a chart at a zero of the combing can be made small.** -/
theorem exists_isZeroChart_range_subset (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hχ : IsZeroChart o F h χ w) {U : Set M} (hU : U ∈ 𝓝 (χ 0)) :
    ∃ χ', IsZeroChart o F h χ' w ∧ χ' 0 = χ 0 ∧ range χ' ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ :=
    Metric.mem_nhds_iff.1 (hχ.1.1.continuous.continuousAt.preimage_mem_nhds hU)
  set r := min (ε / 3) 1
  have hr : 0 < r := lt_min (by positivity) one_pos
  have h1 := isZeroChart_comp_smul hF hh hχ hr (min_le_right _ _)
  obtain ⟨χ', h2, h3, h4⟩ :=
    exists_isSurfaceChart_range_subset h1.1 (r := 2) (R := 3) two_pos (by norm_num)
  have h5 : ∀ v ∈ unitDisc, χ' =ᶠ[𝓝 v] fun v => χ (r • v) := fun v hv =>
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hv.2.trans_lt one_lt_two)))
      fun u hu => h3 u (mem_ball_zero_iff.1 hu).le
  refine ⟨χ', ⟨h2, fun v hv h6 => h1.2.1 v hv (by rwa [(h5 v hv).eq_of_nhds] at h6),
    hasCombingIndex_congr_chart h1.2.2 h5⟩, (h3 0 (by simp)).trans (by simp), h4.trans ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine hsub (mem_ball_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg hr.le]
  nlinarith [mem_ball_zero_iff.1 hv, norm_nonneg v, min_le_left (ε / 3) 1]

/-- **A zero of the combing** has charts for all surfaces and framings which agree with the given
ones near it. -/
theorem exists_isZeroChart_of_eventually_sign (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h')
    (hχ : IsZeroChart o F h χ w) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ 0) ≠ 0)
    (hreg' : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (χ 0) ≠ 0)
    (hs : ∀ᶠ p in 𝓝 (χ 0), SignType.sign (h' p) = SignType.sign (h p) ∧ G p = F p) :
    ∃ χ', IsZeroChart o G h' χ' w ∧ χ' 0 = χ 0 := by
  obtain ⟨χ', ⟨h1, h2, a, ha, hper, hang⟩, h3, h4⟩ := exists_isZeroChart_range_subset hF hh hχ
    (hs.eventually_nhds.and (((isOpen_setOf_mfderiv_ne_zero hh).eventually_mem hreg).and
      ((isOpen_setOf_mfderiv_ne_zero hh').eventually_mem hreg')))
  have h5 v := h4 (mem_range_self v)
  refine ⟨χ', ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun v => (h5 v).1.self_of_nhds.1.trans (h1.2.2.2 v)⟩,
    fun v hv h6 => h2 v hv ?_, a, ha, hper, fun s => ?_⟩, h3⟩
  · obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (hh.mdifferentiableAt (by simp))
      (hh'.mdifferentiableAt (by simp)) ((h5 v).1.mono fun _ h7 => h7.1)
      (apply_eq_zero_of_mem h1 hv.1) (h5 v).2.1 (h5 v).2.2
    have h7 i : frameGradient G h' (χ' v) i = r * frameGradient F h (χ' v) i := by
      rw [frameGradient, (h5 v).1.self_of_nhds.2]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) e
    simpa only [IsCombingZero, h7, mul_eq_zero, hr.ne', false_or] using h6
  · rw [(h5 _).1.self_of_nhds.2]
    exact hang s

/-- The rotation, the twist and the chart at the base point of a circle depend on the surface and on
the framing near the circle only. -/
private theorem circle_of_eventually {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ η : ℝ → ℝ}
    (hc : IsCircleRotation F h c σ ϑ η θ ψ₀ ∧ (∃ m : ℤ, θ = m + 1 / 2) ∧
      ∃ χ, IsBaseChart o F h χ ∧ χ 0 = c 1) (hc0 : ∀ z, h (c z) = 0) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c z) ≠ 0)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg' : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (c z) ≠ 0)
    (hs : ∀ᶠ p in 𝓝ˢ (range c), SignType.sign (h' p) = SignType.sign (h p) ∧ G p = F p) :
    IsCircleRotation G h' c σ ϑ η θ ψ₀ ∧ (∃ m : ℤ, θ = m + 1 / 2) ∧
      ∃ χ, IsBaseChart o G h' χ ∧ χ 0 = c 1 := by
  have hs' z : ∀ᶠ p in 𝓝 (c z), SignType.sign (h' p) = SignType.sign (h p) ∧ G p = F p :=
    hs.filter_mono (nhds_le_nhdsSet (mem_range_self z))
  obtain ⟨h1, h2, χ, hχ, h3⟩ := hc
  refine ⟨isCircleRotation_congr (isCircleRotation_of_exists_mul h1 fun z => ?_) fun z =>
    (hs' z).self_of_nhds.2, h2, ?_⟩
  · obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (hh.mdifferentiableAt (by simp))
      (hh'.mdifferentiableAt (by simp)) ((hs' z).mono fun _ h4 => h4.1) (hc0 z) (hreg z) (hreg' z)
    exact ⟨r, hr, fun i => congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
      L (F (c z) (EuclideanSpace.single i 1))) e⟩
  · obtain ⟨χ', h4, h5⟩ := exists_isZeroChart_of_eventually_sign hF hh hh' hχ (h3 ▸ hreg 1)
      (h3 ▸ hreg' 1) (h3 ▸ hs' 1)
    exact ⟨χ', h4, h5.trans h3⟩

/-- **Lower circles are a local notion.** Whether a circle is a lower circle of a framed diagram
depends on the surface and on the framing near this circle only. -/
theorem isLowerCircle_of_eventually {c : Circle → M} {θ ψ₀ : ℝ} {ϑ η : ℝ → ℝ}
    (hc : IsLowerCircle o F h c θ ϑ η ψ₀) (hc0 : ∀ z, h (c z) = 0) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c z) ≠ 0)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg' : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (c z) ≠ 0)
    (hs : ∀ᶠ p in 𝓝ˢ (range c), SignType.sign (h' p) = SignType.sign (h p) ∧ G p = F p) :
    IsLowerCircle o G h' c θ ϑ η ψ₀ :=
  circle_of_eventually hc hc0 hF hh hreg hh' hreg' hs

/-- **Upper circles are a local notion** in the same sense. -/
theorem isUpperCircle_of_eventually {c : Circle → M} {θ ψ₀ : ℝ} {ϑ η : ℝ → ℝ}
    (hc : IsUpperCircle o F h c θ ϑ η ψ₀) (hc0 : ∀ z, h (c z) = 0) (hF : IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c z) ≠ 0)
    (hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h') (hreg' : ∀ z, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (c z) ≠ 0)
    (hs : ∀ᶠ p in 𝓝ˢ (range c), SignType.sign (h' p) = SignType.sign (h p) ∧ G p = F p) :
    IsUpperCircle o G h' c θ ϑ η ψ₀ :=
  circle_of_eventually hc hc0 hF hh hreg hh' hreg' hs

end FurtherProofs.KuperbergFramed
