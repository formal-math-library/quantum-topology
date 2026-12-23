/-
Sections along a holomorphic curve modulo its tangent planes.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameOperator
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes

/-!
# Quotients by the tangent planes

A section along a holomorphic curve is a multiple of a given one, modulo tangent vectors.  The
coefficient is a smooth function, also at the critical points of the curve, and the equation of
holomorphic curves acts on it.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_quotientFunction`: the coefficient is smooth.
* `FarFloer.Taubes.IsTransverseFrame.surfaceOperator_eq`: the operator on the coefficients.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

variable (α J) in
/-- The part of the vector `w` at a point over `x` that is orthogonal to the complex multiples of
`d`. -/
def linePart (x : M) (d w : ℝ × Space) : ℝ × Space :=
  w - complexLine α J x d (quotientMap α J x d w)

theorem normalPart_eq_linePart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {d : ℝ × Space} {a c : ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0) (h : curveDeriv v z a = complexLine α J (v.map z).2 d c) (w : ℝ × Space) :
    normalPart α J v z w = linePart α J (v.map z).2 d w := by
  rw [normalPart_apply hα hJ hz ha w, h, quotientMap_complexLine_left hα hJ,
    complexLine_complexLine hα hJ, mul_right_comm, inv_mul_cancel₀ hc, one_mul, linePart]

theorem IsSmoothAlong.linePart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {U : Set v.Domain} (hU : IsOpen U) {d η : v.Domain → ℝ × Space} (hd : IsSmoothAlong v d U)
    (hd0 : ∀ z ∈ U, d z ≠ 0) (hη : IsSmoothAlong v η U) :
    IsSmoothAlong v (fun z => linePart α J (v.map z).2 (d z) (η z)) U :=
  (hη.add hU (hd.complexLine hα hJ hU (hd.contMDiffOn_quotientMap hα hJ hU hd0 hη).neg)).congr
    fun z _ => by rw [FarFloer.Taubes.linePart, sub_eq_add_neg, ← map_neg]

/-- **Quotients by the tangent planes** extend smoothly over the critical points of the curve. -/
theorem IsTransverseFrame.exists_quotient (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsTransverseFrame α J v σ l e X T A) {z₀ : v.Domain} (hz₀ : z₀ ∈ v.interior) :
    ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ v.interior ∧ (∀ z ∈ U, z ≠ z₀ → z ∈ immersedPart v) ∧
      ∀ (η : v.Domain → ℝ × Space) (W : Set v.Domain), IsOpen W → W ⊆ U → IsSmoothAlong v η W →
        ∃ g : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g W ∧
          (∀ z ∈ W ∩ immersedPart v, g z = normalQuotient α J v e z (η z)) ∧
            ∀ z ∈ W, η z = 0 → g z = 0 := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  obtain ⟨d, U, m, hU, hzU, hd, h⟩ :=
    exists_curveDeriv_eq (J := ⟨J, hJ⟩) hα hv.isCurve hz₀
  have := Parametrisation.neBot_nhdsNE z₀
  -- near the point the other points are not critical
  have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ U ∩ v.interior ∧ (z ≠ z₀ → z ∈ immersedPart v) := by
    filter_upwards [(hU.inter isOpen_punctured).mem_nhds ⟨hzU, hz₀⟩, eventually_nhdsWithin_iff.1
      (eventually_mem_immersedPart_of_mem (J := ⟨J, hJ⟩) hα hv.isCurve hz₀)] with z h2 h3
    exact ⟨h2, h3⟩
  have h2 {z : v.Domain} (hz : z ∈ U) (hzi : z ∈ immersedPart v) (w : ℝ × Space) :
      normalPart α J v z w = linePart α J (v.map z).2 (d z) w :=
    normalPart_eq_linePart hα hJ (hv.isCurve.2.2.2.2.2.1 z hzi.1) one_ne_zero (fun h0 =>
      one_ne_zero (α := ℂ) (hzi.2 (((h z hz).2 1).trans (by rw [h0, map_zero, map_zero]))))
        ((h z hz).2 1) w
  have hN := (hd.mono inter_subset_left).linePart hα hJ (hU.inter isOpen_punctured)
    (fun z hz => (h z hz.1).1) (hv.isSmoothAlong.mono inter_subset_right)
  -- the section is not tangent to the curve at the point
  have h3 : linePart α J (v.map z₀).2 (d z₀) (e z₀) ≠ 0 := by
    by_cases hi : z₀ ∈ immersedPart v
    · rw [← h2 hzU hi]
      exact hv.normalPart_ne_zero z₀ hi
    · obtain ⟨c, hc, h4⟩ := (hv.isPullbackAt z₀ ⟨hz₀, hi⟩).2
      have h5 := (hN.contMDiffOn_metricForm hα hJ (hU.inter isOpen_punctured)
        hN).continuousOn.continuousAt ((hU.inter isOpen_punctured).mem_nhds ⟨hzU, hz₀⟩)
      have h6 := ge_of_tendsto (h5.sqrt.tendsto.mono_left nhdsWithin_le_nhds) (h4.mp
        ((eventually_nhdsWithin_of_eventually_nhds h1).mp (eventually_mem_nhdsWithin.mono
          fun z hz h6 h7 => h7.trans_eq (congrArg (metricLength α J (v.map z).2)
            (h2 h6.1.1 (h6.2 hz) (e z))))))
      intro h7
      rw [h7, map_zero, Real.sqrt_zero] at h6
      exact hc.not_ge h6
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (h1.and
    (hN.eventually_ne_zero hα hJ (hU.inter isOpen_punctured) ⟨hzU, hz₀⟩ h3))
  refine ⟨V, hVo, hzV, fun z hz => (hV z hz).1.1.2, fun z hz => (hV z hz).1.2,
    fun η W hW hWV hη => ⟨fun z => quotientMap α J (v.map z).2
      (linePart α J (v.map z).2 (d z) (e z)) (linePart α J (v.map z).2 (d z) (η z)), ?_,
        fun z hz => ?_, fun z _ h0 => ?_⟩⟩
  · have h4 : W ⊆ U ∩ v.interior := fun z hz => (hV z (hWV hz)).1.1
    exact (hN.mono h4).contMDiffOn_quotientMap hα hJ hW (fun z hz => (hV z (hWV hz)).2)
      ((hd.mono (h4.trans inter_subset_left)).linePart hα hJ hW (fun z hz => (h z (h4 hz).1).1) hη)
  · have h4 := (hV z (hWV hz.1)).1.1.1
    rw [normalQuotient, h2 h4 hz.2, h2 h4 hz.2]
    exact quotientMap_apply _ _ _
  · simp [h0, linePart]

/-- The quotient of a smooth section by the tangent planes is a smooth function. -/
theorem IsTransverseFrame.exists_quotientFunction (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior) :
    ∃ t : v.Domain → ℂ, (∀ p ∈ v.punctures, t p = 0) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t v.interior ∧
        (∀ z ∈ immersedPart v, t z = normalQuotient α J v e z (η z)) ∧
          ∀ z ∈ v.interior, η z = 0 → t z = 0 := by
  classical
  choose! U hU hzU hUv hUi h using fun z₀ (hz₀ : z₀ ∈ v.interior) => hv.exists_quotient hα hJ hz₀
  choose! g hg hgi hg0 using fun z₀ (hz₀ : z₀ ∈ v.interior) =>
    h z₀ hz₀ η (U z₀) (hU z₀ hz₀) subset_rfl (hη.mono (hUv z₀ hz₀))
  refine ⟨fun z => if z ∈ v.interior then g z z else 0, fun p hp => if_neg (not_not.2 hp),
    fun z hz => ?_, fun z hz => ?_, fun z hz h0 => ?_⟩
  · refine (((hg z hz).contMDiffAt ((hU z hz).mem_nhds (hzU z hz))).congr_of_eventuallyEq
      ?_).contMDiffWithinAt
    filter_upwards [(hU z hz).mem_nhds (hzU z hz)] with y hy
    rw [if_pos (hUv z hz hy)]
    obtain rfl | hyz := eq_or_ne y z
    · rfl
    · have hyi := hUi z hz y hy hyz
      rw [hgi z hz y ⟨hy, hyi⟩, hgi y hyi.1 y ⟨hzU y hyi.1, hyi⟩]
  · exact (if_pos hz.1).trans (hgi z hz.1 z ⟨hzU z hz.1, hz⟩)
  · exact (if_pos hz).trans (hg0 z hz z (hzU z hz) h0)

/-- **The operator in the quotients.** -/
theorem IsTransverseFrame.surfaceOperator_eq (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    {η : v.Domain → ℝ × Space} (hη : IsSmoothAlong v η v.interior) {t : v.Domain → ℂ}
    (ht : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ t v.interior)
    (h : ∀ z ∈ immersedPart v, t z = normalQuotient α J v e z (η z)) {z : v.Domain}
    (hz : z ∈ immersedPart v) : surfaceOperator v X T t z = sectionVariation α J v e X η z := by
  have := hv.isCurve.2.1
  have := hv.isCurve.2.2.2.1
  have hh := hv.isCurve.2.2.2.2.2.1
  have h0 {y : v.Domain} (hy : y ∈ immersedPart v) : curveDeriv v y 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hy.2 (h.trans (map_zero _).symm))
  have h1 {y : v.Domain} (hy : y ∈ immersedPart v) :=
    normalPart_normalPart hα hJ (hh y hy.1) (h0 hy)
  have h2 (w : ℝ × Space) : normalQuotient α J v e z w =
      quotientMap α J (v.map z).2 (normalPart α J v z (e z)) w :=
    (quotientMap_apply _ _ _).symm.trans
      (quotientMap_normalPart hα hJ (hh z hz.1) (h0 hz) (h1 hz _) w)
  have hs : IsSmoothAlong v (frameSection α J v e t ()) v.interior :=
    hv.isSmoothAlong.complexLine hα hJ isOpen_punctured ht
  rw [← hv.sectionVariation_eq t ht z hz, sectionVariation, sectionVariation, h2, h2]
  refine quotientMap_linearisedEquation_eq hα hJ hv.isCurve.2.2.2.2.1 hh hz.1 hz.2
    (hs.isDifferentiableAlong (isOpen_punctured.mem_nhds hz.1))
    (hη.isDifferentiableAlong (isOpen_punctured.mem_nhds hz.1)) ?_ (h1 hz _) _
  filter_upwards [(isOpen_immersedPart (J := ⟨J, hJ⟩) hα hv.isCurve).mem_nhds hz] with y hy
  refine (normalPart_complexLine hα hJ (hh y hy.1) _ _).trans ?_
  rw [h y hy, normalQuotient, ← quotientMap_apply,
    quotientMap_normalPart hα hJ (hh y hy.1) (h0 hy) (h1 hy _)]
  exact complexLine_quotientMap_eq hα hJ (hh y hy.1) (h0 hy) (h1 hy _)
    (hv.normalPart_ne_zero y hy) _

end FarFloer.Taubes
