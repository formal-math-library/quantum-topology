/-
Tilings and differentials seen through a univalent map.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscTransfer
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# A tiling seen through a univalent map

A univalent map `q` of a tiled set carries the tiling to one of its image, for a group acting
there by the same maps seen through `q`.  An invariant differential pulled back by the inverse `p`
of `q` is invariant on the image, with the same mass on corresponding sets.

## Main results

* `Kleinian.Gluing.hasDerivAt_leftInverse`: the derivative of the inverse.
* `Kleinian.Gluing.isTiling_univalentImage`: the tiling of the image.
* `Kleinian.Gluing.pullback_univalentImage`: invariance of the differential on the image.
* `Kleinian.Gluing.setLIntegral_univalentImage`: its mass.
-/

open MeasureTheory Set Filter Topology Function Complex
open Kleinian.PoincareSeries
open scoped ENNReal

noncomputable section

namespace Kleinian.Gluing

variable {G G' : Type*} [Group G] [Group G'] {T : G → ℂ → ℂ} {T' : G' → ℂ → ℂ}
  {U F : Set ℂ} {q p : ℂ → ℂ}

/-- The derivative of the inverse of a univalent map. -/
theorem hasDerivAt_leftInverse (hU : IsOpen U) (hq : DifferentiableOn ℂ q U) (hi : InjOn q U)
    (hp : ∀ z ∈ U, p (q z) = z) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt p (deriv q z)⁻¹ (q z) := by
  have hopen : ∀ O : Set ℂ, IsOpen O → IsOpen (q '' (O ∩ U)) := fun O hO =>
    Port.isOpen_image_of_continuousOn_injOn (hO.inter hU)
      (hq.continuousOn.mono inter_subset_right) (hi.mono inter_subset_right)
  have hcont : ContinuousAt p (q z) := fun N hN => by
    rw [hp z hz] at hN
    obtain ⟨O, hON, hO, hzO⟩ := mem_nhds_iff.1 hN
    rw [Filter.mem_map]
    refine Filter.mem_of_superset ((hopen O hO).mem_nhds ⟨z, ⟨hzO, hz⟩, rfl⟩) ?_
    rintro _ ⟨w, ⟨hwO, hwU⟩, rfl⟩
    exact hON (by rwa [hp w hwU])
  refine HasDerivAt.of_local_left_inverse (f := q) hcont ?_
    (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hq hi hz) ?_
  · rw [hp z hz]
    exact (hq.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  · filter_upwards [(hopen univ isOpen_univ).mem_nhds ⟨z, ⟨mem_univ _, hz⟩, rfl⟩]
    rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
    rw [hp w hw]

/-- The inverse of a univalent map is holomorphic on the image. -/
theorem differentiableOn_leftInverse (hU : IsOpen U) (hq : DifferentiableOn ℂ q U)
    (hi : InjOn q U) (hp : ∀ z ∈ U, p (q z) = z) : DifferentiableOn ℂ p (q '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (hasDerivAt_leftInverse hU hq hi hp hz).differentiableAt.differentiableWithinAt

/-- **The tiling of the image.** -/
theorem isTiling_univalentImage [Countable G] (h : IsTiling T U F) (hq : DifferentiableOn ℂ q U)
    (hi : InjOn q U) (hd : ∀ b, DifferentiableOn ℂ (T' b) (q '' U))
    (h1 : ∀ v ∈ q '' U, T' 1 v = v) (hm : ∀ a b, ∀ v ∈ q '' U, T' (a * b) v = T' a (T' b v))
    (hto : ∀ b, ∃ a, ∀ z ∈ U, T' b (q z) = q (T a z))
    (hfrom : ∀ a, ∃ b, ∀ z ∈ U, T' b (q z) = q (T a z))
    (hfaith : ∀ b, (∀ v ∈ q '' U, T' b v = v) → b = 1) :
    IsTiling T' (q '' U) (q '' F) := by
  choose σ hσ using hto
  have hmaps : ∀ b, MapsTo (T' b) (q '' U) (q '' U) := by
    rintro b _ ⟨z, hz, rfl⟩
    exact ⟨T (σ b) z, h.mapsTo _ hz, (hσ b z hz).symm⟩
  have hσi : Injective σ := fun b b' e => by
    refine (inv_mul_eq_one.1 (hfaith (b'⁻¹ * b) ?_)).symm
    rintro _ ⟨z, hz, rfl⟩
    rw [hm _ _ _ ⟨z, hz, rfl⟩, hσ b z hz, e, ← hσ b' z hz, ← hm _ _ _ ⟨z, hz, rfl⟩,
      inv_mul_cancel, h1 _ ⟨z, hz, rfl⟩]
  have hnull : ∀ S ⊆ U, volume S = 0 → volume (q '' S) = 0 := fun S hS h0 =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      ((hq.restrictScalars ℝ).mono hS) h0
  refine ⟨Port.isOpen_image_of_continuousOn_injOn h.isOpen hq.continuousOn hi,
    h.measurableSet.image_of_continuousOn_injOn (hq.continuousOn.mono h.subset)
      (hi.mono h.subset), image_mono h.subset, hd, hmaps, h1, hm, ?_, fun b b' hne => ?_, ?_⟩
  · refine ae_le_set.2 (measure_mono_null ?_ (hnull (U \ ⋃ a, T a '' F) sdiff_subset
      (ae_le_set.1 h.cover)))
    rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
    refine ⟨z, ⟨hz, fun hc => hn ?_⟩, rfl⟩
    obtain ⟨a, w, hw, rfl⟩ := mem_iUnion.1 hc
    obtain ⟨b, hb⟩ := hfrom a
    exact mem_iUnion.2 ⟨b, q w, mem_image_of_mem q hw, hb w (h.subset hw)⟩
  · have himg : ∀ b, T' b '' (q '' F) = q '' (T (σ b) '' F) := fun b => by
      rw [image_image, image_image]
      exact image_congr fun w hw => hσ b w (h.subset hw)
    have hsub : ∀ a, T a '' F ⊆ U := fun a => (image_mono h.subset).trans (h.mapsTo a).image_subset
    show volume (T' b '' (q '' F) ∩ T' b' '' (q '' F)) = 0
    rw [himg, himg, ← hi.image_inter (hsub _) (hsub _)]
    exact hnull _ (inter_subset_left.trans (hsub _)) (h.aedisjoint (hσi.ne hne))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨N, hN, hfin⟩ := h.exists_finite z hz
    obtain ⟨O, hON, hO, hzO⟩ := mem_nhds_iff.1 hN
    refine ⟨q '' (O ∩ U), (Port.isOpen_image_of_continuousOn_injOn (hO.inter h.isOpen)
      (hq.continuousOn.mono inter_subset_right) (hi.mono inter_subset_right)).mem_nhds
        ⟨z, ⟨hzO, hz⟩, rfl⟩, (hfin.preimage hσi.injOn).subset ?_⟩
    rintro b ⟨_, ⟨_, ⟨⟨w, hw, rfl⟩, -⟩, rfl⟩, w', hw', he⟩
    rw [hσ b w hw.2] at he
    exact ⟨w', ⟨w, ⟨hON hw.1, hw.2⟩, hi (h.mapsTo _ hw.2) hw'.2 he.symm⟩, hON hw'.1⟩

/-- **Invariance on the image.** -/
theorem pullback_univalentImage (hU : IsOpen U) (hq : DifferentiableOn ℂ q U) (hi : InjOn q U)
    (hp : ∀ z ∈ U, p (q z) = z) {φ S R : ℂ → ℂ} (hS : DifferentiableOn ℂ S (q '' U))
    (hR : DifferentiableOn ℂ R U) (hRU : MapsTo R U U)
    (hRS : ∀ z ∈ U, S (q z) = q (R z)) (hφ : ∀ z ∈ U, pullback R φ z = φ z) {v : ℂ}
    (hv : v ∈ q '' U) : pullback S (pullback p φ) v = pullback p φ v := by
  have hV : IsOpen (q '' U) := Port.isOpen_image_of_continuousOn_injOn hU hq.continuousOn hi
  obtain ⟨z, hz, rfl⟩ := hv
  have hpz := hasDerivAt_leftInverse hU hq hi hp hz
  have hev : p ∘ S =ᶠ[𝓝 (q z)] R ∘ p := by
    filter_upwards [hV.mem_nhds ⟨z, hz, rfl⟩]
    rintro _ ⟨w, hw, rfl⟩
    rw [comp_apply, comp_apply, hRS w hw, hp _ (hRU hw), hp w hw]
  have hchain := hev.deriv_eq
  rw [deriv_comp (q z) (by rw [hRS z hz]; exact
      (hasDerivAt_leftInverse hU hq hi hp (hRU hz)).differentiableAt)
      (hS.differentiableAt (hV.mem_nhds ⟨z, hz, rfl⟩)),
    deriv_comp (q z) (by rw [hp z hz]; exact hR.differentiableAt (hU.mem_nhds hz))
      hpz.differentiableAt, hp z hz] at hchain
  simp only [pullback]
  rw [mul_assoc, ← mul_pow, hchain, hRS z hz, hp _ (hRU hz), hp z hz, mul_pow, ← mul_assoc]
  congr 1
  exact hφ z hz

/-- **The mass on the image.** -/
theorem setLIntegral_univalentImage (hU : IsOpen U) (hq : DifferentiableOn ℂ q U)
    (hi : InjOn q U) (hp : ∀ z ∈ U, p (q z) = z) (φ : ℂ → ℂ) {S : Set ℂ}
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∫⁻ v in q '' S, ‖pullback p φ v‖ₑ = ∫⁻ z in S, ‖φ z‖ₑ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv q z)).restrictScalars ℝ)
    (fun z hz => ((hq.differentiableAt
      (hU.mem_nhds (hSU hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hi.mono hSU)]
  refine setLIntegral_congr_fun hS fun z hz => ?_
  have hne : normSq (deriv q z) ≠ 0 :=
    normSq_eq_zero.not.2 (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU hq hi (hSU hz))
  rw [enorm_pullback, hp z (hSU hz), (hasDerivAt_leftInverse hU hq hi hp (hSU hz)).deriv,
    ← mul_assoc, map_inv₀]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, LinearMap.det_ring,
    Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _), ← ENNReal.ofReal_mul,
    normSq_nonneg, hne]

end Kleinian.Gluing
