/-
The Poincaré series is dual to the restriction of invariant Beltrami coefficients.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.CosetTheta

/-!
# The pairing dual to the Poincaré series

An invariant Beltrami coefficient `ν` of the group restricts to one of the subgroup `H`, and its
pairing with a form of `H` on a fundamental set of `H` is its pairing with the Poincaré series
on a fundamental set of the group.  This is the derivative of the skinning map.

## Main results

* `Kleinian.PoincareSeries.AutomorphicData.setIntegral_mul_theta`: the pairing.
* `Kleinian.PoincareSeries.inter_iUnion_ae_eq`: translates that cover.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace Kleinian.PoincareSeries

variable {G : Type*} {ι : Type*} [Group G] {T : G → ℂ → ℂ} {Ω : Set ℂ}

omit [Group G] in
/-- When the translates of `F` cover `Ω` up to a null set, nothing of a subset is left out. -/
theorem inter_iUnion_ae_eq {D F : Set ℂ} (hDΩ : D ⊆ Ω)
    (hcover : ∀ᵐ z, z ∈ Ω → z ∈ ⋃ g, T g '' F) :
    (D ∩ ⋃ g, T g '' F : Set ℂ) =ᵐ[volume] D := by
  refine EventuallyLE.antisymm inter_subset_left.eventuallyLE ?_
  filter_upwards [hcover] with z hz hzD
  exact ⟨hzD, hz (hDΩ hzD)⟩

/-- The product of an invariant line field with an automorphic form is an invariant density. -/
theorem normSq_smul_mul {S f ν : ℂ → ℂ} {z : ℂ}
    (hν : ν (S z) * conj (deriv S z) = ν z * deriv S z) :
    Complex.normSq (deriv S z) • (ν (S z) * f (S z)) = ν z * pullback S f z := by
  rw [Complex.real_smul, ← Complex.mul_conj, pullback]
  linear_combination deriv S z * f (S z) * hν

namespace AutomorphicData

variable [Countable G] [Countable ι] {H : Subgroup G} {s : ι → G} {D F : Set ℂ} {φ : ℂ → ℂ}
  (hd : AutomorphicData T Ω H s D φ) (hF : MeasurableSet F) (hFΩ : F ⊆ Ω)
  (hw : IsWandering T F)
include hd hF hFΩ hw

/-- **The pairing.**  An invariant bounded coefficient pairs with the series on `F` as with the
form on the part of `D` covered by the translates of `F`. -/
theorem setIntegral_mul_theta (hφm : AEStronglyMeasurable φ (volume.restrict Ω)) {ν : ℂ → ℂ}
    {M : ℝ} (hνm : AEStronglyMeasurable ν (volume.restrict Ω))
    (hνb : ∀ᵐ z, z ∈ Ω → ‖ν z‖ ≤ M)
    (hν : ∀ g, ∀ᵐ z, z ∈ Ω → ν (T g z) * conj (deriv (T g) z) = ν z * deriv (T g) z) :
    ∫ z in F, ν z * cosetTheta T s φ z = ∫ z in D ∩ ⋃ g, T g '' F, ν z * φ z := by
  have hbd : ∀ {S : Set ℂ}, MeasurableSet S → S ⊆ Ω → ∀ {f : ℂ → ℂ}, IntegrableOn f S →
      IntegrableOn (fun z => ν z * f z) S := fun hS hSΩ f hf =>
    hf.bdd_mul (hνm.mono_set hSΩ) ((ae_restrict_iff' hS).2 (hνb.mono fun z hz h => hz (hSΩ h)))
  have hterm : ∀ i, ∫ z in T (s i) '' F, ν z * φ z =
      ∫ z in F, ν z * pullback (T (s i)) φ z := fun i => by
    rw [hd.action.setIntegral_image _ hF hFΩ]
    refine setIntegral_congr_ae hF ?_
    filter_upwards [hν (s i)] with z hz hzF
    exact normSq_smul_mul (hz (hFΩ hzF))
  have hsum := hd.action.hasSum_integral_translate (h := fun z => ν z * φ z) hd.bijective
    hd.measurableSet hd.subset hd.isWandering hF hFΩ hw (fun k hk => ?_) ?_
    (hbd hd.measurableSet hd.subset hd.integrableOn) fun i =>
      hbd (hd.action.measurableSet_image _ hF hFΩ) (hd.action.subset_image _ hFΩ)
        (hd.integrableOn_image hF hFΩ hw hφm i)
  · rw [← hsum.tsum_eq, tsum_congr hterm, integral_tsum_of_summable_integral_norm
      (fun i => hbd hF hFΩ (hd.integrableOn_term hF hFΩ hw hφm i))]
    · simp only [cosetTheta, tsum_mul_left]
    refine ((hd.hasSum_mass_term hF hFΩ hw hφm).summable.mul_left M).of_nonneg_of_le
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
    rw [mass, ← integral_const_mul]
    refine integral_mono_ae (hbd hF hFΩ (hd.integrableOn_term hF hFΩ hw hφm i)).norm
      ((hd.integrableOn_term hF hFΩ hw hφm i).norm.const_mul M)
      ((ae_restrict_iff' hF).2 ?_)
    filter_upwards [hνb] with z hz hzF
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hz (hFΩ hzF)) (norm_nonneg _)
  · filter_upwards [hν k] with z hz hzΩ
    rw [normSq_smul_mul (hz hzΩ), hd.pullback_eq k hk z hzΩ]
  · filter_upwards [hd.support] with z hz hzΩ h0
    exact hz hzΩ (right_ne_zero_of_mul h0)

end AutomorphicData

end Kleinian.PoincareSeries
