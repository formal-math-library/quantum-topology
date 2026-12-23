/-
Curves that continue along rays of a disc.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Curves that stay in a disc before and after the unit interval

A curve that starts and ends along rays of a disc is changed outside the unit interval so that it
stays in the disc there.

## Main result

* `FurtherProofs.ContactClass.exists_ray_extension`: the curve.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {χ : ℂ → M} {a b : ℂ} {U : Set ℂ}

/-- A curve that starts along a ray of a disc is changed before its start so that it stays in the
disc there. -/
theorem exists_ray_before (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (ha : a ≠ 0) (hU : U ∈ 𝓝 0)
    (hχ : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ z))
    (h : ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u → γ u = χ (u * a)) :
    ∃ γ' : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ' ∧ (∀ u, 0 ≤ u → γ' u = γ u) ∧
      (∀ u ≤ 0, γ' u ∈ χ '' U ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' u (1 : ℝ) ≠ 0) ∧
      ∀ᶠ u : ℝ in 𝓝 0, γ' u = χ (u * a) := by
  have h1 : ∀ᶠ u : ℝ in 𝓝 0, (u : ℂ) * a ∈ U :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually hU
  obtain ⟨c, hc, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and h)
  let φ : ℝ → ℝ := fun u => -SmoothReparam.shrink c (-u)
  have hφ : ContDiff ℝ ∞ φ := ((SmoothReparam.contDiff_shrink c).comp contDiff_neg).neg
  have hφ1 : ∀ u, -(c / 4) ≤ u → φ u = u := fun u hu => by
    simp only [φ, SmoothReparam.shrink_of_le hc (show -u ≤ c / 4 by linarith), neg_neg]
  have hφU : ∀ u < c, (φ u : ℂ) * a ∈ U := fun u hu => (h2 (by
    rw [Real.dist_eq, sub_zero, abs_lt]
    refine ⟨neg_lt_neg (SmoothReparam.shrink_lt hc _), ?_⟩
    rcases le_total 0 u with h3 | h3
    · rwa [hφ1 u (by linarith)]
    · linarith [SmoothReparam.shrink_nonneg hc (neg_nonneg.2 h3)])).1
  let γ' : ℝ → M := fun u => if 0 ≤ u then γ u else χ (φ u * a)
  have h3 : ∀ u < c, γ' u = χ (φ u * a) := fun u hu => by
    by_cases h4 : 0 ≤ u
    · simp only [γ', if_pos h4]
      rw [hφ1 u (by linarith)]
      exact (h2 (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg h4])).2 h4
    · simp only [γ', if_neg h4]
  have h4 : ∀ u, HasFDerivAt (fun u => (φ u : ℂ) * a)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (deriv φ u • a))) u := fun u => by
    have h5 := (((hφ.differentiable (by simp) u).hasDerivAt).ofReal_comp.mul_const a).hasFDerivAt
    refine h5.congr_fderiv ?_
    ext
    simp
  have h5 : ∀ u < c, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ' u
      ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ (φ u * a)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv φ u • a))) :=
    fun u hu => (HasMFDerivAt.comp u ((hχ _ (hφU u hu)).1.mdifferentiableAt
      (by simp)).hasMFDerivAt (h4 u).hasMFDerivAt).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hu) h3)
  refine ⟨γ', fun u => ?_, fun u hu => if_pos hu, fun u hu => ⟨?_, ?_⟩, ?_⟩
  · rcases lt_or_ge u c with hu | hu
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem (Iio_mem_nhds hu) h3)
      exact (hχ _ (hφU u hu)).1.comp u ((Complex.ofRealCLM.contDiff.comp hφ).mul
        contDiff_const).contDiffAt.contMDiffAt
    · exact (hγ u).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds (hc.trans_le hu))
        fun v hv => if_pos (le_of_lt hv))
  · exact ⟨_, hφU u (by linarith), (h3 u (by linarith)).symm⟩
  · rw [(h5 u (by linarith)).mfderiv]
    intro h6
    have h7 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ (φ u * a) (deriv φ u • a) = 0 :=
      (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ (φ u * a)) (one_smul ℝ (deriv φ u • a)).symm).trans h6
    have h8 : deriv φ u • a = 0 :=
      (injective_iff_map_eq_zero _).1 (hχ _ (hφU u (by linarith))).2 _ h7
    have h9 : deriv φ u = deriv (SmoothReparam.shrink c) (-u) := by
      have h10 := (((SmoothReparam.contDiff_shrink c).differentiable (by simp)
        (-u)).hasDerivAt.comp u (hasDerivAt_neg u)).neg
      exact h10.deriv.trans (by ring)
    rcases smul_eq_zero.1 h8 with h10 | h10
    · exact (SmoothReparam.deriv_shrink_pos hc (-u)).ne' (h9.symm.trans h10)
    · exact ha h10
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 (show 0 < c / 4 by positivity)) hc] with u hu
    rw [h3 u hu.2, hφ1 u hu.1.le]

/-- **Curves that continue along rays.**  A curve that starts and ends along rays of a disc is
changed outside the unit interval so that it stays in the disc there. -/
theorem exists_ray_extension (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hγ' : ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hU : U ∈ 𝓝 0)
    (hχ : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ χ z ∧ Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) χ z))
    (h0 : ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u → γ u = χ (u * a))
    (h1 : ∀ᶠ u : ℝ in 𝓝 0, 0 ≤ u → γ (1 - u) = χ (u * b)) :
    ∃ γ' : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ' ∧
      (∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ' u (1 : ℝ) ≠ 0) ∧ (∀ u ∈ Icc (0 : ℝ) 1, γ' u = γ u) ∧
      (∀ u ∉ Icc (0 : ℝ) 1, γ' u ∈ χ '' U) ∧
      ∀ᶠ u : ℝ in 𝓝 0, γ' u = χ (u * a) ∧ γ' (1 - u) = χ (u * b) := by
  obtain ⟨γ₁, hγ₁, h2, h3, h4⟩ := exists_ray_before hγ ha hU hχ h0
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun u : ℝ => 1 - u :=
    (contDiff_const.sub contDiff_id).contMDiff
  obtain ⟨γ₂, hγ₂, h5, h6, h7⟩ := exists_ray_before (γ := fun u => γ₁ (1 - u)) (hγ₁.comp hs) hb hU
    hχ (by
      filter_upwards [h1, Iio_mem_nhds one_pos] with u hu hu1 hu0
      rw [h2 _ (sub_nonneg.2 (le_of_lt hu1)), hu hu0])
  have h8 : ∀ u ≤ 1, γ₂ (1 - u) = γ₁ u := fun u hu => by
    rw [h5 _ (sub_nonneg.2 hu), sub_sub_cancel]
  refine ⟨fun u => γ₂ (1 - u), hγ₂.comp hs, fun u => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · rcases lt_or_ge u 1 with hu1 | hu1
    · have h9 : (fun u => γ₂ (1 - u)) =ᶠ[𝓝 u] γ₁ :=
        eventually_of_mem (Iio_mem_nhds hu1) fun v hv => h8 v (le_of_lt hv)
      rw [h9.mfderiv_eq]
      rcases le_or_gt u 0 with hu0 | hu0
      · exact (h3 u hu0).2
      · have h10 : γ₁ =ᶠ[𝓝 u] γ :=
          eventually_of_mem (Ioi_mem_nhds hu0) fun v hv => h2 v (le_of_lt hv)
        rw [h10.mfderiv_eq]
        exact hγ' u ⟨hu0.le, hu1.le⟩
    · have h9 := mfderiv_comp_apply u (hγ₂.mdifferentiableAt (x := 1 - u) (by simp))
        (hs.mdifferentiableAt (x := u) (by simp)) (1 : ℝ)
      have h10 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => 1 - u) u (1 : ℝ) = (-1 : ℝ) :=
        congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) ((hasFDerivAt_id u).const_sub 1).hasMFDerivAt.mfderiv
      rw [h10] at h9
      intro h11
      refine (h6 _ (sub_nonpos.2 hu1)).2 (neg_eq_zero.1 ?_)
      exact ((map_neg _ (1 : ℝ)).symm.trans h9.symm).trans h11
  · exact (h8 u hu.2).trans (h2 u hu.1)
  · rcases le_total u 1 with hu1 | hu1
    · beta_reduce
      rw [h8 u hu1]
      exact (h3 u (not_lt.1 fun h => hu ⟨h.le, hu1⟩)).1
    · exact (h6 _ (sub_nonpos.2 hu1)).1
  · filter_upwards [h4, h7, Iio_mem_nhds one_pos] with u hu hu' hu1
    exact ⟨(h8 u (le_of_lt hu1)).trans hu, by rw [sub_sub_cancel, hu']⟩

end FurtherProofs.ContactClass
