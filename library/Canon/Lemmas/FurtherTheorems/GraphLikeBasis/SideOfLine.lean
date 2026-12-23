/-
The side of a line on which a function of the plane is positive.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The side of a line on which a function is positive

A function of the plane which vanishes on the imaginary axis, with a differential that does not, and
which is positive on the left is negative on the right, near the origin.

## Main results

* `FurtherTheorems.GraphLikeBasis.eventually_pos_iff_re_neg`
* `FurtherTheorems.GraphLikeBasis.eventually_pos_symm_iff`: the same in coordinates of a surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **The side on which a function is positive.** -/
theorem eventually_pos_iff_re_neg {f : ℂ → ℝ} (hf : ContDiffAt ℝ 1 f 0) (hd : fderiv ℝ f 0 ≠ 0)
    (h0 : ∀ᶠ z : ℂ in 𝓝 0, z.re = 0 → f z = 0) (h1 : ∀ᶠ z : ℂ in 𝓝 0, z.re < 0 → 0 < f z) :
    ∀ᶠ z : ℂ in 𝓝 0, 0 < f z ↔ z.re < 0 := by
  have hs := hf.hasStrictFDerivAt (by simp)
  set L := fderiv ℝ f 0
  have hbound : ∀ c > 0, ∀ᶠ z : ℂ in 𝓝 0, |f z - L 1 * z.re| ≤ c * |z.re| := fun c hc => by
    have h2 := (hs.isLittleO.def hc)
    have h3 : Tendsto (fun z : ℂ => (z, (z.im : ℂ) * Complex.I)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : ℂ))) := by
      refine Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have h4 : Tendsto (fun z : ℂ => (z.im : ℂ) * Complex.I) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h3.eventually h2, h4.eventually h0] with z hz hz0
    have e1 : z - (z.im : ℂ) * Complex.I = (z.re : ℂ) := by
      conv_lhs => enter [1]; rw [← Complex.re_add_im z]
      ring
    have e2 : L (z.re : ℂ) = L 1 * z.re := by
      rw [show (z.re : ℂ) = z.re • (1 : ℂ) by simp, map_smul, smul_eq_mul, mul_comm]
    simpa [e1, e2, hz0 (by simp)] using hz
  have hI : L Complex.I = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => f (t • Complex.I)) (L Complex.I) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Complex.I
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hs.hasFDerivAt) h3
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h4 : Tendsto (fun t : ℝ => t • Complex.I) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h4.eventually h0] with t ht using ht (by simp)
  have h10 : L 1 ≠ 0 := fun h => hd (ContinuousLinearMap.ext fun z => by
    have e : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      simp [Complex.re_add_im]
    rw [e, map_add, map_smul, map_smul, h, hI]
    simp)
  have hneg : L 1 < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) h10
    have h2 : Tendsto (fun t : ℝ => (-t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ := ((h2.eventually ((hbound _ (half_pos h)).and h1)).and
      self_mem_nhdsWithin).exists
    have ht' : 0 < t := ht
    have h3 := ht2 (by simpa using ht')
    have h4 := (abs_le.1 ht1).2
    simp [abs_of_pos ht'] at h4
    nlinarith [mul_pos h ht']
  filter_upwards [hbound _ (half_pos (neg_pos.2 hneg)), h1] with z hz hz1
  refine ⟨fun h => ?_, hz1⟩
  by_contra hre
  have h2 := (abs_le.1 hz).2
  rw [abs_of_nonneg (not_lt.1 hre)] at h2
  nlinarith [mul_nonneg (neg_pos.2 hneg).le (not_lt.1 hre)]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A function on a surface without critical zeros is positive inside the set where it is not
negative. -/
theorem mem_interior_iff_pos {ρ : F → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hd : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {x : F} :
    x ∈ interior {x | 0 ≤ ρ x} ↔ 0 < ρ x := by
  refine ⟨fun hx => lt_of_le_of_ne (show x ∈ {x | 0 ≤ ρ x} from interior_subset hx) fun h0 =>
    hd x h0.symm ?_, fun hx =>
    interior_maximal (fun y hy => le_of_lt hy) (isOpen_lt continuous_const hρ.continuous) hx⟩
  have hm : IsLocalMin ρ x := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
    rw [← h0]
    exact hy
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x = fderivWithin ℝ (ρ ∘ (extChartAt (𝓡 2) x).symm)
      (range (𝓡 2)) (extChartAt (𝓡 2) x x) := (hρ.mdifferentiableAt (by simp)).mfderiv
  rw [h1, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  exact IsLocalExtr.fderiv_eq_zero (IsLocalExtr.comp_continuous
    (by rw [extChartAt_to_inv]; exact Or.inl hm) (continuousAt_extChartAt_symm x))

/-- **The side on which a function is positive**, in coordinates of a surface. -/
theorem eventually_pos_symm_iff {ρ : F → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    {E : OpenPartialHomeomorph F ℂ} (hE : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source)
    (hE' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target) (h0 : (0 : ℂ) ∈ E.target)
    (hd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ (E.symm 0) ≠ 0)
    (hz : ∀ z ∈ E.target, z.re = 0 → ρ (E.symm z) = 0)
    (hn : ∀ z ∈ E.target, z.re < 0 → 0 < ρ (E.symm z)) :
    ∀ᶠ z : ℂ in 𝓝 0, 0 < ρ (E.symm z) ↔ z.re < 0 := by
  have ht : ∀ᶠ z : ℂ in 𝓝 0, z ∈ E.target := E.open_target.mem_nhds h0
  have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ ∘ E.symm) 0 :=
    (hρ _).comp _ (hE'.contMDiffAt ht)
  refine eventually_pos_iff_re_neg (f := ρ ∘ E.symm)
    ((contMDiffAt_iff_contDiffAt.1 hs).of_le (by simp)) (fun h => hd ?_)
    (ht.mono fun z hzt => hz z hzt) (ht.mono fun z hzt => hn z hzt)
  have h1 : ρ =ᶠ[𝓝 (E.symm 0)] (ρ ∘ E.symm) ∘ E := by
    filter_upwards [E.open_source.mem_nhds (E.map_target h0)] with x hx
    simp [E.left_inv hx]
  have h2 : E (E.symm 0) = 0 := E.right_inv h0
  rw [h1.mfderiv_eq, mfderiv_comp _ (by rw [h2]; exact hs.mdifferentiableAt (by simp))
    ((hE.contMDiffAt (E.open_source.mem_nhds (E.map_target h0))).mdifferentiableAt (by simp)), h2,
    mfderiv_eq_fderiv]
  exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L ∘L _) h).trans (ContinuousLinearMap.zero_comp _)

end FurtherTheorems.GraphLikeBasis
