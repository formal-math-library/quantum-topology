/-
Coordinates of a band in which two crossing graphs are lines.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coordinates in which two crossing graphs are lines

In a band with the coordinates `(s, z)` the graphs `s = f z` and `s = f z + κ * (z - c)` cross at
the height `c`.  There are coordinates near this point in which the second is a line `p.2 = 0`, the
first the line `p.2 = 2 * p.1 - 1` and the circle of the height `c` the line `p.1 = 1 / 2`.

## Main definitions and results

* `FurtherProofs.ContactClass.graphStrip`: the change of coordinates.
* `FurtherProofs.ContactClass.isLocalDiffeomorphAt_graphStrip`: it is one.
* `FurtherProofs.ContactClass.signedArea_comp_graphStrip`: its orientation.
* `FurtherProofs.ContactClass.exists_doubledGraph`: a graph that crosses a given one.
* `FurtherProofs.ContactClass.exists_axesChart_of_strip`: two crossing lines are axes of a chart.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The change of coordinates for the graph of `f` at the height `c`, for a sign `κ`. -/
def graphStrip (f : ℝ → ℝ) (κ c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f (c - 2 * κ * (p.1 - 1 / 2)) - 2 * (p.1 - 1 / 2) + p.2, c - 2 * κ * (p.1 - 1 / 2))

variable {f : ℝ → ℝ} {κ c : ℝ}

/-- The middle of the strip. -/
theorem graphStrip_middle (u : ℝ) : graphStrip f κ c (1 / 2, u) = (f c + u, c) := by
  simp [graphStrip]

/-- The derivative in the middle. -/
theorem hasFDerivAt_graphStrip (hf : DifferentiableAt ℝ f c) :
    HasFDerivAt (graphStrip f κ c) ((((-2 * κ * deriv f c - 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ContinuousLinearMap.snd ℝ ℝ ℝ)).prod ((-2 * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      (1 / 2, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => c - 2 * κ * (p.1 - 1 / 2))
      ((-2 * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1 / 2, 0) :=
    (((hasFDerivAt_fst.sub_const (1 / 2)).const_mul (2 * κ)).const_sub c).congr_fderiv (by
      ext <;> simp)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => f (c - 2 * κ * (p.1 - 1 / 2)))
      (deriv f c • (-2 * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1 / 2, 0) := by
    refine HasDerivAt.comp_hasFDerivAt (h₂ := f) _ ?_ h1
    simpa using hf.hasDerivAt
  refine (((h2.sub ((hasFDerivAt_fst.sub_const (1 / 2)).const_mul 2)).add
    hasFDerivAt_snd).prodMk h1).congr_fderiv ?_
  ext <;> simp
  ring

/-- **The change of coordinates** is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_graphStrip (hf : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ f z) (hκ : κ ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (graphStrip f κ c) (1 / 2, 0) := by
  have hd := hasFDerivAt_graphStrip (κ := κ) (hf.self_of_nhds.differentiableAt (by simp))
  have hbij : ∀ m : ℝ, Bijective ((m • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-2 * κ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) := fun m => by
    refine ⟨fun v w h => ?_, fun w => ⟨(w.2 / (-2 * κ), w.1 - m * (w.2 / (-2 * κ))), ?_⟩⟩
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp [hκ] at h1 h2
      refine Prod.ext h2 ?_
      simpa [h2] using h1
    · refine Prod.ext ?_ ?_
      · simp
      · simp
        field_simp
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · have h1 : ContinuousAt (fun p : ℝ × ℝ => c - 2 * κ * (p.1 - 1 / 2)) (1 / 2, 0) := by fun_prop
    filter_upwards [h1.eventually (by simpa using hf)] with p hp
    refine ContDiffAt.contMDiffAt ?_
    unfold graphStrip
    exact (((hp.comp p (f := fun p : ℝ × ℝ => c - 2 * κ * (p.1 - 1 / 2)) (by fun_prop)).sub
      (by fun_prop)).add (by fun_prop)).prodMk (by fun_prop)
  · rw [mfderiv_eq_fderiv, hd.fderiv]
    exact hbij _

/-- The orientation of the new coordinates. -/
theorem signedArea_comp_graphStrip {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {N : ℝ × ℝ → S} (hf : DifferentiableAt ℝ f c)
    (hN : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) N (f c, c)) :
    signedArea (bandDeriv (N ∘ graphStrip f κ c) (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (N ∘ graphStrip f κ c) (1 / 2, 0) ((0 : ℝ), (1 : ℝ))) =
      2 * κ * signedArea (bandDeriv N (f c, c) ((1 : ℝ), (0 : ℝ)))
        (bandDeriv N (f c, c) ((0 : ℝ), (1 : ℝ))) := by
  obtain ⟨L, hd, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (graphStrip f κ c) L (1 / 2, 0) ∧
      (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 = 2 * κ :=
    ⟨_, hasFDerivAt_graphStrip hf, by simp⟩
  have e : graphStrip f κ c (1 / 2, 0) = (f c, c) := by rw [graphStrip_middle, add_zero]
  have h1 : bandDeriv (N ∘ graphStrip f κ c) (1 / 2, 0) = (bandDeriv N (f c, c)).comp L := by
    rw [← e]
    exact (HasMFDerivAt.comp _ (e ▸ hN).hasMFDerivAt hd.hasMFDerivAt).mfderiv
  rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Isotopy.signedArea_map,
    hL]

/-- **A graph over a tunnel**: near the middle it crosses the graph of `f` at the height `r / 4`, at
the ends it is zero. -/
theorem exists_doubledGraph {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hf : ContinuousOn f (Metric.ball 0 r)) (hf2 : ∀ z ∈ Metric.ball (0 : ℝ) r, |f z| < 1 / 2)
    (hκ : |κ| = 1) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, |t| = 1 → g t = 0) ∧ (∀ t, |t| ≤ 1 → |g t| < π / 2) ∧
      ∀ z, |z| ≤ r / 2 → g (z / 2) = f z + κ * (z - r / 4) := by
  obtain ⟨k, hk, hkr, hk0⟩ : ∃ k : ℝ → ℝ, Continuous k ∧ (∀ y, |k y| ≤ r / 2) ∧
      ∀ y, |y| ≤ r / 2 → k y = y := by
    refine ⟨fun y => max (-(r / 2)) (min (r / 2) y), by fun_prop, fun y => abs_le.2
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, fun y hy => ?_⟩
    simp only
    rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  have hkb : ∀ y, k y ∈ Metric.ball (0 : ℝ) r := fun y => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    linarith [hkr y]
  refine ⟨fun t => min 1 (2 * (1 - |t|)) * (f (k (2 * t)) + κ * (k (2 * t) - r / 4)), ?_,
    fun t ht => by simp [ht], fun t ht => ?_, fun z hz => ?_⟩
  · have h1 : Continuous fun t : ℝ => k (2 * t) := by fun_prop
    exact (by fun_prop : Continuous fun t : ℝ => min 1 (2 * (1 - |t|))).mul
      ((hf.comp_continuous h1 fun t => hkb _).add
        (continuous_const.mul (h1.sub continuous_const)))
  · have h1 : |min 1 (2 * (1 - |t|))| ≤ 1 := by
      rw [abs_of_nonneg (le_min zero_le_one (by linarith))]
      exact min_le_left _ _
    have h2 := hf2 _ (hkb (2 * t))
    have h3 : |κ * (k (2 * t) - r / 4)| ≤ r / 2 + r / 4 := by
      rw [abs_mul, hκ, one_mul]
      refine (abs_sub _ _).trans (add_le_add (hkr _) ?_)
      rw [abs_of_pos (by linarith)]
    have h4 := abs_add_le (f (k (2 * t))) (κ * (k (2 * t) - r / 4))
    simp only [abs_mul (min 1 (2 * (1 - |t|)))]
    refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt ?_
    linarith [Real.pi_gt_three]
  · have h1 : |z / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_two]
      linarith
    simp only
    rw [mul_div_cancel₀ _ two_ne_zero, hk0 z hz, min_eq_left (by linarith), one_mul]

/-- The plane with two crossing lines as axes. -/
def crossingAxes : ℂ ≃L[ℝ] ℝ × ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (((1 / 2 : ℝ) • (Complex.imCLM - Complex.reCLM)).prod Complex.imCLM)
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ - (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)))
    (fun w => by
      refine Complex.ext ?_ ?_ <;> simp)
    fun p => by
      refine Prod.ext ?_ ?_ <;> simp

/-- The two lines in coordinates. -/
theorem crossingAxes_apply (w : ℂ) : crossingAxes w = ((w.im - w.re) / 2, w.im) :=
  Prod.ext (by simp [crossingAxes, div_eq_inv_mul]) rfl

/-- **Two crossing lines of a strip are the axes of a chart.** -/
theorem exists_axesChart_of_strip {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {T : ℝ × ℝ → S} (hT : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ T (1 / 2, 0)) {V L : Set S}
    (hV : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T p ∈ V ↔ p.2 = 0)
    (hL : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), T p ∈ L ↔ p.2 = 2 * p.1 - 1) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S ℂ ∞, T (1 / 2, 0) ∈ φ.source ∧
      φ (T (1 / 2, 0)) = 0 ∧ (∀ᶠ y in 𝓝 (T (1 / 2, 0)), y ∈ V ↔ (φ y).im = 0) ∧
        ∀ᶠ y in 𝓝 (T (1 / 2, 0)), y ∈ L ↔ (φ y).re = 0 := by
  have hA : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun w => crossingAxes w + (1 / 2, 0)) 0 := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun w =>
        (crossingAxes.contDiff.add contDiff_const).contDiffAt.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, fderiv_add_const, ContinuousLinearEquiv.fderiv]
    exact crossingAxes.bijective
  have h0 : crossingAxes 0 + ((1 / 2 : ℝ), (0 : ℝ)) = (1 / 2, 0) := by simp
  obtain ⟨Φ, hΦ, he⟩ := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S hA (g := T) (by
    rw [h0]
    exact hT)
  have hx : Φ 0 = T (1 / 2, 0) := by rw [← he hΦ, comp_apply, h0]
  have ht : T (1 / 2, 0) ∈ Φ.target := hx ▸ Φ.map_source hΦ
  have hs : Φ.symm (T (1 / 2, 0)) = 0 := by
    rw [← hx]
    exact Φ.left_inv hΦ
  -- the coordinates of a point near the middle
  have hc : Tendsto (fun y => crossingAxes (Φ.symm y) + ((1 / 2 : ℝ), (0 : ℝ)))
      (𝓝 (T (1 / 2, 0))) (𝓝 (1 / 2, 0)) := by
    have h1 : ContinuousAt Φ.symm (T (1 / 2, 0)) :=
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ht)).continuousAt
    have h2 : Continuous fun w : ℂ => crossingAxes w + ((1 / 2 : ℝ), (0 : ℝ)) :=
      crossingAxes.continuous.add continuous_const
    have h3 := (h2.tendsto 0).comp (h1.tendsto.trans_eq (congrArg 𝓝 hs))
    rwa [h0] at h3
  have hT' : ∀ᶠ y in 𝓝 (T (1 / 2, 0)), T (crossingAxes (Φ.symm y) + (1 / 2, 0)) = y := by
    filter_upwards [Φ.open_target.mem_nhds ht] with y hy
    exact (he (Φ.map_target hy)).trans (Φ.right_inv hy)
  refine ⟨Φ.symm, ht, hs, ?_, ?_⟩
  · filter_upwards [hc.eventually hV, hT'] with y hy hy'
    rw [hy'] at hy
    rw [hy, crossingAxes_apply, Prod.snd_add, add_zero]
  · filter_upwards [hc.eventually hL, hT'] with y hy hy'
    rw [hy'] at hy
    rw [hy, crossingAxes_apply]
    simp only [Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> linarith

end FurtherProofs.ContactClass

end
