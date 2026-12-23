/-
Heights above the lower circles orient the ends of a cell code.
-/
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Local signs from heights above the lower circles

Let a height function be given near each lower circle of a cell code, zero exactly on the circle
and with both signs near each of its points.  An end on a lower circle gets the sign of the
height in the corner to its left, an end on an upper circle the sign `+1` if the parameter
increases along it.  The strip of an arc shows that these signs orient the ends of the code, and
the sign of a crossing is the sign with which the height increases along the upper circle.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Corollary 1.2, where intersection numbers of circles are sums of local signs.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped unitInterval Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BDC

variable {X : Type*} [TopologicalSpace X]

/-- A continuous function without zeros on a preconnected set keeps its sign. -/
theorem mul_pos_of_isPreconnected {T : Set X} (hT : IsPreconnected T) {f : X → ℝ}
    (hf : ContinuousOn f T) (h0 : ∀ x ∈ T, f x ≠ 0) {e : ℝ} {x y : X} (hx : x ∈ T) (hy : y ∈ T)
    (h : 0 < e * f x) : 0 < e * f y := by
  by_contra hy'
  push Not at hy'
  obtain ⟨z, hz, hz'⟩ := hT.intermediate_value hy hx (continuousOn_const.mul hf) ⟨hy', h.le⟩
  exact h0 z hz ((mul_eq_zero.1 hz').resolve_left (left_ne_zero_of_mul h.ne'))

/-- A function that changes sign at a point of the real axis of a chart, and vanishes near it
only on that axis, has opposite signs on the two half discs. -/
theorem exists_halfDisc_sign (c : OpenPartialHomeomorph X ℂ) (htar : c.target = ball 0 1)
    {W : Set X} (hW : IsOpen W) (hq : c.symm 0 ∈ W) {f : X → ℝ} (hf : ContinuousOn f W)
    (hzero : ∀ᶠ z in 𝓝 (0 : ℂ), (f (c.symm z) = 0 ↔ z.im = 0))
    (hsign : ∀ N ∈ 𝓝 (c.symm 0), (∃ x ∈ N, 0 < f x) ∧ ∃ x ∈ N, f x < 0) :
    ∃ κ : ℤˣ, ∀ᶠ z in 𝓝 (0 : ℂ), c.symm z ∈ W ∧
      (z.im ≠ 0 → 0 < ((κ : ℤ) : ℝ) * z.im * f (c.symm z)) := by
  have h0 : (0 : ℂ) ∈ c.target := htar ▸ mem_ball_self one_pos
  have hmem : ∀ᶠ z in 𝓝 (0 : ℂ), c.symm z ∈ W ∧ z ∈ c.target :=
    ((c.continuousAt_symm h0).eventually_mem (hW.mem_nhds hq)).and (c.open_target.eventually_mem h0)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hmem.and hzero)
  set F : ℂ → ℝ := fun z => f (c.symm z)
  have hcF : ContinuousOn F (ball 0 r) := hf.comp
    (c.continuousOn_symm.mono fun z hz => (hball z hz).1.2) fun z hz => (hball z hz).1.1
  let T : ℝ → Set ℂ := fun e => ball 0 r ∩ {z | 0 < e * z.im}
  have hT : ∀ e : ℝ, IsPreconnected (T e) := fun e =>
    ((convex_ball 0 r).inter (convex_halfSpace_gt
      (IsLinearMap.mk (fun x y => by simp [mul_add]) fun t x => by simp [mul_left_comm]) 0)
      ).isPreconnected
  have hkeep : ∀ {e s : ℝ} {z z' : ℂ}, z ∈ T e → z' ∈ T e → 0 < s * F z → 0 < s * F z' :=
    fun {e s z z'} hz hz' h => mul_pos_of_isPreconnected (hT e)
      (hcF.mono inter_subset_left) (fun w hw h0 => by
        have h1 : 0 < e * w.im := hw.2
        rw [(hball w hw.1).2.1 h0, mul_zero] at h1
        exact lt_irrefl _ h1) hz hz' h
  -- a point at which the function has either sign
  have hnb : c.symm '' ball 0 r ∈ 𝓝 (c.symm 0) :=
    (c.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hball z hz).1.2).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hr))
  obtain ⟨⟨_, ⟨zp, hzp, rfl⟩, hp⟩, _, ⟨zn, hzn, rfl⟩, hn⟩ := hsign _ hnb
  have hne : ∀ {z}, z ∈ ball (0 : ℂ) r → F z ≠ 0 → z.im ≠ 0 := fun {z} hz h h0 =>
    h ((hball z hz).2.2 h0)
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤˣ, 0 < ((κ : ℤ) : ℝ) * zp.im := by
    rcases lt_or_gt_of_ne (hne hzp hp.ne') with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  refine ⟨κ, Metric.eventually_nhds_iff_ball.2
    ⟨r, hr, fun z hz => ⟨(hball z hz).1.1, fun hz0 => ?_⟩⟩⟩
  have hzn' : zn.im ≠ 0 := hne hzn hn.ne
  have hop : ((κ : ℤ) : ℝ) * zn.im < 0 := by
    by_contra hc
    push Not at hc
    have h1 : zn ∈ T κ := ⟨hzn, lt_of_le_of_ne hc (Ne.symm (mul_ne_zero (by simp) hzn'))⟩
    have h2 := hkeep (s := 1) (show zp ∈ T κ from ⟨hzp, hκ⟩) h1 (by linarith [hp])
    linarith [hn]
  rcases lt_or_gt_of_ne (mul_ne_zero (by simp : ((κ : ℤ) : ℝ) ≠ 0) hz0) with h | h
  · have h2 := hkeep (e := -(κ : ℤ)) (s := -1) (z := zn) (z' := z)
      ⟨hzn, show 0 < -((κ : ℤ) : ℝ) * zn.im by linarith⟩
      ⟨hz, show 0 < -((κ : ℤ) : ℝ) * z.im by linarith⟩ (by linarith [hn])
    exact mul_pos_of_neg_of_neg h (by linarith)
  · have h2 := hkeep (s := 1) (show zp ∈ T κ from ⟨hzp, hκ⟩) (show z ∈ T κ from ⟨hz, h⟩)
      (by linarith [hp])
    exact mul_pos h (by linarith)

end FurtherProofs.RationalSurgery.FloerAnalysis.BDC
