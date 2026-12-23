/-
Shells round the ball of the Hopf link.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.HopfCover
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions

/-!
# Shells round the ball of the Hopf link

The ball of a Hopf link off a web lies in a larger ball off the web.  The points between the two
form a simply connected set, which separates the Hopf link from the web.

## Main result

* `FurtherProofs.WebHomology.IsHopfBall.exists_shell`
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace FurtherProofs.WebHomology

open TightWeb
open InstantonWeb (hopfLink)

/-- A smooth function of the distance from the centre, which is constant on a ball and off a larger
one. -/
private theorem exists_step {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ t : Space → ℝ,
    ContDiff ℝ ∞ t ∧ (∀ y, ‖y‖ ≤ a ↔ t y = 0) ∧ (∀ y, b ≤ ‖y‖ ↔ t y = 1) ∧ ∀ y, t y ∈ Icc 0 1 := by
  have h0 : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine ⟨fun y => Real.smoothTransition ((‖y‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)),
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _),
    fun y => ?_, fun y => ?_,
    fun y => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · rw [Real.smoothTransition.zero_iff_nonpos, div_le_iff₀ h0, zero_mul, sub_nonpos,
      sq_le_sq₀ (norm_nonneg y) ha.le]
  · rw [Real.smoothTransition.eq_one_iff_one_le, one_le_div h0, sub_le_sub_iff_right,
      sq_le_sq₀ (ha.trans hab).le (norm_nonneg y)]

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {K : Set N}
  {φ : OpenPartialHomeomorph N Space}

/-- **A shell** round the ball of a Hopf link: the points where the function `χ` is neither zero, as
near the ball, nor one, as near the web. -/
theorem IsHopfBall.exists_shell (h : IsHopfBall o K φ) (hK : IsClosed K) :
    ∃ χ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ x ∈ φ.symm '' closedBall 0 1, ∀ᶠ y in 𝓝 x, χ y = 0) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) ∧ SimplyConnectedSpace {x | 0 < χ x ∧ χ x < 1} ∧
        Disjoint {x | 0 < χ x ∧ χ x < 1} (K ∪ φ.symm '' hopfLink 1) := by
  classical
  -- a larger ball
  obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall (0 : Space) 1).exists_cthickening_subset_open
    (φ.isOpen_inter_preimage_symm hK.isOpen_compl) fun x hx =>
      ⟨h.closedBall_subset hx, disjoint_left.1 h.disjoint (mem_image_of_mem _ hx)⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at h1
  obtain ⟨t, ht, ht0, ht1, htI⟩ :=
    exists_step (a := 1 + δ / 2) (b := δ + 1) (by positivity) (by linarith)
  let χ (x : N) : ℝ := if x ∈ φ.source then t (φ x) else 1
  have hχ {x : N} (hx : x ∈ φ.source) : χ x = t (φ x) := if_pos hx
  have h2 : IsOpen (φ.symm '' closedBall 0 (δ + 1))ᶜ :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono fun x hx => (h1 hx).1)).isClosed.isOpen_compl
  have h3 {x : N} (hx : x ∈ (φ.symm '' closedBall 0 (δ + 1))ᶜ) : χ x = 1 := by
    by_cases hx' : x ∈ φ.source
    · rw [hχ hx', ← ht1]
      by_contra! h3
      exact hx ⟨φ x, mem_closedBall_zero_iff.2 h3.le, φ.left_inv hx'⟩
    · exact if_neg hx'
  have hB (x) (hx : x ∈ φ.symm '' closedBall 0 1) : ∀ᶠ y in 𝓝 x, χ y = 0 := by
    obtain ⟨x, hx, rfl⟩ := hx
    have h4 := φ.map_target (h.closedBall_subset hx)
    filter_upwards [φ.open_source.mem_nhds h4, (φ.continuousAt h4).norm.eventually_lt
      (continuousAt_const (y := 1 + δ / 2)) (by
        rw [φ.right_inv (h.closedBall_subset hx)]
        linarith [mem_closedBall_zero_iff.1 hx])] with y hy hy'
    rw [hχ hy, ← ht0]
    exact hy'.le
  have hK' (x) (hx : x ∈ K) : ∀ᶠ y in 𝓝 x, χ y = 1 := by
    filter_upwards [h2.mem_nhds fun ⟨y, hy, hyx⟩ => (h1 hy).2 (hyx ▸ hx)] with y hy using h3 hy
  refine ⟨χ, fun x => ?_, hB, hK', ?_, disjoint_left.2 fun x hx h4 => ?_⟩
  · by_cases hx : x ∈ φ.source
    · refine (ht.contMDiff.contMDiffAt.comp x
        (h.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [φ.open_source.mem_nhds hx] with y hy using hχ hy
    · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h2.mem_nhds fun ⟨y, hy, hyx⟩ => hx (hyx ▸ φ.map_target (h1 hy).1)] with y hy
        using h3 hy
  · have h4 : SimplyConnectedSpace (sphere (0 : Space) 1) :=
      EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have h5 : SimplyConnectedSpace (ball 0 (δ + 1) \ closedBall 0 (1 + δ / 2) : Set Space) :=
      simplyConnectedSpace_ball_diff (R := 1 + 3 * δ / 4)
        (mem_closedBall_self (by positivity))
        ((convex_closedBall _ _).starConvex (mem_closedBall_self (by positivity)))
        (closedBall_subset_ball (by linarith)) (by linarith)
    have h6 (y : Space) : y ∈ ball 0 (δ + 1) \ closedBall 0 (1 + δ / 2) ↔ 0 < t y ∧ t y < 1 := by
      rw [(htI y).1.lt_iff_ne', (htI y).2.lt_iff_ne, Ne, Ne, ← ht0, ← ht1, and_comm, mem_sdiff,
        mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, not_le]
    refine (φ.symm.homeomorphOfImageSubsetSource
      (s := ball 0 (δ + 1) \ closedBall 0 (1 + δ / 2))
      (fun y hy => (h1 (ball_subset_closedBall hy.1)).1)
      (Subset.antisymm ?_ fun x hx => ?_)).symm.toHomotopyEquiv.simplyConnectedSpace
    · rintro _ ⟨y, hy, rfl⟩
      have h7 := (h1 (ball_subset_closedBall hy.1)).1
      rw [mem_ofPred_eq, hχ (φ.map_target h7), φ.right_inv h7]
      exact (h6 y).1 hy
    · have h7 : x ∈ φ.source := by_contra fun h7 => hx.2.ne (if_neg h7)
      rw [mem_ofPred_eq, hχ h7] at hx
      exact ⟨φ x, (h6 _).2 hx, φ.left_inv h7⟩
  · obtain h4 | ⟨y, hy, rfl⟩ := h4
    · exact hx.2.ne (hK' x h4).self_of_nhds
    · exact hx.1.ne' (hB _ ⟨y, mem_closedBall_zero_iff.2
        ((norm_lt_of_mem_hopfLink hy).le.trans (by norm_num)), rfl⟩).self_of_nhds

end FurtherProofs.WebHomology
