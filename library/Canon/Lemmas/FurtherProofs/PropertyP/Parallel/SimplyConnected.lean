/-
Parallel frames over simply connected sets.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Mathlib.Algebra.Star.Unitary

/-!
# Parallel frames over simply connected sets

A flat connection in coordinates has a parallel frame over every ball.  Two of them differ by a
constant, so over a simply connected open set they are parts of one frame.

## Main result

* `FurtherProofs.PropertyP.exists_isFrameAlong_of_isSimplyConnected`
-/

open scoped ContDiff Quaternion Topology
open Set Metric FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {W : Set F}

private theorem op_mem_unitary_iff {q : ℍ[ℝ]} : .op q ∈ unitary ℍ[ℝ]ᵐᵒᵖ ↔ ‖q‖ = 1 := by
  rw [Unitary.mem_iff, ← MulOpposite.op_star, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    MulOpposite.op_eq_one_iff, MulOpposite.op_eq_one_iff, Quaternion.self_mul_star,
    Quaternion.star_mul_self, and_self, Quaternion.normSq_eq_norm_mul_self, ← sq,
    ← Quaternion.coe_one, Quaternion.coe_inj, pow_eq_one_iff_of_nonneg (norm_nonneg q) two_ne_zero]

/-- A flat connection has a parallel frame over a ball. -/
private theorem exists_isFrameAlong_ball [FiniteDimensional ℝ F] {x : F} {r : ℝ}
    (hα : IsConnectionOn α W) (hflat : ∀ x ∈ W, ∀ s s', formCurvature α x s s' = 0)
    (hr : ball x r ⊆ W) : ∃ g, IsFrameAlong (.id ℝ F) α (ball x r) g := by
  refine (exists_isFrameAlong (j := .id ℝ F) (σ := fun y => y - x) (h := fun _ => 1)
    ⟨hα.contDiffOn.mono hr, fun y v hy => hα.re y v (hr hy)⟩ isOpen_ball
    (fun y hy => hflat y (hr hy)) (fun y s => add_sub_right_comm y s x)
    (contDiff_id.sub contDiff_const) (fun y hy τ hτ => ?_) contDiffOn_const (by simp)).imp
      fun g hg => hg.1
  have h1 : y - (1 - τ) • (y - x) - x = τ • (y - x) := by
    rw [sub_smul, one_smul]
    abel
  have h2 := mem_ball_iff_norm.1 hy
  show y - (1 - τ) • (y - x) ∈ ball x r
  rw [mem_ball_iff_norm, h1, norm_smul, Real.norm_of_nonneg hτ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt h2

/-- **A flat connection over a simply connected open set** has a parallel frame. -/
theorem exists_isFrameAlong_of_isSimplyConnected [FiniteDimensional ℝ F]
    (hα : IsConnectionOn α W) (hW : IsOpen W) (hs : IsSimplyConnected W)
    (hflat : ∀ x ∈ W, ∀ s s', formCurvature α x s s' = 0) :
    ∃ g, IsFrameAlong (.id ℝ F) α W g := by
  have := hs.simplyConnectedSpace
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  choose r hr0 hr using fun x : W => Metric.isOpen_iff.1 hW x x.2
  choose f hf using fun x : W => exists_isFrameAlong_ball hα hflat (hr x)
  have hU (x : W) : IsOpen ((↑) ⁻¹' ball (x : F) (r x) : Set W) :=
    isOpen_ball.preimage continuous_subtype_val
  have hcompat (x x' : W) : ∀ y ∈ ((↑) ⁻¹' ball (x : F) (r x) : Set W) ∩
      (↑) ⁻¹' ball (x' : F) (r x'), ∃ c : unitary ℍ[ℝ]ᵐᵒᵖ, ∀ᶠ z : W in 𝓝 y,
        f x' z = c • f x z := fun y hy => by
    refine ⟨⟨.op (star (f x y) * f x' y), op_mem_unitary_iff.2 ?_⟩, ?_⟩
    · rw [norm_mul, norm_star, (hf x).norm_eq_one _ hy.1, (hf x').norm_eq_one _ hy.2, one_mul]
    · filter_upwards [((hU x).inter (hU x')).mem_nhds hy] with z hz
      have h2 := ((hf x).mono inter_subset_left).eq_mul_of_isPreconnected (x := 0)
        ⟨hα.contDiffOn.mono (inter_subset_left.trans (hr x)),
          fun y v hy => hα.re y v (hr x hy.1)⟩ (isOpen_ball.inter isOpen_ball)
        ((hf x').mono inter_subset_right) (isOpen_ball.inter isOpen_ball)
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected (fun s hs => by simpa using hs)
        hy hz
      simpa using h2
  have hrigid (x : W) : ∀ y ∈ ((↑) ⁻¹' ball (x : F) (r x) : Set W), ∀ c : unitary ℍ[ℝ]ᵐᵒᵖ,
      (∀ᶠ z : W in 𝓝 y, c • f x z = f x z) → c = 1 := fun y hy c hc => by
    have h1 : f x y * MulOpposite.unop (c : ℍ[ℝ]ᵐᵒᵖ) = f x y := hc.self_of_nhds
    exact Subtype.ext (MulOpposite.unop_injective ((mul_eq_left₀ (norm_ne_zero_iff.1
      (by simp [(hf x).norm_eq_one _ hy]))).1 h1))
  obtain ⟨g, hg⟩ := exists_forall_eventually_eq_smul hU (fun x => ⟨x, mem_ball_self (hr0 x)⟩)
    hcompat hrigid
  have key (x : W) : ∃ u : ℍ[ℝ], ‖u‖ = 1 ∧
      Function.extend (↑) g 0 =ᶠ[𝓝 (x : F)] fun z => f x z * u := by
    obtain ⟨c, hc⟩ := hg x x (mem_ball_self (hr0 x))
    refine ⟨MulOpposite.unop (c : ℍ[ℝ]ᵐᵒᵖ), op_mem_unitary_iff.1 c.2, ?_⟩
    rw [Filter.EventuallyEq, ← hW.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.eventually_map]
    filter_upwards [hc] with z hz
    rw [Subtype.val_injective.extend_apply, hz]
    rfl
  refine ⟨Function.extend (↑) g 0, fun x hx => ?_, fun x hx => ?_, fun x s hx => ?_⟩
  · obtain ⟨u, -, h⟩ := key ⟨x, hx⟩
    exact ((((hf ⟨x, hx⟩).contDiffOn.contDiffAt (ball_mem_nhds x (hr0 _))).mul
      contDiffAt_const).congr_of_eventuallyEq h).contDiffWithinAt
  · obtain ⟨u, hu, h⟩ := key ⟨x, hx⟩
    rw [h.eq_of_nhds, norm_mul, hu, (hf ⟨x, hx⟩).norm_eq_one x (mem_ball_self (hr0 _)), mul_one]
  · obtain ⟨u, -, h⟩ := key ⟨x, hx⟩
    have h1 := mem_ball_self (x := x) (hr0 ⟨x, hx⟩)
    rw [h.fderiv_eq, h.eq_of_nhds, fderiv_mul_const' (((hf ⟨x, hx⟩).contDiffOn.contDiffAt
      (ball_mem_nhds x (hr0 _))).differentiableAt (by simp)), ← mul_assoc, ← neg_mul,
      ← (hf ⟨x, hx⟩).fderiv_eq x s h1]
    rfl

end FurtherProofs.PropertyP
