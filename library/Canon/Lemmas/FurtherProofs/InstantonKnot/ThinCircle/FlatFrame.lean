/-
Parallel frames of flat connections on simply connected open sets.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame

/-!
# Frames of flat connections

A flat connection form has a parallel frame on each ball, and two of them differ by a constant.  So
on a simply connected open set they can be continued to one parallel frame.

## Main result

* `FurtherProofs.InstantonKnot.exists_isFrameAlong_of_simplyConnectedSpace`
-/

open scoped ContDiff Quaternion Topology
open Set Metric Filter FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : F → F →L[ℝ] ℍ[ℝ]} {W : Set F}

/-- **Flat connections on simply connected open sets** have a parallel frame. -/
theorem exists_isFrameAlong_of_simplyConnectedSpace [FiniteDimensional ℝ F]
    (hα : IsConnectionOn α W) (hW : IsOpen W) [SimplyConnectedSpace W]
    (hflat : ∀ x ∈ W, ∀ v w, formCurvature α x v w = 0) :
    ∃ g, IsFrameAlong (ContinuousLinearMap.id ℝ F) α W g := by
  -- frames on balls
  have hball (x : W) : ∃ r > 0, ball (x : F) r ⊆ W ∧
      ∃ u, IsFrameAlong (ContinuousLinearMap.id ℝ F) α (ball (x : F) r) u := by
    obtain ⟨r, hr, hrW⟩ := isOpen_iff.1 hW x x.2
    obtain ⟨u, hu, -⟩ := exists_isFrameAlong (j := ContinuousLinearMap.id ℝ F) (α := α)
      (W := ball (x : F) r) (σ := fun y => y - x) (h := fun _ => 1)
      ⟨hα.contDiffOn.mono hrW, fun y v hy => hα.re y v (hrW hy)⟩ isOpen_ball
      (fun y hy v w => hflat y (hrW hy) v w) (fun y s => by simp [add_sub_right_comm])
      (contDiff_id.sub contDiff_const) (fun y hy τ hτ => by
        have h := (convex_ball (x : F) r) hy (mem_ball_self hr) hτ.1 (sub_nonneg.2 hτ.2) (by ring)
        convert h using 1
        simp
        module) contDiffOn_const fun _ _ => norm_one
    exact ⟨r, hr, hrW, u, hu⟩
  choose r hr hrW u hu using hball
  let U (x : W) : Set W := Subtype.val ⁻¹' ball (x : F) (r x)
  have hU (x : W) : IsOpen (U x) := isOpen_ball.preimage continuous_subtype_val
  have hu1 {x : W} {y : F} (hy : y ∈ ball (x : F) (r x)) : u x y * star (u x y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, (hu x).norm_eq_one y hy]
    simp
  have hunit {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ∈ unitary ℍ[ℝ] := by
    rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  have : LocallyPathConnectedSpace W := hW.locallyPathConnectedSpace
  obtain ⟨w, hw⟩ := exists_forall_eventually_eq_smul (B := W) (Y := ℍ[ℝ]) (G := unitary ℍ[ℝ])
    (f := fun x y => star (u x y)) hU (fun x => ⟨x, mem_ball_self (hr x)⟩)
    (fun x x' y hy => by
      obtain ⟨ε, hε, h⟩ := isOpen_iff.1 ((isOpen_ball (x := (x : F)) (ε := r x)).inter
        (isOpen_ball (x := (x' : F)) (ε := r x'))) y hy
      have hmono (x : W) (h : ball (y : F) ε ⊆ ball (x : F) (r x)) :
          IsFrameAlong (ContinuousLinearMap.id ℝ F) α (ball (y : F) ε) (u x) :=
        ⟨(hu x).contDiffOn.mono h, fun z hz => (hu x).norm_eq_one z (h hz),
          fun z s hz => (hu x).fderiv_eq z s (h hz)⟩
      refine ⟨⟨star (star (u x y) * u x' y), hunit ?_⟩, ?_⟩
      · rw [norm_star, norm_mul, norm_star, (hu x).norm_eq_one _ hy.1, (hu x').norm_eq_one _ hy.2,
          one_mul]
      · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          (ball_mem_nhds (y : F) hε)] with z hz
        have h1 := (hmono x fun z hz => (h hz).1).eq_mul_of_isPreconnected (x := (y : F))
          ⟨hα.contDiffOn.mono fun z hz => hrW x (h hz).1, fun z v hz => hα.re z v (hrW x (h hz).1)⟩
          isOpen_ball (hmono x' fun z hz => (h hz).2) (isOpen_ball (x := (0 : F)) (ε := ε))
          (convex_ball 0 ε).isPreconnected (fun s hs => by simpa using hs) (mem_ball_self hε)
          (s := (z : F) - y) (mem_ball_zero_iff.2 ((dist_eq_norm (z : F) y).symm.trans_lt hz))
        simp only [ContinuousLinearMap.id_apply, add_zero, add_sub_cancel] at h1
        show star _ = star _ * star _
        rw [h1, star_mul]) fun x y hy g hg => by
      have h1 : (g : ℍ[ℝ]) * star (u x y) = star (u x y) := hg.self_of_nhds
      refine Subtype.ext ((mul_eq_right₀ fun h => ?_).1 h1)
      have h2 := hu1 hy
      rw [h, mul_zero] at h2
      exact zero_ne_one h2
  classical
  let g (x : F) : ℍ[ℝ] := if h : x ∈ W then star (w ⟨x, h⟩) else 1
  have hg (x : W) : ∃ k : ℍ[ℝ], ‖k‖ = 1 ∧ g =ᶠ[𝓝 (x : F)] fun y => u x y * k := by
    obtain ⟨k, hk⟩ := hw x x (mem_ball_self (hr x))
    obtain ⟨V, hV, h⟩ := mem_nhds_induced _ _ _ |>.1 hk
    refine ⟨star k, ?_, ?_⟩
    · rw [norm_star, CStarRing.norm_coe_unitary]
    · filter_upwards [hV, hW.mem_nhds x.2] with y hy hyW
      have h1 : w ⟨y, hyW⟩ = k * star (u x y) := h hy
      simp only [g, dif_pos hyW, h1, star_mul, star_star]
  choose k hk hgk using hg
  have hf (x : W) := (hu x).mul_const isOpen_ball (hk x)
  refine ⟨g, fun x hx => ?_, fun x hx => ?_, fun x s hx => ?_⟩
  · exact (((hf ⟨x, hx⟩).contDiffOn.contDiffAt (ball_mem_nhds x (hr _))).congr_of_eventuallyEq
      (hgk ⟨x, hx⟩)).contDiffWithinAt
  · rw [(hgk ⟨x, hx⟩).self_of_nhds]
    exact (hf ⟨x, hx⟩).norm_eq_one x (mem_ball_self (hr _))
  · rw [(hgk ⟨x, hx⟩).fderiv_eq, (hgk ⟨x, hx⟩).self_of_nhds]
    exact (hf ⟨x, hx⟩).fderiv_eq x s (mem_ball_self (hr _))

end FurtherProofs.InstantonKnot
