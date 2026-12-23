/-
The standard ball and the ball with two balls removed as bordisms, in every dimension.
-/
import Canon.Bordism.BallsRemoved
import Canon.Bordism.Domain
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.GluckCriterion.FusionTube
import Canon.Lemmas.Bordism.GluckCriterion.TubeCut
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.HandleCalculus.StandardBall
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold3.SolidTorusGluing

/-!
# A ball with two balls removed exists in every dimension

The standard ball is cut along two small balls, which gives the ball with two balls removed.

## Main results

* `HandleCalculus.exists_standardBallMinusTwoBalls`: for `1 ≤ m` there is a bordism identified
  with the standard ball of `ℝ^(m + 1)` less two balls.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

variable {m : ℕ}

/-- The function measuring the small ball about `c`. -/
private theorem tubeLevel_small {c : EuclideanSpace ℝ (Fin (m + 1))}
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tubeLevel (fun v => c + (1 / 4 : ℝ) • v) (fun v => ‖v‖) x = min (4 * dist x c - 1) 1 := by
  have hi := (Manifold.homothety_translate_spec c (by norm_num : (0 : ℝ) < 1 / 4)).2.1
  have hx : x = c + (1 / 4 : ℝ) • ((4 : ℝ) • (x - c)) := by
    rw [smul_smul]
    norm_num
  conv_lhs => rw [hx]
  rw [tubeLevel_apply hi (F := fun v => c + (1 / 4 : ℝ) • v), norm_smul, dist_eq_norm]
  norm_num

/-- The ball with two balls removed exists. -/
theorem exists_standardBallMinusTwoBalls (hm : 1 ≤ m) :
    ∃ (P : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
        (ClosedOrientedManifold.sphere m))
      (ι : P.carrier → EuclideanSpace ℝ (Fin (m + 1))), IsStandardBallMinusTwoBalls P ι := by
  obtain ⟨W, ι, hW, hWr, hWo⟩ := exists_standardBall hm
  set a : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (-(1 / 2)) with ha
  set b : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 / 2) with hb
  have hab : dist a b = 1 := by
    rw [ha, hb, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ)]
    norm_num
  have hna : ‖a‖ = 1 / 2 := by
    rw [ha, PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ)]
    norm_num
  have hnb : ‖b‖ = 1 / 2 := by
    rw [hb, PiLp.norm_single 2 (fun _ : Fin (m + 1) => ℝ)]
    norm_num
  have htube := fun c : EuclideanSpace ℝ (Fin (m + 1)) =>
    let h := Manifold.homothety_translate_spec c (by norm_num : (0 : ℝ) < 1 / 4)
    isTubeLevel_tubeLevel (F := fun v => c + (1 / 4 : ℝ) • v) (isRadialCollar_radial hm) h.1 h.2.1
      h.2.2
  have hsep : ∀ x, tubeLevel (fun v => a + (1 / 4 : ℝ) • v) (fun v => ‖v‖) x = 1 ∨
      tubeLevel (fun v => b + (1 / 4 : ℝ) • v) (fun v => ‖v‖) x = 1 := fun x => by
    rw [tubeLevel_small, tubeLevel_small]
    by_cases h : dist x a < 1 / 2
    · right
      have := dist_triangle a x b
      rw [hab, dist_comm a x] at this
      exact min_eq_right (by linarith)
    · left
      exact min_eq_right (by linarith)
  have hband : ∀ c : EuclideanSpace ℝ (Fin (m + 1)), ‖c‖ = 1 / 2 →
      ∀ p : ℝ × (ClosedOrientedManifold.sphere m).carrier, |p.1| < 1 / 2 →
        ‖c + (1 / 4 : ℝ) • Manifold.radial p‖ < 1 := fun c hc p hp => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, hc, show ‖Manifold.radial p‖ = 1 + p.1 from
      Manifold.norm_radial (by linarith [(abs_lt.1 hp).1])]
    norm_num
    linarith [(abs_lt.1 hp).2]
  obtain ⟨-, P, -, κ, -, -, hP, -, hr, -, hin, -, hout⟩ :=
    IsDomain.exists_cut_tubeLevel (o := Manifold.Orientation.euclidean (m + 1)) (W := W) (ι := ι)
      hW ((htube a).add (htube b) hsep)
      (by
        rintro ⟨t, y | y⟩ hp <;> rw [hWr]
        · exact Filter.mem_of_superset (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.2 (hband a hna (t, y) hp))) ball_subset_closedBall
        · exact Filter.mem_of_superset (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.2 (hband b hnb (t, y) hp))) ball_subset_closedBall)
      (fun x => isEmptyElim x)
      (fun z => by
        have hz : ‖ι (W.outEnd z)‖ = 1 :=
          (congrArg norm (hWo z)).trans (mem_sphere_zero_iff_norm.1 z.2)
        have h₁ := norm_sub_norm_le (ι (W.outEnd z)) a
        have h₂ := norm_sub_norm_le (ι (W.outEnd z)) b
        rw [hz, hna, ← dist_eq_norm] at h₁
        rw [hz, hnb, ← dist_eq_norm] at h₂
        rw [tubeLevel_small, tubeLevel_small, min_eq_right (by linarith),
          min_eq_right (by linarith)]
        norm_num)
  refine ⟨P, κ, hP, ?_, fun z => ?_, fun z => ?_, fun z => (hout z).trans (hWo z)⟩
  · rw [hr, hWr]
    ext x
    rw [mem_inter_iff, mem_ofPred_eq, mem_sdiff, mem_union, mem_ball, mem_ball, tubeLevel_small,
      tubeLevel_small, ← ha, ← hb, not_or, not_lt, not_lt]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · constructor
      · by_contra h'
        rw [not_le] at h'
        linarith [min_le_left (4 * dist x a - 1) (1 : ℝ),
          min_le_right (4 * dist x b - 1) (1 : ℝ)]
      · by_contra h'
        rw [not_le] at h'
        linarith [min_le_right (4 * dist x a - 1) (1 : ℝ),
          min_le_left (4 * dist x b - 1) (1 : ℝ)]
    · have := dist_triangle a x b
      rw [hab, dist_comm a x] at this
      rcases le_total (1 / 2 : ℝ) (dist x a) with h' | h'
      · rw [min_eq_right (by linarith : (1 : ℝ) ≤ 4 * dist x a - 1)]
        linarith [le_min (by linarith [h.2] : (0 : ℝ) ≤ 4 * dist x b - 1) zero_le_one]
      · rw [min_eq_right (by linarith : (1 : ℝ) ≤ 4 * dist x b - 1)]
        linarith [le_min (by linarith [h.1] : (0 : ℝ) ≤ 4 * dist x a - 1) zero_le_one]
  · refine (hin (Sum.inl z)).trans ?_
    show a + (1 / 4 : ℝ) • Manifold.radial (0, z) = _
    simp [Manifold.radial, ha]
  · refine (hin (Sum.inr z)).trans ?_
    show b + (1 / 4 : ℝ) • Manifold.radial (0, z) = _
    simp [Manifold.radial, hb]

end HandleCalculus

end
