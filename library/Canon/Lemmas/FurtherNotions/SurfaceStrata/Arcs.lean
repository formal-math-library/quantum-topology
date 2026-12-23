/-
Labels of a circle that change only at given points.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.ArcLabels
import Canon.Lemmas.FurtherNotions.SurfaceStrata.CircleMap

/-!
# Labels of arcs

A label on a circle that is the same on both sides of every point of an arc is the same at the two
ends of the arc.  The points of the circle are ordered by the angle from a point `ζ`.

## Main results

* `FurtherNotions.SurfaceStrata.eq_of_arc`: an arc between two points.
* `FurtherNotions.SurfaceStrata.eq_of_last_arc`: the arc from a point to `ζ`.
-/

open ComplementaryLemmas.GluingStage Real Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

variable {L : Type*} {F : Circle → L} {ζ p q : Circle} {l l' : L}

theorem eq_of_angle {θ : ℝ} (h0 : 0 < θ) (hθ : Circle.angleDiff ζ p + θ ≤ 2 * π)
    (h : ∀ ξ, Circle.angleDiff ζ p < Circle.angleDiff ζ ξ →
      Circle.angleDiff ζ ξ < Circle.angleDiff ζ p + θ → ∃ l, Before F ξ l ∧ After F ξ l)
    (hp : After F p l) (hq : Before F (p * Circle.exp θ) l') : l = l' := by
  refine eq_of_sides (f := fun t => F (p * Circle.exp t)) h0 (fun t ht => ?_) hp hq.eventually
  have ha : Circle.angleDiff ζ (p * Circle.exp t) = Circle.angleDiff ζ p + t := by
    have := Circle.angleDiff_nonneg ζ p
    refine Circle.angleDiff_eq_of_exp_mul (by linarith [ht.1]) (by linarith [ht.2]) ?_
    rw [Circle.exp_add, mul_right_comm, Circle.exp_angleDiff_mul]
  obtain ⟨l, hb, ha⟩ := h (p * Circle.exp t) (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨l, ?_⟩
  rw [← Iio_union_Ioi, nhdsWithin_union, Filter.eventually_sup]
  exact ⟨hb.eventually, ha.eventually⟩

/-- **The label of an arc** just after its first point is that just before its last point. -/
theorem eq_of_arc (hpq : Circle.angleDiff ζ p < Circle.angleDiff ζ q)
    (h : ∀ ξ, Circle.angleDiff ζ p < Circle.angleDiff ζ ξ →
      Circle.angleDiff ζ ξ < Circle.angleDiff ζ q → ∃ l, Before F ξ l ∧ After F ξ l)
    (hp : After F p l) (hq : Before F q l') : l = l' := by
  refine eq_of_angle (ζ := ζ) (sub_pos.2 hpq) ?_ (fun ξ h1 h2 => h ξ h1 ?_) hp ?_
  · linarith [Circle.angleDiff_lt_two_pi ζ q]
  · linarith
  · rwa [show p * Circle.exp (Circle.angleDiff ζ q - Circle.angleDiff ζ p) = q from ?_]
    nth_rw 1 [← Circle.exp_angleDiff_mul (x := ζ) (y := p)]
    rw [mul_right_comm, ← Circle.exp_add, add_sub_cancel, Circle.exp_angleDiff_mul]

/-- The label of the arc from a point to the point from which the angles are counted. -/
theorem eq_of_last_arc (h : ∀ ξ, Circle.angleDiff ζ p < Circle.angleDiff ζ ξ →
      ∃ l, Before F ξ l ∧ After F ξ l)
    (hp : After F p l) (hζ : Before F ζ l') : l = l' := by
  refine eq_of_angle (ζ := ζ) (θ := 2 * π - Circle.angleDiff ζ p)
    (sub_pos.2 (Circle.angleDiff_lt_two_pi ζ p)) (by linarith) (fun ξ h1 _ => h ξ h1) hp ?_
  rwa [show p * Circle.exp (2 * π - Circle.angleDiff ζ p) = ζ from ?_]
  nth_rw 1 [← Circle.exp_angleDiff_mul (x := ζ) (y := p)]
  rw [mul_right_comm, ← Circle.exp_add, add_sub_cancel, Circle.exp_two_pi, one_mul]

end FurtherNotions.SurfaceStrata
