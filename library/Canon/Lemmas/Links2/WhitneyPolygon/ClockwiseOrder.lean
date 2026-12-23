/-
The vertices of a polygon are points of the circle in clockwise order.
-/
import Canon.Lemmas.JacobiGroup.CircleOrder
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Points of the circle in clockwise order

The angle from `w` counterclockwise to `z` is `Circle.angleDiff w z`.  Points of the unit circle
are the vertices of a polygon exactly when one meets them in their order on the way around the
circle, clockwise from the first one.  They determine the angles up to one multiple of `2π`.

## Main results

* `Published2.PolygonVertices.exists_exp_angle_iff`: which points are vertices.
* `Published2.PolygonVertices.exp_angle_eq_iff`: the angles of given vertices.
-/

open Real

namespace Published2.PolygonVertices

variable {m : ℕ}

/-- The angle from a vertex counterclockwise to the first one. -/
theorem angleDiff_exp_angle (P : PolygonVertices m) (j : Fin (m + 1)) :
    Circle.angleDiff (Circle.exp (P.angle j.castSucc)) (Circle.exp (P.angle 0)) =
      P.angle 0 - P.angle j.castSucc := by
  have h := P.strictAnti_angle (Fin.castSucc_lt_last j)
  rw [P.angle_last] at h
  exact Circle.angleDiff_exp (P.strictAnti_angle.antitone (Fin.zero_le _)) (by linarith)

/-- Points of the circle are the vertices of a polygon exactly when they are labelled in clockwise
order: on the way around the circle, clockwise from the first one, one meets them in their order. -/
theorem exists_exp_angle_iff (p : Fin (m + 1) → Circle) :
    (∃ P : PolygonVertices m, ∀ j, Circle.exp (P.angle j.castSucc) = p j) ↔
      StrictMono fun j => Circle.angleDiff (p j) (p 0) := by
  constructor
  · rintro ⟨P, hP⟩ i j hij
    have h := P.strictAnti_angle (Fin.castSucc_lt_castSucc_iff.2 hij)
    simp only [← hP, Fin.castSucc_zero, angleDiff_exp_angle]
    linarith
  · intro h
    obtain ⟨t, ht⟩ := Circle.exp_surjective (p 0)
    let θ : Fin (m + 2) → ℝ := Fin.snoc (fun j => t - Circle.angleDiff (p j) (p 0)) (t - 2 * π)
    have h1 (j : Fin (m + 1)) : θ j.castSucc = t - Circle.angleDiff (p j) (p 0) :=
      Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
    have h2 : θ (Fin.last _) = t - 2 * π := Fin.snoc_last (α := fun _ => ℝ) _ _
    refine ⟨⟨θ, fun i j hij => ?_, ?_⟩, fun j => ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans_le (Fin.le_last j)).ne
      rw [h1]
      refine Fin.lastCases (fun _ => ?_) (fun j hij => ?_) j hij
      · rw [h2]
        linarith [Circle.angleDiff_lt_two_pi (p i) (p 0)]
      · rw [h1]
        linarith [h (Fin.castSucc_lt_castSucc_iff.1 hij)]
    · have h3 := h1 0
      rw [Circle.angleDiff_self, sub_zero, Fin.castSucc_zero] at h3
      rw [h2, h3]
    · refine (congrArg Circle.exp (h1 j)).trans ?_
      rw [Circle.exp_sub, ht, div_eq_iff_eq_mul, mul_comm, Circle.exp_angleDiff_mul]

/-- Two polygons have the same vertices exactly when their angles differ by one multiple of
`2π`. -/
theorem exp_angle_eq_iff (P Q : PolygonVertices m) :
    (∀ j : Fin (m + 1), Circle.exp (P.angle j.castSucc) = Circle.exp (Q.angle j.castSucc)) ↔
      ∃ n : ℤ, ∀ j, P.angle j = Q.angle j + n * (2 * π) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h 0)
    rw [Fin.castSucc_zero] at hn
    refine ⟨n, Fin.lastCases ?_ fun j => ?_⟩
    · rw [P.angle_last, Q.angle_last, hn]
      ring
    · have h1 := P.angleDiff_exp_angle j
      have h2 := Q.angleDiff_exp_angle j
      rw [h, ← Fin.castSucc_zero, h, Fin.castSucc_zero] at h1
      linarith
  · rintro ⟨n, hn⟩ j
    exact Circle.exp_eq_exp.2 ⟨n, hn _⟩

end Published2.PolygonVertices
