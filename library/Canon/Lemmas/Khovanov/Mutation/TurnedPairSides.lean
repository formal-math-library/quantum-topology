/-
The correspondence of points, velocities and heights in a pair of turned links.
-/
import Canon.Lemmas.Khovanov.Mutation.RadialWall

/-!
# The two sides of a turned pair

In a turned pair the second link is the image of the first under the map that is the half turn
inside the cylinder and the identity outside.  On each side this map is linear; it keeps the
distance from the vertical axis, induces a map of the plane and may change the sign of the height.

## Main definitions and results

* `Knot.TurnedPair.sideTurn`, `Knot.TurnedPair.move`: the linear map on a side and the map that
  carries either link to the other.
* `Knot.TurnedPair.symm`: the relation is symmetrical.
* `Knot.TurnedPair.exists_deriv_eq`: velocities at corresponding points.
-/

open Set Diagram
open scoped Manifold

noncomputable section

namespace Knot

namespace TurnedPair

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
  (hM : TurnedPair L L')

/-- The half turn on the inner side of the wall, the identity on the outer side. -/
def sideTurn (b : Bool) : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if b then axisTurn hM.axis else ContinuousLinearEquiv.refl ℝ _

/-- Whether the half turn reverses the orientation of the horizontal plane: the axis lies in it. -/
def reverses : Bool :=
  decide (hM.axis ≠ 2)

/-- The map of space that carries either link onto the other. -/
def move (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  hM.sideTurn (decide (‖vertProj x‖ < 1)) x

/-- On either side the map is its own inverse. -/
@[simp]
theorem sideTurn_sideTurn (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    hM.sideTurn b (hM.sideTurn b x) = x := by
  cases b <;> simp [sideTurn]

/-- On either side the distance from the vertical axis is kept. -/
@[simp]
theorem norm_vertProj_sideTurn (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖vertProj (hM.sideTurn b x)‖ = ‖vertProj x‖ := by
  cases b <;> simp [sideTurn, norm_vertProj_axisTurn]

/-- Points over one point of the plane go to points over one point of the plane. -/
theorem vertProj_sideTurn_eq (b : Bool) {x y : EuclideanSpace ℝ (Fin 3)}
    (h : vertProj x = vertProj y) : vertProj (hM.sideTurn b x) = vertProj (hM.sideTurn b y) := by
  cases b
  · simpa [sideTurn] using h
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [vertProj, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp [sideTurn, vertProj, axisTurn_apply, h0, h1]

/-- The determinant of two projected vectors changes sign under a turn that reverses the plane. -/
theorem planeDet_sideTurn (b : Bool) (u v : EuclideanSpace ℝ (Fin 3)) :
    planeDet (vertProj (hM.sideTurn b u)) (vertProj (hM.sideTurn b v)) =
      (if b && hM.reverses then -1 else 1) * planeDet (vertProj u) (vertProj v) := by
  cases b
  · simp [sideTurn]
  · obtain h | h | h := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) hM.axis <;>
      simp +decide [sideTurn, reverses, h, planeDet, vertProj, axisTurn_apply] <;> ring

/-- The height changes sign under a turn about an axis in the plane. -/
theorem sideTurn_apply_two (b : Bool) (x : EuclideanSpace ℝ (Fin 3)) :
    hM.sideTurn b x 2 = if b && hM.reverses then -x 2 else x 2 := by
  cases b
  · simp [sideTurn]
  · obtain h | h | h := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) hM.axis <;>
      simp +decide [sideTurn, reverses, h, axisTurn_apply]

/-- The side of a point is kept. -/
@[simp]
theorem norm_vertProj_move (x : EuclideanSpace ℝ (Fin 3)) :
    ‖vertProj (hM.move x)‖ = ‖vertProj x‖ :=
  hM.norm_vertProj_sideTurn _ x

/-- The map that carries either link onto the other is its own inverse. -/
@[simp]
theorem move_move (x : EuclideanSpace ℝ (Fin 3)) : hM.move (hM.move x) = x := by
  simp [move]

/-- Points over one point of the plane go to points over one point of the plane. -/
theorem vertProj_move_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : vertProj x = vertProj y) :
    vertProj (hM.move x) = vertProj (hM.move y) := by
  rw [move, move, h]
  exact hM.vertProj_sideTurn_eq _ h

/-- On the wall and outside, the map is the identity. -/
theorem move_of_one_le {x : EuclideanSpace ℝ (Fin 3)} (h : 1 ≤ ‖vertProj x‖) : hM.move x = x := by
  simp [move, sideTurn, not_lt.2 h]

/-- The second link is the image of the first. -/
theorem mem_carrier_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ L'.carrier ↔ hM.move x ∈ L.carrier := by
  rcases lt_or_ge ‖vertProj x‖ 1 with h | h
  · simpa [move, sideTurn, h] using hM.mem_inside x h
  · rw [hM.move_of_one_le h]
    exact hM.mem_outside x h

/-- Every point of the second link comes from a point of the first. -/
theorem exists_apply_eq (i' : Fin n') (s' : ℝ) : ∃ i s, L i s = hM.move (L' i' s') := by
  have := (hM.mem_carrier_iff (L' i' s')).1 (mem_iUnion.2 ⟨i', mem_range_self s'⟩)
  simpa [Link.carrier, eq_comm] using this

/-- The velocities at corresponding points off the wall. -/
theorem exists_deriv_eq {i : Fin n} {s : ℝ} {i' : Fin n'} {s' : ℝ}
    (h : L i s = hM.move (L' i' s')) (hne : ‖vertProj (L i s)‖ ≠ 1) {b : Bool}
    (hb : b = decide (‖vertProj (L i s)‖ < 1)) :
    ∃ c : ℝ, 0 < c ∧ deriv (L' i') s' =
      (if b && hM.insideReversed then -c else c) • hM.sideTurn b (deriv (L i) s) := by
  subst hb
  have h' : L' i' s' = hM.move (L i s) := by rw [h, move_move]
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [move, sideTurn, hlt, decide_true, if_true] at h' ⊢
    simpa using hM.deriv_inside i s i' s' hlt h'
  · rw [hM.move_of_one_le hgt.le] at h'
    simpa [sideTurn, not_lt.2 hgt.le] using hM.deriv_outside i s i' s' hgt h'

/-- Near the wall the second link consists of the same four radial segments. -/
theorem mem_wall' (x : EuclideanSpace ℝ (Fin 3)) (h : |‖vertProj x‖ - 1| ≤ hM.width) :
    x ∈ L'.carrier ↔ ∃ k, x = ‖vertProj x‖ • wallPoint k := by
  rcases lt_or_ge ‖vertProj x‖ 1 with hlt | hge
  · rw [hM.mem_inside x hlt, hM.mem_wall _ (by rwa [norm_vertProj_axisTurn]),
      norm_vertProj_axisTurn]
    constructor
    · rintro ⟨k, hk⟩
      have h' := congrArg (axisTurn hM.axis) hk
      rw [axisTurn_axisTurn, map_smul, axisTurn_wallPoint] at h'
      exact ⟨_, h'⟩
    · rintro ⟨k, hk⟩
      have h' := congrArg (axisTurn hM.axis) hk
      rw [map_smul, axisTurn_wallPoint] at h'
      exact ⟨_, h'⟩
  · rw [hM.mem_outside x hge]
    exact hM.mem_wall x h

/-- The pair may be read backwards. -/
def symm : TurnedPair L' L where
  axis := hM.axis
  width := hM.width
  width_pos := hM.width_pos
  width_lt := hM.width_lt
  mem_wall := hM.mem_wall'
  mem_inside x hx := by
    rw [hM.mem_inside _ (by rwa [norm_vertProj_axisTurn]), axisTurn_axisTurn]
  mem_outside x hx := (hM.mem_outside x hx).symm
  insideReversed := hM.insideReversed
  deriv_inside i' s' i s hlt h := by
    have h' : L' i' s' = axisTurn hM.axis (L i s) := by rw [h, axisTurn_axisTurn]
    obtain ⟨c, hc, hd⟩ := hM.deriv_inside i s i' s'
      (by rw [h, norm_vertProj_axisTurn]; exact hlt) h'
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    rw [hd, map_smul, axisTurn_axisTurn, smul_smul]
    cases hM.insideReversed <;> simp [inv_mul_cancel₀ hc.ne']
  deriv_outside i' s' i s hgt h := by
    obtain ⟨c, hc, hd⟩ := hM.deriv_outside i s i' s' (h ▸ hgt) h.symm
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [hd, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩

/-- Reading backwards gives the same map of space. -/
@[simp]
theorem symm_move : hM.symm.move = hM.move :=
  rfl

end TurnedPair

end Knot
