import Canon.Lemmas.Links.Proofs.PlanarAlgebra.OuterRotation
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.CapPosition
import Canon.Published.AnnularTL.CapTangle

/-!
# Caps of annular diagrams

The annular Temperley–Lieb diagrams that join two neighbouring inner points, and carry the other
points to the outer circle, are defined by `AnnularTL.Diagram.capAt` for a cap at any point of the
universal cover, and by `Published.AnnularTL.capDiagram` for a cap at one of the inner points.  The
two differ by a rotation of the outer circle, and are equal if the cap does not cross the base
point.

## Main results

* `Published.Links.CapPosition.capAt_eq`: the rotation between the two diagrams, for every cap.
* `Published.Links.CapPosition.capDiagram`: the two diagrams are equal for every cap that does not
  cross the base point.
-/

namespace Published.Links.CapPosition

open _root_.AnnularTL Published.AnnularTL

variable {n p : ℕ}

/-- The point with a given number is the shifted one. -/
theorem shift_eq {c : ℤ} {x y : Point n} (h : x.pos + c = y.pos) : x.shift c = y :=
  Point.pos_injective ((Point.pos_shift c x).trans h)

/-- The curves of a diagram with turned circles. -/
theorem arc_turn (a b : ℤ) (D : Diagram n p) (x : Boundary n p) :
    (turn a b D).arc x = Sum.map (Point.shift a) (Point.shift b)
      (D.arc (Sum.map (Point.shift (-a)) (Point.shift (-b)) x)) := by
  rcases x with x | x
  · exact arc_turn_inl a b D x
  · rcases h : D.arc (Sum.inr (x.shift (-b))) with y | y <;>
      simp [turn, Diagram.adjoint, Diagram.shiftInner, Boundary.shiftInner, h]

/-- Turning the circles twice is turning them once by the sums. -/
theorem turn_turn (a b a' b' : ℤ) (D : Diagram n p) :
    turn a' b' (turn a b D) = turn (a + a') (b + b') D := by
  refine Diagram.ext (funext fun x => ?_) rfl
  have h (n : ℕ) (a b : ℤ) : Point.shift (n := n) b ∘ Point.shift a = Point.shift (a + b) :=
    funext (Point.shift_shift a b)
  simp only [arc_turn, Sum.map_map]
  rw [h, h, h, h, neg_add_rev, neg_add_rev]

/-- The same number of whole turns of both circles changes nothing. -/
theorem turn_mul (c : ℤ) (D : Diagram n p) : turn (c * n) (c * p) D = D := by
  refine Diagram.ext (funext fun x => ?_) rfl
  have h (n : ℕ) (c : ℤ) : Point.shift (n := n) (c * n) = Point.translate c :=
    funext fun x => shift_eq (Point.pos_translate c x).symm
  rw [arc_turn, ← neg_mul, ← neg_mul, h, h, h, h]
  change Boundary.translate c (D.arc (Boundary.translate (-c) x)) = _
  rw [← D.arc_translate]
  rcases x with x | x <;> simp [Boundary.translate, Point.translate]

/-- Turning the outer circle alone. -/
theorem shiftOuter_eq_turn (r : ℤ) (D : Diagram n p) : D.shiftOuter r = turn 0 (-r) D := by
  rw [turn, neg_zero, Diagram.shiftInner_zero, neg_neg]
  rfl

/-- The cap between the last two inner points is the one between the first two, turned. -/
theorem turn_lastCap (n : ℕ) : turn (-n) (-n) (Diagram.lastCap n) = firstCap n := by
  refine Diagram.ext (funext fun x => ?_) rfl
  rw [arc_turn, neg_neg]
  rcases x with ⟨q, ⟨_ | _ | r, hr⟩⟩ | ⟨q, s⟩
  · rw [Sum.map_inl, shift_eq (y := Point.penultimate q) (by simp [Point.pos, Point.penultimate])]
    simp only [Diagram.lastCap, Point.penultimate, lt_irrefl, dite_false, if_true]
    exact congrArg Sum.inl (shift_eq (by simp [Point.pos, Point.ultimate]; ring))
  · rw [Sum.map_inl, shift_eq (y := Point.ultimate q) (by simp [Point.pos, Point.ultimate]; ring)]
    simp only [Diagram.lastCap, Point.ultimate, Nat.not_succ_lt_self, dite_false, Nat.succ_ne_self,
      if_false]
    exact congrArg Sum.inl (shift_eq (by simp [Point.pos, Point.penultimate]))
  · rw [Sum.map_inl, shift_eq (y := (q + 1, ⟨r, by omega⟩)) (by simp [Point.pos]; ring)]
    simp only [Diagram.lastCap, show r < n by omega, dite_true]
    exact congrArg Sum.inr (shift_eq (by simp [Point.pos]; ring))
  · rw [Sum.map_inr, shift_eq (y := (q + 1, s)) (by simp [Point.pos]; ring)]
    exact congrArg Sum.inl (shift_eq (by simp [Point.pos, Point.addTwo]; ring))

/-- The cap at a point numbered `j` is the cap at the first point with both circles turned by `j`
points. -/
theorem capAt_eq_turn (n : ℕ) (j : ℤ) : Diagram.capAt n j = turn j j (firstCap n) := by
  have h : Diagram.capAt n j = turn (j - n) (j - n) (Diagram.lastCap n) := by
    refine Diagram.ext (funext fun x => ?_) rfl
    change (((Diagram.lastCap n).shiftOuter (n - j)).arc (x.shiftInner (n - j))).shiftInner _ = _
    rw [Diagram.shiftOuter_arc, arc_turn, neg_sub]
    rcases x with x | x <;> simp [Boundary.shiftInner, Sum.map_map]
  rw [h, ← turn_lastCap, turn_turn, neg_add_eq_sub]

/-- **Every cap is a turned cap at one of the inner points**: the integers are the numbers
`i + q (p + 2)` for an inner point `i` and a period `q`, and `AnnularTL.Diagram.capAt` at such a
number is the composite of `Published.AnnularTL.capDiagram p i` with the rotation of the outer
circle by `2 q` points, or by `2 q + 2` points if `i` is the last inner point, from where the cap
crosses the base point. -/
theorem capAt_eq (p : ℕ) (i : Fin (p + 2)) (q : ℤ) :
    Diagram.capAt p (i + q * (p + 2)) =
      (Diagram.rotation p (2 * if i = Fin.last (p + 1) then q + 1 else q)).comp
        (Published.AnnularTL.capDiagram p i) := by
  rw [← neg_neg (2 * _), ← (OuterRotation.shiftOuter_eq _ _).1, shiftOuter_eq_turn, neg_neg,
    Published.AnnularTL.capDiagram, turn_turn, capAt_eq_turn]
  refine (congrArg _ (turn_mul (-q) (firstCap p)).symm).trans ((turn_turn _ _ _ _ _).trans ?_)
  congr 1
  · push_cast
    ring
  · split_ifs <;> ring

/-- `AnnularTL.Diagram.capAt` and `Published.AnnularTL.capDiagram` are the same diagram for the cap
at every inner point `i` but the last one. -/
theorem capDiagram {p : ℕ} {i : Fin (p + 2)} (hi : i ≠ Fin.last (p + 1)) :
    Diagram.capAt p i = Published.AnnularTL.capDiagram p i := by
  rw [capAt_eq_turn, Published.AnnularTL.capDiagram, if_neg hi]

end Published.Links.CapPosition
