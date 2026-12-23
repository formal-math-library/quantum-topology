/-
Turns of the polygon and the parametrisations of the boundary of the solid torus.
-/
import Canon.Lemmas.FurtherTheory.BorderedPairing.FramedEquivalence

/-!
# The solid torus after a turn of the polygon

The surface of a pointed matched circle of genus one is a square with opposite sides glued, and a
quarter turn of the square acts on it.  The half turn changes the parametrisation of the boundary
of the solid torus to an equivalent one, and the quarter turn, which exchanges the meridian and the
longitude, to one that is not equivalent.

## Main results

* `BorderedFloer.SolidModel.isBorderedEquivalent_halfTurn`.
* `BorderedFloer.SolidModel.not_isBorderedEquivalent_quarterTurn`.
-/

open scoped Manifold ContDiff Real
open Set Complex ComplexConjugate BorderedFloer.PlanarBand
open BorderedFloer.PointedMatchedCircle

noncomputable section

namespace BorderedFloer.SolidModel

/-- The quarter turn of the square. -/
def quarterTurn (Z : PointedMatchedCircle 1) : Z.Surface → Z.Surface :=
  Quot.map (fun x => ⟨I * (x : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, norm_I, one_mul]
      exact mem_closedBall_zero_iff.1 x.2⟩) (by
    have hside : ∀ (p : Fin (4 * 1)) (u : ℝ), I * sidePoint p u = sidePoint (p + 1) u := by
      intro p u
      rw [TorusSurface.square_side, TorusSurface.square_side, ← mul_assoc, ← pow_succ']
      congr 1
      fin_cases p <;> simp [pow_succ]
    rintro x y (⟨p, u, hu, hx, hy⟩ | ⟨hx, hx', hy, hy'⟩)
    · refine Or.inl ⟨p + 1, u, hu, ?_, ?_⟩
      · rw [← hside, ← hx]
      · rw [Z.partner_eq_add_two, add_right_comm, ← hside, ← Z.partner_eq_add_two, ← hy]
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · rwa [norm_mul, norm_I, one_mul]
      · rw [mul_pow, hx', mul_one, mul_one, I_pow_four]
      · rwa [norm_mul, norm_I, one_mul]
      · rw [mul_pow, hy', mul_one, mul_one, I_pow_four])

/-- The quarter turn exchanges the two angles, changing the sign of one. -/
theorem toAngles_I_mul (z : ℂ) : toAngles (I * z) = plane !![0, 1; -1, 0] (toAngles z) := by
  have hp : ∀ w : ℂ, plane !![0, 1; -1, 0] w = -I * w := fun w => by
    apply Complex.ext <;> simp [plane]
  have hd : squareDir (I * z) = -I * squareDir z := by
    rw [squareDir, squareDir, map_mul, conj_I, mul_assoc]
  have hn : ∀ w : ℂ, ‖-I * w‖ = ‖w‖ := fun w => by rw [norm_mul, norm_neg, norm_I, one_mul]
  have hs : ∀ w : ℂ, side (-I * w) = side w := fun w => by simp [side, max_comm]
  have hr : ∀ (c : ℝ) (w : ℂ), -I * ((c : ℂ) * w) = (c : ℂ) * (-I * w) := fun c w => by ring
  rw [hp, toAngles, toAngles, norm_mul, norm_I, one_mul, hd]
  split_ifs
  · rw [hr]
  · rw [place, place, hr, hn, reach, reach, hn, hs]

/-- The parametrisations of the boundary after a quarter turn. -/
theorem framed_quarterTurn (Z : PointedMatchedCircle 1) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (x : Z.Surface) : framed Z A (quarterTurn Z x) = framed Z (A * !![0, 1; -1, 0]) x := by
  induction x using Quot.ind with
  | mk x =>
    change atAngles 1 (plane A (toAngles (I * (x : ℂ)))) = atAngles 1 (plane _ (toAngles x))
    rw [toAngles_I_mul, plane_mul]

/-- The half turn of the square gives an equivalent bordered manifold. -/
theorem isBorderedEquivalent_halfTurn (Z : PointedMatchedCircle 1) :
    IsBorderedEquivalent orientation (framed Z 1) orientation
      fun x => framed Z 1 (quarterTurn Z (quarterTurn Z x)) := by
  have h : (fun x => framed Z 1 (quarterTurn Z (quarterTurn Z x))) = framed Z (-1) := by
    funext x
    rw [framed_quarterTurn, framed_quarterTurn]
    congr 1
    decide
  rw [h]
  exact (isBorderedEquivalent_framed_iff Z (by decide) (by decide)).2 (by decide)

/-- The quarter turn of the square gives a bordered manifold that is not equivalent: another curve
bounds a disc. -/
theorem not_isBorderedEquivalent_quarterTurn (Z : PointedMatchedCircle 1) :
    ¬ IsBorderedEquivalent orientation (framed Z 1) orientation
      fun x => framed Z 1 (quarterTurn Z x) := by
  have h : (fun x => framed Z 1 (quarterTurn Z x)) = framed Z !![0, 1; -1, 0] := by
    funext x
    rw [framed_quarterTurn, one_mul]
  rw [h, isBorderedEquivalent_framed_iff Z (by decide) (by decide)]
  decide

end BorderedFloer.SolidModel
