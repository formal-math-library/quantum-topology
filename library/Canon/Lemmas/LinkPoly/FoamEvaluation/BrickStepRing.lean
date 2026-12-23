/-
The exponents of a coloured step at a brick from the heights round it.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepOddPart

/-!
# The exponents of a step from the ring of heights

The exponents of the weight of a coloured step at a brick depend only on the heights at the brick
and at its six neighbours.  They do not change when the heights of the surface are shifted, nor when
the heights that are read on its lower side are shifted by an even number.

* `GlFoam.Brick.ringEuler`, `GlFoam.Brick.ringTurn`: the exponents, with
  `GlFoam.Brick.oddStepEuler_eq_ringEuler`.
* `GlFoam.Brick.ringEuler_add`, `GlFoam.Brick.ringTurn_add`: shifted heights.
-/

namespace GlFoam

namespace Brick

/-- The surface of a height runs along the border of two regions, where it is `g` and `g'`, and the
other height, `f` and `f'`, is odd on the lower side. -/
def IsOddBorder (g f g' f' : ℤ) : Prop := (g < g' ∧ Odd f) ∨ (g' < g ∧ Odd f')

instance (g f g' f' : ℤ) : Decidable (IsOddBorder g f g' f') := inferInstanceAs (Decidable (_ ∨ _))

/-- The Euler characteristic that a step adds to the part of the surface of a height with an odd
other height on its lower side, from the heights `G` and `F` at the neighbours, `g` and `f` at the
brick below the step and `g'` and `f'` above it. -/
def ringEuler (G F : Fin 6 → ℤ) (g f g' f' : ℤ) : ℤ :=
  let moved := IsOddBorder g f g' f'
  let before := fun k => IsOddBorder g f (G k) (F k)
  let after := fun k => moved ∨ IsOddBorder g' f' (G k) (F k)
  let leg := fun k => IsOddBorder (G (k - 1)) (F (k - 1)) (G k) (F k)
  (if moved then 1 else 0) - (Finset.univ.filter fun k => after k ∧ ¬ before k).card +
    (Finset.univ.filter fun k =>
      (after (k - 1) ∨ after k) ∧ ¬ (before (k - 1) ∨ before k ∨ leg k)).card

/-- The turning of a step that raises a brick, from the heights `G` at its neighbours. -/
def ringTurn (G : Fin 6 → ℤ) (g g' : ℤ) : ℤ :=
  if g' = g + 1 then 1 - ((Finset.univ.filter fun k => G (k - 1) ≠ G k).card / 2 : ℕ) else 0

/-- The Euler characteristic from the ring of heights. -/
theorem oddStepEuler_eq_ringEuler {p : ℤ × ℤ} {g f g' f' : ℤ × ℤ →₀ ℤ}
    (hg : ∀ k, g' (hexNeighbour p k) = g (hexNeighbour p k))
    (hf : ∀ k, f' (hexNeighbour p k) = f (hexNeighbour p k)) :
    oddStepEuler p g f g' f' = ringEuler (fun k => g (hexNeighbour p k))
      (fun k => f (hexNeighbour p k)) (g p) (f p) (g' p) (f' p) := by
  simp only [oddStepEuler, ringEuler, IsOddBetween, IsOddBorder, hg, hf]
  congr

/-- A common shift of the heights of the surface and an even one of the others. -/
theorem ringEuler_add (G F : Fin 6 → ℤ) (g f g' f' c d : ℤ) :
    ringEuler (fun k => G k + c) (fun k => F k + 2 * d) (g + c) (f + 2 * d) (g' + c) (f' + 2 * d) =
      ringEuler G F g f g' f' := by
  have h : ∀ u v u' v', IsOddBorder (u + c) (v + 2 * d) (u' + c) (v' + 2 * d) ↔
      IsOddBorder u v u' v' := fun u v u' v' => by
    simp [IsOddBorder, Int.odd_add]
  simp only [ringEuler, h]

/-- A common shift of the heights. -/
theorem ringTurn_add (G : Fin 6 → ℤ) (g g' c : ℤ) :
    ringTurn (fun k => G k + c) (g + c) (g' + c) = ringTurn G g g' := by
  have h : g' + c = g + c + 1 ↔ g' = g + 1 := by omega
  simp only [ringTurn, h, ne_eq, add_left_inj]

end Brick

end GlFoam
