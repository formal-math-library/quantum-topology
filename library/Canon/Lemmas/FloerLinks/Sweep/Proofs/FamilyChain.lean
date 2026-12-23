/-
Carried steps along one family of links.
-/
import Canon.Lemmas.FloerLinks.Sweep.Proofs.WindowChain
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy

/-!
# Carried steps along one family

If the pieces of a family of links between consecutive parameters are carried steps, then so is
the whole piece from the first parameter to the last.

## Main results

* `FloerLinks.Sweep.IsCarriedIsotopy.alongTo_trans`: two pieces.
* `FloerLinks.Sweep.IsCarriedIsotopy.of_segments`: finitely many pieces.
-/

noncomputable section

open GlFoam FoamCat Knot
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Q : V → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {α P : Type*}

/-- **Two pieces of a family.** -/
theorem IsCarriedIsotopy.alongTo_trans (hQ : Link.IsLinkFamily Q) {x y z : V}
    {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {hx : Q x = L} {hy : Q y = L'}
    {hz : Q z = L''} {a : SameLink.Drawing L} {b : SameLink.Drawing L'} {c : SameLink.Drawing L''}
    {m : α → Fin a.diagram.numCrossings} {m' : α → Fin b.diagram.numCrossings}
    {m'' : α → Fin c.diagram.numCrossings} {π : P → a.diagram.Piece} {π' : P → b.diagram.Piece}
    {π'' : P → c.diagram.Piece}
    (h : IsCarriedIsotopy N k a b m m' π π' (Link.Isotopy.alongTo hQ hx hy))
    (h' : IsCarriedIsotopy N k b c m' m'' π' π'' (Link.Isotopy.alongTo hQ hy hz)) :
    IsCarriedIsotopy N k a c m m'' π π'' (Link.Isotopy.alongTo hQ hx hz) := by
  subst hx hy hz
  exact (h.trans h').of_isIsotopic (Link.Isotopy.isIsotopic_along_trans hQ x y z)

/-- **Finitely many pieces.**  If every piece between consecutive parameters is a carried step,
then so is the piece from the first parameter to the last. -/
theorem IsCarriedIsotopy.of_segments (hQ : Link.IsLinkFamily Q) (τ : ℕ → V)
    (a : ∀ j, SameLink.Drawing (Q (τ j))) (m : ∀ j, α → Fin (a j).diagram.numCrossings)
    (π : ∀ j, P → (a j).diagram.Piece) (l : ℕ)
    (h : ∀ j ≤ l, IsCarriedIsotopy N k (a j) (a (j + 1)) (m j) (m (j + 1)) (π j) (π (j + 1))
      (Link.Isotopy.alongTo hQ rfl rfl)) :
    IsCarriedIsotopy N k (a 0) (a (l + 1)) (m 0) (m (l + 1)) (π 0) (π (l + 1))
      (Link.Isotopy.alongTo hQ rfl rfl) := by
  induction l with
  | zero => exact h 0 le_rfl
  | succ l ih => exact (ih fun j hj => h j (hj.trans l.le_succ)).alongTo_trans hQ (h (l + 1) le_rfl)

end FloerLinks.Sweep
