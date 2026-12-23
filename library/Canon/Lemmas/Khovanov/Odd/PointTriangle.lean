/-
Odd homology and the third Reidemeister move.
-/
import Canon.Lemmas.Diagram.LensFlip
import Canon.Lemmas.Diagram.LensMove
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.Odd.PointAssembly
import Canon.Lemmas.Khovanov.Odd.PointLens
import Canon.Lemmas.Khovanov.Odd.PointMoves

/-!
# The odd cube and a strand moved across a crossing

If `Y` is `X` with a strand moved across a crossing, there is a third code `B` that is `X` with
a bigon added and in which four crossings form a lens whose smoothing is `Y`.  So the second move
and the cancellations of a lens give the third move.

## Main results

* `KhovanovOdd.IsPointRelated.trans`: composition through a code whose choices do not matter.
* `KhovanovOdd.isPointRelated_triangle`: the third move.
-/

namespace KhovanovOdd

open Diagram KhovanovB

universe u

variable {R : Type u} [CommRing R] {X Y Z : Σ D : PD, D.Orientation}

/-- Being related composes through a code whose choices do not matter. -/
theorem IsPointRelated.trans (h : IsPointRelated R X Y) (hY : SamePointHomology R Y Y)
    (h' : IsPointRelated R Y Z) : IsPointRelated R X Z := by
  obtain ⟨kX, tX, εX, hX, k, t, ε, hε, uX, u, e⟩ := h
  obtain ⟨k', t', ε', hε', kZ, tZ, εZ, hZ, u', uZ, e'⟩ := h'
  refine ⟨kX, tX, εX, hX, kZ, tZ, εZ, hZ, uX, uZ, fun i j => ?_⟩
  obtain ⟨e₁⟩ := e i j
  obtain ⟨e₂⟩ := hY k t ε hε k' t' ε' hε' u u' i j
  obtain ⟨e₃⟩ := e' i j
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- **The third Reidemeister move.** -/
theorem isPointRelated_triangle {tm tb mb : Bool}
    (hsign : ∀ (D : PD) (k : D.Crossing → ZMod 4), (∀ c, D.isOver (c, k c) = false) →
      ∃ ty ε, IsPointSign D k ty ε)
    (hrefl : ∀ A : Σ D : PD, D.Orientation, SamePointHomology R A A)
    (h : PD.FlipsOrientedTriangle tm tb mb X Y) : IsPointRelated R X Y := by
  obtain ⟨B, ⟨parallel, firstPositive⟩, mirror, a, hpq, hXB, hlens, hiso⟩ := h.exists_isLensAt
  have hXY : PD.IsOrientedMove (.inr (.inr (tm, tb, mb))) X Y := h
  have hB := card_filter_sign_of_orientedBigon hXB
  have hp : (Finset.univ.filter fun c => B.1.sign B.2 c = 1).card =
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card + 1 := by
    rw [hB.1, PD.card_filter_sign_eq_of_isOrientedMove_triangle hXY 1]
  have hn : (Finset.univ.filter fun c => B.1.sign B.2 c = -1).card =
      (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card + 1 := by
    rw [hB.2, PD.card_filter_sign_eq_of_isOrientedMove_triangle hXY (-1)]
  obtain ⟨k, hk⟩ := exists_underArrows B.1
  obtain ⟨ty, ε, hε⟩ := hsign B.1 k hk
  exact (isPointRelated_of_orientedBigon R hXB hε hk).symm.trans (hrefl B)
    (isPointRelated_lens R hlens hpq hiso hp hn hε hk)

end KhovanovOdd
