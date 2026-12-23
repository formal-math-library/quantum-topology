/-
Existence of a function on oriented link diagrams that satisfies the relations of the HOMFLY-PT
polynomial.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentInvariance
import Canon.LinkPoly.Homfly

/-!
# Existence of the HOMFLY-PT polynomial of planar codes

For a unit `a` and elements `z`, `δ` of a commutative ring with `z δ = a - a⁻¹`, the value
`LinkPoly.Descent.homflyValue a z δ` of an oriented diagram, computed by switching crossings
towards a descending diagram and evaluating the smoothed diagrams by the same rule, satisfies the
relations `LinkPoly.IsHomflyPT a z`: it is invariant under relabellings and under the oriented
Reidemeister moves of planar codes, it is `1` on the round circle, and it satisfies the skein
relation.  The three properties are proved in `Canon.Lemmas.LinkPoly.DescentInvariance`.

## Main statements

* `LinkPoly.Descent.isHomflyPT_homflyValue`: the value satisfies the HOMFLY-PT relations.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open _root_.LinkPoly

variable {R : Type*} [CommRing R]

/-- The value computed by switching crossings towards a descending diagram satisfies the
relations of the HOMFLY-PT polynomial. -/
theorem Descent.isHomflyPT_homflyValue (a : Rˣ) (z δ : R)
    (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) : IsHomflyPT a z (Descent.homflyValue a z δ) :=
  ⟨fun X Y _ _ h => h.elim
      (fun h => Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar (Or.inl h))
      fun ⟨τ, h⟩ => h.elim
        (fun h => Descent.homflyValue_eq_of_move hδ X Y X.1.isPlanar Y.1.isPlanar
          (Or.inr ⟨τ, h.1⟩))
        fun h => (Descent.homflyValue_eq_of_move hδ Y X Y.1.isPlanar X.1.isPlanar
          (Or.inr ⟨τ, h.1⟩)).symm,
    Descent.homflyValue_unknot,
    fun Dp Dm D0 _ h => Descent.homflyValue_skein hδ Dp Dm D0 Dp.1.isPlanar h⟩

end FurtherProofs.RationalSurgery.LinkPoly
