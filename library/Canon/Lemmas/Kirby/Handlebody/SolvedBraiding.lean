/-
The exchange of two punctured tori, by structure maps of a Hopf algebra.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.SolvedBraiding
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon
import Canon.Lemmas.StatementNotions.RelativeCobordism.FrontBoundary

/-!
# The exchange of two punctured tori

The solid torus is a Hopf algebra among 4-dimensional 2-handlebodies, so its product, its coproduct
and its antipode determine the crossing of two solid tori.  Their front boundaries determine the
exchange of two punctured tori.

## Main results

* `Supplements.braiding_handles`: the crossing of two solid tori.
* `Supplements.eq_hopfBraiding_of_isCobordismBraiding`: the exchange of two punctured tori.
-/

open CategoryTheory MonoidalCategory FurtherTheory Kirby StatementNotions
open Kirby.HandlebodyCat (antipodeHandle comulHandle handleHopf mulHandle one)
open StatementNotions.RelativeCobordismCat (of)

namespace Supplements

/-- **The crossing of two solid tori**, by the product, the coproduct and the antipode. -/
theorem braiding_handles :
    (β_ one one).hom = hopfBraiding mulHandle comulHandle antipodeHandle :=
  let := handleHopf
  braiding_eq_hopfBraiding

variable {X Y Z : HandlebodyCat}

/-- Front boundaries of inverse associators are inverse associators. -/
theorem of_associator_inv (X Y Z : HandlebodyCat) :
    IsFrontBoundary.Of (α_ X Y Z).inv (α_ (of X.genus) (of Y.genus) (of Z.genus)).inv :=
  IsFrontBoundary.of_eqToHom
    (congrArg HandlebodyCat.mk (Nat.add_assoc X.genus Y.genus Z.genus)).symm

/-- Front boundaries of composites as in the formula for the braiding. -/
theorem of_hopfBraiding {mul : X ⊗ X ⟶ X} {comul : X ⟶ X ⊗ X} {antipode : X ⟶ X}
    {m : of X.genus ⊗ of X.genus ⟶ of X.genus} {d : of X.genus ⟶ of X.genus ⊗ of X.genus}
    {s : of X.genus ⟶ of X.genus} (hm : IsFrontBoundary.Of mul m) (hd : IsFrontBoundary.Of comul d)
    (hs : IsFrontBoundary.Of antipode s) :
    IsFrontBoundary.Of (hopfBraiding mul comul antipode) (hopfBraiding m d s) :=
  (hd.tensor hd).comp <| (IsFrontBoundary.of_associator X X (X ⊗ X)).comp <|
    ((of_associator_inv X X X).whiskerLeft X).comp <|
      (hs.tensor ((hm.comp hd).tensor hs)).comp <|
        ((IsFrontBoundary.of_associator X X X).whiskerLeft X).comp <|
          (of_associator_inv X X (X ⊗ X)).comp (hm.tensor hm)

/-- **The exchange of two punctured tori**, by the front boundaries of the product, the coproduct
and the antipode of the solid torus. -/
theorem eq_hopfBraiding_of_isCobordismBraiding {c : of 1 ⊗ of 1 ⟶ of 1 ⊗ of 1}
    (hc : IsCobordismBraiding 1 1 c) {m : of 1 ⊗ of 1 ⟶ of 1}
    (hm : IsFrontBoundary.Of mulHandle m) {d : of 1 ⟶ of 1 ⊗ of 1}
    (hd : IsFrontBoundary.Of comulHandle d) {s : of 1 ⟶ of 1}
    (hs : IsFrontBoundary.Of antipodeHandle s) : c = hopfBraiding m d s := by
  obtain ⟨c', h, h'⟩ := IsFrontBoundary.exists_of_braiding one one
  rw [IsFrontBoundary.isCobordismBraiding_unique hc h']
  exact h.unique (braiding_handles ▸ of_hopfBraiding hm hd hs)

end Supplements
