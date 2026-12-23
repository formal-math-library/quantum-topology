import Canon.Lemmas.FoundationalLemmas.OverAlgebra.AlgebraSection
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.EndomorphismWords

/-!
# A monoid as an algebra in the words with operations on it

* `FoundationalLemmas.OverAlgebra.monoidSection`: for a monoid `G`, ordered products are an inert
  section of the words of `BM^⊗` with operations on `G`.
* `FoundationalLemmas.OverAlgebra.monoidAlgebra`: `G` as an algebra in an algebra colour.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable (G : Type) [Monoid G]

/-- A monoid is an inert section of the words with operations on it. -/
theorem monoidSection : InertSection (EndWord.forget G) (EndWord.multiplication G) :=
  ⟨EndWord.multiplication_forget G, fun _ _ f hf =>
    EndWord.existsUnique_of_inert _ hf (EndWord.multiplication_inert G f hf)⟩

/-- The words with operations on a type over `BM^⊗`, on nerves. -/
abbrev endOver (V : Type) : SSet.uliftFunctor.{u}.obj (nerve (EndWord V)) ⟶ bmNerve.{u} :=
  overBM (EndWord.forget V)

/-- A monoid as an algebra in an algebra colour. -/
def monoidAlgebra (c : Fin 2) : (bmSideAlgebras (endOver.{u} G) c : SSet.{u}) _⦋0⦌ :=
  algebraOfSection (monoidSection G) c

/-- The one module letter. -/
abbrev moduleRM : RM := ⟨1, fun _ => .m⟩

end FoundationalLemmas.OverAlgebra

end
