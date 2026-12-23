/-
The bimodule category of a monoidal functor.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.Graph
import Canon.Published2.FiniteTwist

/-!
# The graph of a monoidal functor

A monoidal functor `F : D ⥤ C` makes `C` a bimodule category from `D` to `C`.  The proof builds it
by hand, the library as the twist of the identity bimodule category of `C`.

## Main results

* `Published2.Links.FunctorGraph.graphBimod_eq`: for a right exact linear monoidal functor between
  finite tensor categories both are the same finite bimodule category.
* `Published2.Links.FunctorGraph.structure_eq`: the same for the two actions and the isomorphisms
  between them, for every monoidal functor.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.FunctorGraph

/-- **The graph of a tensor functor**: the finite bimodule category of the proof
(`FusionFieldTheory.graphBimod`) is the official one (`Published2.FiniteTwist.graph`). -/
theorem graphBimod_eq {k : Type w} [Field k] {D C : FinTensorCat.{w, v, u} k}
    (F : D.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F) :
    FusionFieldTheory.graphBimod F hF = Published2.FiniteTwist.graph F hF :=
  rfl

/-- The two actions of a bimodule category and the isomorphisms between them. -/
def bimoduleStructure (C D M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
    [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [BimoduleCategory C D M] : BimoduleStructure C D M where
  middle := BimoduleCategory.middleAssocIso
  middle_hom_naturality := BimoduleCategory.middleAssocIso_hom_naturality
  pentagon_left := BimoduleCategory.pentagon_left
  pentagon_right := BimoduleCategory.pentagon_right

/-- **The graph of a monoidal functor** `F : D ⥤ C`: the bimodule category of the proof
(`FusionFieldTheory.GraphBimodule`) is the official twist by `F` of the bimodule category `C`. -/
theorem structure_eq {D C : Type u} [Category.{v} D] [MonoidalCategory D] [Category.{v} C]
    [MonoidalCategory C] (F : D ⥤ C) [F.Monoidal] :
    bimoduleStructure D C (FusionFieldTheory.GraphBimodule F) =
      Published2.BimoduleTwist.twistLeft F (bimoduleStructure C C C) :=
  rfl

end Published2.Links.FunctorGraph
