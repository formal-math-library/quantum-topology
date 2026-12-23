import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.CentreTranslation
import Canon.Lemmas.Links2.Proofs.TensorCat.Bimodule
import Canon.Lemmas.TensorCat.LineatorExt
import Canon.Published2.ModuleCategory.CentreTranslation

/-!
# Translations by central objects

An object `W` of the Drinfeld centre of a tensor category `C` acts on the bimodule categories over
`C`. The proofs about invertible bimodule categories make `m ↦ W ⊙ₗ m` a functor of module
categories by `BraidedDualizability.Objects.centreLeftLinear`, and a functor of bimodule categories
by `BraidedDualizability.Objects.centreFunctor`. Both are the official ones.
-/

open CategoryTheory

namespace Published2.Links.CentreTranslation

universe w v u

/-- The module structure that the proofs put on the functor `m ↦ W ⊙ₗ m` is the official one, for
every bimodule category between tensor categories. -/
theorem centreLeftLinear_eq {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
    (M : Canon.TensorCatBimodule C D) (W : Canon.DrinfeldCenter C.carrier) :
    BraidedDualizability.Objects.centreLeftLinear M W =
      Published2.CentreTranslation.moduleStructure M.carrier W :=
  _root_.TensorCat.leftLinear_ext _ _ fun _ _ => Category.assoc _ _ _

/-- The functor of bimodule categories that the proofs assign to an object `W` of the Drinfeld
centre is the official one, over every field: the same functor `m ↦ W ⊙ₗ m` with the same
isomorphisms for the two actions. -/
theorem centreFunctor_eq {k : Type w} [Field k] {C D : Canon.TensorCat.{w, v, u} k}
    (M : Canon.TensorCatBimodule C D) (W : Canon.DrinfeldCenter C.carrier) :
    letI := (TensorCat.bimoduleCategoryEquiv k C.carrier D.carrier M.carrier M.bimodule).1
    let F := BraidedDualizability.Objects.centreFunctor M W
    let F' := Published2.CentreTranslation.bimoduleFunctor (k := k) D.carrier M.carrier W
      (_root_.TensorCat.isRightExactLinear_iff_other.2 F.rightExactLinear)
    F.toFunctor = F'.toFunctor ∧ F.leftLinear = F'.leftLinear ∧ F.rightLinear = F'.rightLinear :=
  ⟨rfl, centreLeftLinear_eq M W, rfl⟩

end Published2.Links.CentreTranslation
