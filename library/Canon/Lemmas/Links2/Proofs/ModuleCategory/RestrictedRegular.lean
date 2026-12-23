/-
The regular bimodule category restricted to the product of two objects as an official twist.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Cover
import Canon.Lemmas.Links2.Proofs.ModuleCategory.BimoduleTwist

/-!
# The restricted regular bimodule category

In a presentation of the Morita theory of braided tensor categories the 1-morphism
`BraidedDualizability.TwoCells.restrictedRegular` goes from the product of two objects to a central
algebra `D`.  It is labelled by the category `D` with its two actions on itself, the left one
restricted along the functor from the product to `D`: the official twist
`Published2.BimoduleTwist.twistLeft` of the identity bimodule category of `D`
(`bimoduleStructure_restrictedRegular`).
-/

universe u v w w' u'

open CategoryTheory PrTensor HigherCat BraidedDualizability BraidedDualizability.TwoCells
open BraidedDualizability.Reading

namespace Published2.Links.BimoduleTwist

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {X Y : S.Obj} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison (isComplete_oneHom P X Y) B} {W : BrTensCat k}
  (π : BrTensCat.Product X.1 Y.1.bop W) (hS : S.IsBrFus) {D : (twoLabels P X Y).Bicat C₀}
  (e : PairExtension π D.val.1.functor)

/-- **The label of the restricted regular bimodule category is the official twist of the identity
bimodule category of `D` by the functor from the product to `D`.** -/
theorem bimoduleStructure_restrictedRegular :
    bimoduleStructure ((twoLabels P X Y).label C₀ (restrictedRegular π hS e)).1.toBimodCatB =
      Published2.BimoduleTwist.twistLeft (underlying e)
        (bimoduleStructure (BimodCatB.regular D.val.1.toTensCat)) :=
  bimoduleStructure_restrictLeft (underlying e) e.isCocontinuousLinear _

end Published2.Links.BimoduleTwist
