/-
The identity 2-morphism of the label of a 1-morphism, in the proofs and officially.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.Whiskers

/-!
# The identity 2-morphism of a label

In a presented space each 1-morphism `f` is labelled by a central algebra.  The proofs compose with
the 2-morphism `BraidedDualizability.LevelOne.regularTwo` of this label.  It is the official
identity 2-morphism of the central algebra, the algebra as a centered bimodule category over itself,
and it labels the identity of `f`.

## Main results

* `Published2.Links.RegularTwo.eq_regularTwo_iff`: the 2-morphism is the official one.
* `Published2.Links.RegularTwo.twoMor_regularTwo`: it labels the identity.
-/

noncomputable section

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability BraidedDualizability.LevelOne BraidedDualizability.Reading

namespace Published2.Links.RegularTwo

universe v u w w' u'

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison P.complete B)
  {i j : (oneLabels P).Bicat C₀} (f : i ⟶ j)

/-- **The identity 2-morphism of a label.**  A 2-morphism from the label of `f` to itself is the
one of the proofs exactly when its centered bimodule category is the official identity 2-morphism of
the central algebra that labels `f`. -/
theorem eq_regularTwo_iff
    (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f)) :
    M = regularTwo P C₀ f ↔ M.1 = CenteredBimod.regular ((oneLabels P).label C₀ f).1 :=
  Subtype.ext_iff

/-- The 2-morphism of the proofs labels the identity of `f`. -/
theorem twoMor_regularTwo : twoMor P C₀ (regularTwo P C₀ f) = 𝟙 f := twoMor_regular P

end Published2.Links.RegularTwo
