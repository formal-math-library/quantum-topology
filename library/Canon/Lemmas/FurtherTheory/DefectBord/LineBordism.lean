/-
Morphisms of the undecorated category of dimension one.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.FurtherTheory.DefectBord.PlainLine

/-!
# The category of stratified one-manifolds

* `DefectTQFT.FurtherTheory.lineHomEquiv`: the morphisms of the plain line are the stratified
  one-manifolds with parametrised boundary, up to isomorphism relative to the boundary.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT.FurtherTheory

variable {M N : DefectObj plainLine}

/-- Morphisms are stratified one-manifolds with parametrised boundary up to isomorphism relative
to the boundary. -/
def lineHomEquiv (M N : DefectObj plainLine) :
    Quot (fun W V : {W : Prebordism M N // IsLineBordism W} => W.1.IsoRelEnds V.1) ≃ (M ⟶ N) where
  toFun := Quot.lift (fun W => W.2.toBordism.toHom) fun _ _ h =>
    DefectBordism.toHom_eq_of_isoRelEnds h
  invFun := Quotient.lift (fun W => Quot.mk _ ⟨W.toPrebordism, isLineBordism_toPrebordism W⟩)
    fun _ _ h => Quot.sound (DefectBordism.equivalent_iff_isoRelEnds.1 h)
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl

end DefectTQFT.FurtherTheory

end
