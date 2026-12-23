import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace

/-!
# Partial traces of finite-dimensional representations

A pivotal element of a Hopf algebra gives the category of finite-dimensional representations a
pivotal structure, `Hopf.FDRep.pivotalCategory`, and `Hopf.FDRep.partialTrace` closes the second
factor of an endomorphism of `M ⊗ W` with it. It is the partial trace `TensorCat.partialTracePlus`
of a monoidal category with duals, for the isomorphism to the double dual of this pivotal structure.
-/

namespace Published.Links.FDRepPartialTrace

open CategoryTheory MonoidalCategory

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- The isomorphism from the identity functor to the double dual functor that belongs to a pivotal
element, with the components `Hopf.FDRep.pivotalIso`. -/
noncomputable def pivotalNatIso (hg : Hopf.IsPivotalElem k g) :
    𝟭 (Hopf.FDRep k A) ≅ doubleDualFunctor (Hopf.FDRep k A) :=
  letI := Hopf.FDRep.pivotalCategory hg
  PivotalCategoryB.pivotalNatIso

/-- The components of the isomorphism to the double dual. -/
theorem pivotalNatIso_app (hg : Hopf.IsPivotalElem k g) (M : Hopf.FDRep k A) :
    (pivotalNatIso hg).app M = Hopf.FDRep.pivotalIso hg M := rfl

/-- **The partial trace of representations is the partial trace of the category**: for every
endomorphism of a tensor product of finite-dimensional representations, `Hopf.FDRep.partialTrace`
of a pivotal element is `TensorCat.partialTracePlus` of its pivotal structure. -/
theorem partialTrace_eq (hg : Hopf.IsPivotalElem k g) {M W : Hopf.FDRep k A}
    (f : M ⊗ W ⟶ M ⊗ W) :
    Hopf.FDRep.partialTrace hg f = TensorCat.partialTracePlus (pivotalNatIso hg) f := by
  rw [Hopf.FDRep.partialTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

end Published.Links.FDRepPartialTrace
