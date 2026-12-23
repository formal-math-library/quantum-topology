/-
Ind-completion of equivalences of centered bimodule categories and of central algebras.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.BimoduleFunctor
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCenteredComposite
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.IndCompact

/-!
# Ind-completion of equivalences

* `HigherFusion.CenteredBimodC.AreEquivalent.ind`: equivalent 2-morphisms of `Alg₂(Cat_k)` have
  equivalent ind-completions.
* `HigherFusion.CentralAlgC.AreEquivalent.ind`: so have equivalent 1-morphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat IndDiagram

namespace HigherFusion

variable {k : Type u} [Field k] {A B : BrTensorCatC k} {C D : CentralAlgC A B}

/-- The ind-completion of a centered bimodule functor. -/
noncomputable def CenteredBimodC.IsCentered.ind {M N : CenteredBimodC C D}
    {F : M.toBimodCatC ⟶ N.toBimodCatC} (hF : CenteredBimodC.IsCentered F) : M.ind ⟶ N.ind where
  toHom :=
    { toBimoduleFunctor := bimoduleFunctor F
      preservesColimits := (isCocontinuousLinear_map F.isRightExactLinear).2.2 }
  centering_comm _ _ := hom_ext fun _ => congrArg Point.mk (hF _ _)

/-- Centered bimodule functors are isomorphic as soon as their bimodule functors are. -/
def centeredIsoMk {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} {F G : M ⟶ N}
    (i : F.toHom.toBimoduleFunctor ≅ G.toHom.toBimoduleFunctor) : F ≅ G :=
  ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩

/-- Two centered bimodule functors whose composite is isomorphic to the identity have
ind-completions with this property. -/
noncomputable def CenteredBimodC.IsCentered.indCompIso {M N : CenteredBimodC C D}
    {F : M.toBimodCatC ⟶ N.toBimodCatC} (hF : CenteredBimodC.IsCentered F)
    {G : N.toBimodCatC ⟶ M.toBimodCatC} (hG : CenteredBimodC.IsCentered G)
    (e : CategoryStruct.comp F G ≅ 𝟙 M.toBimodCatC) : hF.ind ≫ hG.ind ≅ 𝟙 M.ind :=
  centeredIsoMk (bimoduleFunctorCompIso (F := F) (G := G) e)

/-- Equivalent 2-morphisms have equivalent ind-completions. -/
theorem CenteredBimodC.AreEquivalent.ind {M N : CenteredBimodC C D}
    (h : CenteredBimodC.AreEquivalent M N) : Nonempty (Bicategory.Equivalence M.ind N.ind) := by
  obtain ⟨F, G, ⟨hF, hG⟩, ⟨e⟩, ⟨e'⟩⟩ := h
  exact ⟨.mkOfAdjointifyCounit (hF.indCompIso hG e).symm (hG.indCompIso hF e')⟩

open IsInvertibleBraidedCategory in
/-- Equivalent 1-morphisms have equivalent ind-completions. -/
theorem CentralAlgC.AreEquivalent.ind (h : CentralAlgC.AreEquivalent C D) :
    AreEquivalentOne C.ind D.ind := by
  obtain ⟨M, N, P, Q, ⟨c⟩, hP, ⟨d⟩, hQ⟩ := h
  exact ⟨M.ind, N.ind, P.ind, Q.ind, ⟨M.isTwo_ind, N.isTwo_ind, P.isTwo_ind, Q.isTwo_ind⟩,
    ⟨c.ind⟩, hP.ind, ⟨d.ind⟩, hQ.ind⟩

end HigherFusion
