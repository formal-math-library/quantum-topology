import Canon.HigherFusion.Ribbon.Functors
import Canon.Lemmas.HigherCat.HomotopyClassComponents
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherFusion.Ribbon.DiscreteExtension

/-!
# Categories described by tangles are equivalent

Two ribbon structures that oriented framed tangles describe are equivalent, and the equivalence
takes the framed point of the one description to that of the other.

## Main result

* `HigherFusion.RotatedPictureExtension.TangleModel.exists_equivalence`
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace HigherFusion.RotatedPictureExtension.TangleModel

/-- **The category of tangles with its framed point is unique**: between any two categories that
oriented framed tangles describe there is a ribbon functor that is a weak equivalence at every cell
and takes the positively oriented framed point to the positively oriented framed point. -/
theorem exists_equivalence {C D : RotatedPictureExtension} (e : C.TangleModel)
    (e' : D.TangleModel) : ∃ F : (C.functors D) _⦋0⦌,
      (∀ J, IsWeakEquivalence (coherentNat.component F J)) ∧
        SSet.π₀.mk ((C.evalFunctors D e.point).app _ F) = SSet.π₀.mk e'.point := by
  obtain ⟨F, hF, h⟩ := coherentNat.exists_isWeakEquivalence_component e.toDiagram e'.toDiagram
    e.isDescription.1 e'.isDescription.1 D.kanComplex
  refine ⟨F, hF, (congrArg SSet.π₀.mk (component_app_vertex F _ e.point).symm).trans ?_⟩
  have h' := coherentNat.homotopyClass_component_eq h (op (PictureCell.mk pointCell))
  rw [FusionFieldTheory.component_precomp, coherentNat.component_ofNatTrans] at h'
  exact HigherBord.π₀_mk_app_eq_of_mk_eq h' OrientedTang.onCells.point

end HigherFusion.RotatedPictureExtension.TangleModel
