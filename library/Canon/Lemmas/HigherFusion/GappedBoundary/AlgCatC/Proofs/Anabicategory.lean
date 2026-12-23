/-
The 1-morphisms of the Morita 3-category of finitely cocomplete categories and the isomorphism
classes of 2-morphisms as an anabicategory.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.Anabicategory
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.InducedClass
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Proofs.CompositeExistence

/-!
# The homotopy 2-category of `Alg₁(Cat_k)`

* `HigherFusion.BimodCatC.anabicategory k`: the tensor categories, the bimodule categories and the
  isomorphism classes of bimodule functors, with the relative Deligne–Kelly products as composites.
-/

open CategoryTheory TensorCat

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

universe w

noncomputable section

namespace HigherFusion.BimodCatC

open Composite

/-- **The homotopy 2-category of `Alg₁(Cat_k)`**: tensor categories, bimodule categories and
isomorphism classes of bimodule functors. Composites are presented by their universal property. -/
def anabicategory (k : Type w) [Field k] : Anabicategory (TensorCatC k) where
  Hom A B := HomotopyOneCategory (BimodCatC k A B)
  Composite f g h := Composite f.as g.as h.as
  exists_composite f g := (exists_composite f.as g.as).imp' .mk fun _ h => h
  map c c' φ ψ := c.induced c' φ ψ
  map_id c := c.induced_id
  map_comp c c' c'' φ ψ φ' ψ' := induced_comp c c' c'' φ ψ φ' ψ'
  one A := ⟨regular A⟩
  leftUnit f := Composite.rightUnit f.as
  rightUnit f := Composite.leftUnit f.as
  map_leftUnit {_ _ f f'} φ := by
    obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
    exact IsInduced.induced_eq (isInducedFunctor_ofRightAction f.as.rightAction_bilinear
      f'.as.rightAction_bilinear F)
  map_rightUnit {_ _ f f'} φ := by
    obtain ⟨F, rfl⟩ := Quotient.exists_rep φ
    exact IsInduced.induced_eq (isInducedFunctor_ofLeftAction f.as.leftAction_bilinear
      f'.as.leftAction_bilinear F)
  assoc p q r s := (associator r s p q).symm
  assoc_naturality p q r s p' q' r' s' φ ψ χ :=
    (Iso.comp_inv_eq (associator r' s' p' q')).2 (((Iso.eq_inv_comp (associator r s p q)).2
      (induced_comp_associator r s p q r' s' p' q' φ ψ χ).symm).trans (Category.assoc _ _ _).symm)
  assoc_unit q s := by
    refine ((Iso.hom_comp_eq_id (associator _ s _ q)).1 ?_).symm
    rw [associator_hom_unit, induced_comp]
    exact (congrArg₂ (s.induced s) (Category.id_comp _) (Category.id_comp _)).trans s.induced_id
  pentagon p q r px py pu ps pw po pv pt pz := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg Iso.inv (associator_pentagon p q r px py pu ps pw po pv pt pz)

end HigherFusion.BimodCatC

end
