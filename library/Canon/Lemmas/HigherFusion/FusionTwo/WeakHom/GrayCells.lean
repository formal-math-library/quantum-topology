import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.EndTensor

/-!
# The structural 2-morphisms of a linear Gray category
-/

universe w u

open CategoryTheory Bicategory HigherFusion
open FurtherNotions.CentralEnd AdditionalLemmas.EndUnit FurtherProofs.MultifusionClassification

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) (i : ι)

/-- The pentagonators of a linear Gray category are equalities. -/
theorem exists_pentagonator (a b c d : D.hom i i) :
    ∃ e, ((D.monoidalBicategory i).pentagonator.app a b c d).hom = eqToHom e := by
  have h : ∃ e, ((D.strictTensor i).monoidalCompanions.pentagonIso a b c d).inv = eqToHom e :=
    exists_comparison_inv
      (exists_iso_comp (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
        (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)))
      (exists_iso_comp ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (by rfl)
  exact exists_inv_eqToHom (i := ((D.strictTensor i).monoidalCompanions.pentagonIso a b c d).symm) h

/-- The middle 2-unitors of a linear Gray category are equalities. -/
theorem exists_middleApp (a b : D.hom i i) :
    ∃ e, ((D.monoidalBicategory i).twoUnitors.middleApp a b).hom = eqToHom e := by
  have h : ∃ e, ((D.strictTensor i).monoidalCompanions.middleTriangleIso a b).inv = eqToHom e :=
    exists_comparison_inv
      (exists_iso_comp ⟨rfl, rfl⟩ (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
      (exists_iso_tensor D i ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (by rfl)
  exact exists_inv_eqToHom
    (i := ((D.strictTensor i).monoidalCompanions.middleTriangleIso a b).symm) h

/-- The middle 2-unitors, with the right unitor inverted, are equalities. -/
theorem exists_μFig (a b : D.hom i i) :
    ∃ e, ((D.monoidalBicategory i).twoUnitors.μFig a b).hom = eqToHom e :=
  exists_comp_eqToHom (exists_whiskerLeft_eqToHom _ (exists_middleApp D i a b))
    (exists_comp_eqToHom (exists_inv_eqToHom (exists_mapComp D i _ _ _ _ (Or.inr rfl)))
      (exists_comp_eqToHom (exists_tensor_eqToHom D i (exists_cancelIso rfl)
        (exists_unitors D i (𝟙 b)).2) (D.exists_mapId_eq i _)))

instance isGray : (D.monoidalBicategory i).IsGray where
  exists_tensorIdIso _ _ := D.exists_mapId_eq i _
  exists_tensorator _ _ _ _ h := exists_inv_eqToHom (exists_mapComp D i _ _ _ _ h)
  exists_assocNat _ _ _ := exists_equalityCell _ _ _
  exists_lNat _ := exists_equalityCell _ _ _
  exists_rNat _ := exists_equalityCell _ _ _
  exists_rCounitIso _ := exists_cancelIso rfl
  exists_pentagonator := exists_pentagonator D i
  exists_μFig := exists_μFig D i
  arr_assocApp a b c := arr_eqToHom (D.tensor_assoc a b c)
  arr_lApp a := arr_eqToHom (D.unit_tensor a)
  arr_rApp a := arr_eqToHom (D.tensor_unit a)
  arr_rInvApp a := arr_eqToHom (D.tensor_unit a).symm

end HigherFusion.LinearGrayCat
