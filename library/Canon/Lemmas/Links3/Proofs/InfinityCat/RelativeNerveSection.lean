import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Canon.Lemmas.Links3.Proofs.InfinityCat.NerveSection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RelativeNerve

/-!
# Sections as maps to the two relative nerves

A section over the nerve of a category is a map to the relative nerve of the proofs
(`Canon.RelativeNerve.sectionEquiv`) and a map to the official relative nerve
(`Published3.Links.NerveSection.sectionEquiv`). The two maps agree under the isomorphism of the
relative nerves.
-/

open CategoryTheory Opposite Simplicial

namespace Published3.Links.NerveSection

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F : I ⥤ SSet.{0}}

/-- The isomorphism of the relative nerves takes the one map of a section to the other. -/
theorem comparison_sectionEquiv (s : Canon.NerveSection p F) {m : SimplexCategoryᵒᵖ}
    (x : X.obj m) :
    (Export.RelativeNerve.comparison F).hom.app m
      ((Canon.RelativeNerve.sectionEquiv s).1.app m ⟨x⟩) = (sectionEquiv s).1.app m x := by
  let up : X ⟶ SSet.uliftFunctor.{0, 0}.obj X := { app := fun _ => ↾ULift.up }
  let σ := up ≫ (Canon.RelativeNerve.sectionEquiv s).1 ≫ (Export.RelativeNerve.comparison F).hom
  have hσ : σ ≫ Export.relativeNerve.proj F = p := rfl
  have h : σ = (sectionEquiv s).1 :=
    InfinityCat.Monadicity.hom_ext hσ (sectionEquiv s).2 fun k y => by
      rw [val_ofHom_sectionEquiv]
      have hy : X.map (Canon.RelativeNerve.initialSegment (Fin.last k.len)).op y = y :=
        X.map_id_apply _ y
      show (F.map (eqToHom rfl)).app _ (Export.RelativeNerve.faceValue
        (Canon.RelativeNerve.ofSectionApp s y) (𝟙 k)) = s.app y
      rw [eqToHom_refl, F.map_id]
      refine (Export.RelativeNerve.faceValue_initialSegment (F := F)
        (Canon.RelativeNerve.ofSectionApp s y) (Fin.last k.len)).trans ?_
      refine (Canon.RelativeNerve.transport_app s hy _ rfl).trans ?_
      simp
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

end Published3.Links.NerveSection
