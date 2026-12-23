/-
Preserved colimits and limits in nerves of categories.
-/
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.NerveColimit
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Preserved colimits and limits in nerves of categories

For functors `Φ : J ⥤ D` and `F : D ⥤ E` the nerve of `Φ` has a colimit cocone that the nerve of
`F` carries to a colimit cocone exactly when `Φ` has a colimit that `F` preserves.  Through
opposite categories the same holds of the limit cones of cosimplicial objects.

## Main results

* `InfinityCat.exists_preservedColimit_nerve_iff`
* `InfinityCat.exists_preservedLimit_nerve_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J D E : Type u} [Category.{0} J] [Category.{0} D] [Category.{0} E]

/-- In nerves of categories preserved colimit cocones are preserved colimits. -/
theorem exists_preservedColimit_nerve_iff (F : D ⥤ E) (Φ : J ⥤ D) :
    (∃ (h : nerve J ⊗ Δ[1] ⟶ nerve D) (x : (nerve D) _⦋0⦌), ι₀ ≫ h = nerveMap Φ ∧
        IsColimitCocone h x ∧ IsColimitCocone (h ≫ nerveMap F) ((nerveMap F).app _ x)) ↔
      ∃ c : Limits.Cocone Φ,
        Nonempty (Limits.IsColimit c) ∧ Nonempty (Limits.IsColimit (F.mapCocone c)) := by
  have key : ∀ c : Limits.Cocone Φ, IsColimitCocone (nerveCocone c ≫ nerveMap F)
      ((nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c.pt)) ↔
        Nonempty (Limits.IsColimit (F.mapCocone c)) := fun c => by
    have hv : (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c.pt) =
        nerveEquiv.symm (F.mapCocone c).pt := nerveEquiv.injective rfl
    exact (iff_of_eq (congrArg₂ IsColimitCocone (nerveCocone_comp_nerveMap c F) hv)).trans
      (isColimitCocone_nerveCocone_iff (F.mapCocone c))
  constructor
  · rintro ⟨h, x, h₀, hc, hF⟩
    obtain ⟨c, rfl, rfl⟩ := exists_nerveCocone_eq h x h₀ hc.1
    exact ⟨c, (isColimitCocone_nerveCocone_iff c).1 hc, (key c).1 hF⟩
  · rintro ⟨c, hc, hF⟩
    exact ⟨nerveCocone c, nerveEquiv.symm c.pt, ι₀_nerveCocone c,
      (isColimitCocone_nerveCocone_iff c).2 hc, (key c).2 hF⟩

/-- In nerves of categories preserved limit cones of cosimplicial objects are preserved limits. -/
theorem exists_preservedLimit_nerve_iff (F : D ⥤ E) (Φ : DeltaN.{u} 1 ⥤ D) :
    (∃ c : ConeOver (nerveMap Φ),
        IsLimitOfDiagram (nerveMap Φ) c ∧ MapsToLimit (nerveMap F) c) ↔
      ∃ c : Limits.Cone Φ,
        Nonempty (Limits.IsLimit c) ∧ Nonempty (Limits.IsLimit (F.mapCone c)) := by
  have hV : nerveMap Φ.op ≫ (SSet.nerveOppositeIso D).hom = opSimplicialObject (nerveMap Φ) := rfl
  have hF : nerveMap F.op ≫ (SSet.nerveOppositeIso E).hom =
      (SSet.nerveOppositeIso D).hom ≫ opFunctor.map (nerveMap F) := rfl
  have hF' : (SSet.nerveOppositeIso D).inv ≫ nerveMap F.op =
      opFunctor.map (nerveMap F) ≫ (SSet.nerveOppositeIso E).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hF]
  rw [exists_limitCone_iff_opposite]
  trans ∃ c : Limits.Cocone Φ.op,
    Nonempty (Limits.IsColimit c) ∧ Nonempty (Limits.IsColimit (F.op.mapCocone c))
  · rw [← exists_preservedColimit_nerve_iff]
    constructor
    · rintro ⟨h, x, h₀, hh, hhF⟩
      refine ⟨h ≫ (SSet.nerveOppositeIso D).inv, (SSet.nerveOppositeIso D).inv.app _ x, ?_,
        hh.comp_iso (SSet.nerveOppositeIso D).symm, ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (SSet.nerveOppositeIso D).inv) (h₀.trans hV.symm)).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (nerveMap Φ.op ≫ ·) (SSet.nerveOppositeIso D).hom_inv_id).trans
                (Category.comp_id _))))
      · have hx : (nerveMap F.op).app _ ((SSet.nerveOppositeIso D).inv.app _ x) =
            (SSet.nerveOppositeIso E).inv.app _ ((opFunctor.map (nerveMap F)).app _ x) :=
          congrArg (fun φ : (nerve D).op ⟶ nerve Eᵒᵖ => φ.app (op ⦋0⦌) x) hF'
        exact (iff_of_eq (congrArg₂ IsColimitCocone ((Category.assoc _ _ _).trans
          ((congrArg (h ≫ ·) hF').trans (Category.assoc _ _ _).symm)) hx)).2
            (hhF.comp_iso (SSet.nerveOppositeIso E).symm)
    · rintro ⟨h, x, h₀, hh, hhF⟩
      refine ⟨h ≫ (SSet.nerveOppositeIso D).hom, (SSet.nerveOppositeIso D).hom.app _ x, ?_,
        hh.comp_iso (SSet.nerveOppositeIso D), ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (SSet.nerveOppositeIso D).hom) h₀).trans hV)
      · have hx : (opFunctor.map (nerveMap F)).app _ ((SSet.nerveOppositeIso D).hom.app _ x) =
            (SSet.nerveOppositeIso E).hom.app _ ((nerveMap F.op).app _ x) :=
          congrArg (fun φ : nerve Dᵒᵖ ⟶ (nerve E).op => φ.app (op ⦋0⦌) x) hF.symm
        exact (iff_of_eq (congrArg₂ IsColimitCocone ((Category.assoc _ _ _).trans
          ((congrArg (h ≫ ·) hF.symm).trans (Category.assoc _ _ _).symm)) hx)).2
            (hhF.comp_iso (SSet.nerveOppositeIso E))
  · constructor
    · rintro ⟨c, ⟨hc⟩, ⟨hcF⟩⟩
      exact ⟨c.unop, ⟨Limits.IsColimit.unop hc⟩, ⟨(Limits.IsColimit.unop hcF).ofIsoLimit
        (Limits.Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩⟩
    · rintro ⟨c, ⟨hc⟩, ⟨hcF⟩⟩
      exact ⟨c.op, ⟨hc.op⟩, ⟨hcF.op.ofIsoColimit
        (Limits.Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩⟩

end InfinityCat
