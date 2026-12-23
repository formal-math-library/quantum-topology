import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenInclusion
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenRestriction

/-!
# Restrictions to open substacks as inverse images

## Main definitions

* `WebsterWilliamson.openRestrictionIso F R V`: the restriction to an open substack is the inverse
  image under its inclusion.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {T S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (V : OpenPart S)

/-- The restriction to an open substack is the inverse image under the inclusion. -/
def openRestrictionIso : openRestriction F R V ≅ inverseImage V.isSmooth_inclusion R :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun p ↦ .refl (X.obj.obj (.op ((chartMap V.isSmooth_inclusion).obj p.unop))))
      fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)) fun _ ↦
        ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm))

variable {F R V}

/-- The inverse image of the restriction of a sheaf to an open substack. -/
theorem nonempty_inverseImage_openRestriction_iso {φ : Map T (Weil.openSubstack V)}
    (hφ : φ.IsSmooth) {ψ : Map T S} (hψ : ψ.IsSmooth) (h : V.inclusion.comp φ = ψ)
    (X : Charts.WeilSheaf S F R) :
    Nonempty ((inverseImage hφ R).obj ((openRestriction F R V).obj X) ≅
      (inverseImage hψ R).obj X) := by
  subst h
  exact ⟨(inverseImage hφ R).mapIso ((openRestrictionIso F R V).app X) ≪≫
    ObjectProperty.isoMk _ (.refl _)⟩

end WebsterWilliamson
