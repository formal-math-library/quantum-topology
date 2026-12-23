import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.Descent.IntervalFamilies
import Canon.Lemmas.InfinityCat.Descent.LastCoface
import Canon.Lemmas.InfinityCat.Monadicity.OppositeSplit
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Preserved colimits on the reversed simplex category

A diagram on the reversal of the nerve of the simplex category whose image extends along the
last coface is, after reindexing, a split simplicial object, so it has a colimit that is
preserved when the preserved realisations exist.

## Main results

* `InfinityCat.exists_isColimitCocone_of_extends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A B : SSet.{u}}

/-- A diagram on the reversed simplex category whose image extends along the last coface has a
preserved colimit, if the split simplicial objects do. -/
theorem exists_isColimitCocone_of_extends (res : A ⟶ B)
    (hres : ∀ V : SimplicialObjectIn A, IsGSplit res V → HasPreservedRealization res V)
    (U : (reindexing SimplexCategory.rev).obj (nerve (AsSmall.{u} SimplexCategory)) ⟶ A)
    (W : (reindexing SimplexCategory.rev).obj (nerve (AsSmall.{u} TopDelta.{u})) ⟶ B)
    (hW : (reindexing SimplexCategory.rev).map LastCoface.add ≫ W = U ≫ res) :
    ∃ (h : (reindexing SimplexCategory.rev).obj (nerve (AsSmall.{u} SimplexCategory)) ⊗ Δ[1] ⟶ A)
      (e : A _⦋0⦌), ι₀ ≫ h = U ∧ IsColimitCocone h e ∧
        IsColimitCocone (h ≫ res) (res.app _ e) := by
  let ρ : NDelta.{u} 1 ≅
      (reindexing SimplexCategory.rev).obj (nerve (AsSmall.{u} SimplexCategory)) :=
    deltaNerveOppositeIso ≪≫ opFunctor.mapIso LastCoface.reverse
  obtain ⟨R, hR⟩ := LastCoface.isSplit_reverse (V := LastCoface.add) (𝟙 _) (Category.comp_id _)
  have hsplit : IsGSplit res (ρ.hom ≫ U) := by
    refine ⟨(SSet.nerveOppositeIso BotDelta.{u}).hom ≫ opFunctor.map R ≫ W, ?_⟩
    have e : nerveMap BotDelta.addBot.{u}.op ≫
        (SSet.nerveOppositeIso BotDelta.{u}).hom ≫ opFunctor.map R =
          ρ.hom ≫ opFunctor.map LastCoface.add :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ opFunctor.map R) nerveMap_addBot_op_reverse).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (deltaNerveOppositeIso.hom ≫ ·)
              ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map hR).trans
                (opFunctor.map_comp _ _)))).trans (Category.assoc _ _ _).symm)))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ W)
      ((congrArg (_ ≫ ·) rfl).trans e))).trans ((Category.assoc _ _ _).trans
        ((congrArg (ρ.hom ≫ ·) hW).trans (Category.assoc _ _ _).symm))
  obtain ⟨h, x, h₀, hh, hh'⟩ := hres _ hsplit
  refine ⟨ρ.inv ▷ Δ[1] ≫ h, x, ?_, hh.iso_comp ρ.symm, ?_⟩
  · rw [ι₀_comp_assoc, h₀, Iso.inv_hom_id_assoc]
  · rw [Category.assoc]
    exact hh'.iso_comp ρ.symm

end InfinityCat
