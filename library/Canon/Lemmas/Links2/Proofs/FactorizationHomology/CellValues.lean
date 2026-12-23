import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CellSection
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans

/-!
# Sections given by cells and the values of their lifts, conversely

A section over the maps into `I` that comes from slice sections is read on boxes over `I`.  A lift
whose values are equivalent to those of the slice sections, with their cells renumbered, has a
section equivalent to it.

## Main results

* `Published2.Links.FactorizationHomology.isEquivalentTo_of_cellSection`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open Canon (SegalGamma NerveSection MultiSimplex)
open HigherCat.Bridge (diagramBase overChainIso)
open InfinityCat.Rectification

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q) {n : ℕ}
  {I : Fin n → SimplexCategory}
  (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op)
    (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
  {C : Type} [SmallCategory C] (T : C ⥤ (Over (I : MultiSimplex n))ᵒᵖ)

/-- The values of slice sections at boxes, with their cells renumbered, as a lift. -/
def cellLift (L : NDelta.over.{u} I ⟶ (gammaSections q n).obj (1 : ℕ)) :
    SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ elements q :=
  (SSet.uliftFunctor.{u, 0}.map (nerveMap T) ≫ (overChainIso I).inv ≫ L) ≫
    alongMap q (cellIndexIso.{u} n).hom ≫ alongElements q (cellIndex.{u} n)

/-- When slice sections come from a section over the maps into `I`, a lift with the same values at
boxes, up to natural equivalence, has a section equivalent to it. -/
theorem isEquivalentTo_of_cellSection
    (L : NDelta.over.{u} I ⟶ (gammaSections q n).obj (1 : ℕ))
    (hs : AreNaturallyEquivalentOver
      (diagramBase (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)))
      ((overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1))
    (g : SSet.uliftFunctor.{u, 0}.obj (nerve C) ⟶ elements q)
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map (nerveMap (boxCells T)) ≫ segalNerve)
    (h : AreNaturallyEquivalentOver q (g ≫ elementsToTotal q) (cellLift T L ≫ elementsToTotal q)) :
    (sectionOfLift (nerveMap (boxCells T)) g hg).IsEquivalentTo fun {m} σ =>
      ((symmetricMonoidal hq).diagram.map (SegalGamma.oneSmash _)).app m
        (s.app (m := m) (σ ⋙ T)) := by
  have hG : ∀ i, SSet.Quasicategory ((straighten q).obj i) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  obtain ⟨t, ht, ht'⟩ := exists_cellSection hq s T
  let U := SSet.uliftFunctor.{u, 0}.map (nerveMap T)
  let j := (overChainIso I).inv
  have h₂ : AreNaturallyEquivalentOver (relativeNerveBase (straighten q))
      (cellLift T L ≫ elementsToRelativeNerve q) (sectionMap t) := by
    have e₀ : cellLift T L ≫ elementsToRelativeNerve q =
        (U ≫ j) ≫ L ≫ alongMap q (cellIndexIso.{u} n).hom ≫
          alongElements q (cellIndex.{u} n) ≫ elementsToRelativeNerve q := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
      exact ((congrArg (· ≫ _) (Category.assoc U j L).symm).trans (Category.assoc _ _ _))
    have e₁ : sectionMap t = (U ≫ j) ≫ (overChainIso I).hom ≫
        (Canon.RelativeNerve.sectionEquiv s).1 ≫ cellMap hq n := by
      refine ht.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (U ≫ ·) ((overChainIso I).inv_hom_id_assoc _).symm
    rw [e₀, e₁]
    exact areNaturallyEquivalentOver_cellMap hq s L hs (U ≫ j)
  have hg' : cellLift T L ≫ elementsBase q =
      SSet.uliftFunctor.map (nerveMap (boxCells T)) ≫ segalNerve := by
    obtain ⟨-, K, h₀, h₁, hK, -⟩ := h₂
    rw [← sectionMap_base t, ← h₁, Category.assoc, hK, SSet.ι₁_fst_assoc, Category.assoc]
    exact congrArg (cellLift T L ≫ ·) (elementsToRelativeNerve_base (p := q)).symm
  have h₃ : (sectionOfLift (nerveMap (boxCells T)) (cellLift T L) hg').IsEquivalentTo t.app := by
    refine (isEquivalentTo_iff_areNaturallyEquivalentOver _ _).2 ?_
    rw [sectionMap_sectionOfLift]
    exact h₂
  obtain ⟨K, k₀, k₁, hK⟩ :=
    ((isEquivalentTo_sectionOfLift_iff hq hg hg').2 h).trans (fun _ => hG _) h₃
  exact ⟨K, k₀, fun x => (k₁ x).trans (ht' x), hK⟩

end Published2.Links.FactorizationHomology
