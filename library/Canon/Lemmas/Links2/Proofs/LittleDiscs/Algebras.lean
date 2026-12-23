/-
Algebras over the little discs, moved by an isometry.
-/
import Canon.Lemmas.Links2.Proofs.HigherCategory.NerveSection
import Canon.Lemmas.Links2.Proofs.LittleDiscs.Symmetry
import Canon.Published2.LittleCubes.Reversal

/-!
# Algebras over the little discs, moved by an isometry

An algebra over the little discs in a symmetric monoidal ∞-category is a map from the nerve of the
little discs to the official relative nerve.  A linear isometry acts on it through its action on the
little discs (`sectionMap_moved`).  In the official version a signed permutation of the coordinates
acts in the same way on algebras over the little cubes, by `Published2.LittleCubes.conjAlgebras`.
When the isometry is the signed permutation, algebras with the same values are carried to algebras
with the same values (`areSameAlgebras_moved_iff`).
-/

universe u

open CategoryTheory Opposite Simplicial SSet Canon InfinityCat
open Published2.Links.HigherCategory (sectionMap smallDiagram uliftMap_sectionMap)

noncomputable section

namespace Published2.Links.LittleDiscs

variable {k : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} (D : DiscAlgebra k S)

/-- **An isometry acts on an algebra over the little discs by its action on the little discs.** -/
theorem sectionMap_moved (L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    sectionMap (D.moved L).toSection =
      SSet.uliftFunctor.{u, 0}.map (Canon.LittleDiscs.moveMap L) ≫ sectionMap D.toSection := by
  have key {p : Canon.LittleDiscs.nerve k ⟶ nerve Canon.SegalGamma}
      (h : Canon.LittleDiscs.moveMap L ≫ Canon.LittleDiscs.toGamma k = p) :
      sectionMap (h ▸ D.toSection.pullback (Canon.LittleDiscs.moveMap L) :
          NerveSection p S.diagram) =
        sectionMap (D.toSection.pullback (Canon.LittleDiscs.moveMap L)) := by
    subst h
    rfl
  exact (key (Canon.LittleDiscs.moveMap_toGamma L)).trans (uliftMap_sectionMap _ _).symm

private theorem moveMap_moveMap_symm
    (L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) {m : SimplexCategoryᵒᵖ}
    (x : (Canon.LittleDiscs.nerve k).obj m) : (Canon.LittleDiscs.moveMap L).app m
      ((Canon.LittleDiscs.moveMap L.symm).app m x) = x := by
  change (x.comp SSet.{0} (Canon.LittleDiscs.moveFunctor L.symm)).comp SSet.{0}
    (Canon.LittleDiscs.moveFunctor L) = x
  obtain ⟨obj, map, _, _⟩ := x
  simp only [EnrichedFunctor.comp, EnrichedFunctor.mk.injEq]
  exact ⟨rfl, heq_of_eq (funext fun x => funext fun y => NatTrans.ext (funext fun l =>
    ConcreteCategory.hom_ext _ _ fun p => RectilinearFamily.moveCentre_symm L ((map x y).app l p)))⟩

/-- An algebra over the little discs and an algebra over the little cubes have the same values: they
agree on simplices that are given by the same formulas. -/
def AreSameAlgebras {q : Export.relativeNerve (smallDiagram S.diagram) ⟶ NFin.{u}}
    (A : (operadAlgebras (LittleCubesOperad.liftProj k) q : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ ⦃m : SimplexCategoryᵒᵖ⦄ (x : (Canon.LittleDiscs.nerve k).obj m)
    (y : (LittleCubesOperad k).obj m), AreSameSimplex x y →
      (sectionMap D.toSection).app m ⟨x⟩ = ((homVertexEquiv _ _).symm A.1).app m ⟨y⟩

/-- **On algebras with the same values the two actions agree.** -/
theorem areSameAlgebras_moved_iff (ε : Fin k → ℤˣ) (σ : Equiv.Perm (Fin k))
    {q : Export.relativeNerve (smallDiagram S.diagram) ⟶ NFin.{u}}
    (A : (operadAlgebras (LittleCubesOperad.liftProj k) q : SSet.{u}) _⦋0⦌) :
    AreSameAlgebras (D.moved (signedPermutation ε σ)) ((LittleCubes.conjAlgebras ε σ q).app _ A) ↔
      AreSameAlgebras D A := by
  have h₁ {m} (x : (Canon.LittleDiscs.nerve k).obj m) :
      (sectionMap (D.moved (signedPermutation ε σ)).toSection).app m ⟨x⟩ =
        (sectionMap D.toSection).app m ⟨(Canon.LittleDiscs.moveMap _).app m x⟩ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sectionMap_moved D _) m) _
  refine ⟨fun h m x y hxy => ?_, fun h m x y hxy =>
    (h₁ x).trans (h _ _ ((areSame_moveMap_iff ε σ x y).2 hxy))⟩
  obtain ⟨x, rfl⟩ : ∃ x', (Canon.LittleDiscs.moveMap (signedPermutation ε σ)).app m x' = x :=
    ⟨_, moveMap_moveMap_symm _ x⟩
  obtain ⟨y, rfl⟩ : ∃ y', (LittleCubes.conjOperad ε σ).app m y' = y :=
    ⟨_, ConcreteCategory.congr_hom
      (NatTrans.congr_app (LittleCubes.inverse_comp_conjOperad ε σ) m) y⟩
  exact (h₁ x).symm.trans (h _ _ ((areSame_moveMap_iff ε σ x y).1 hxy))

end Published2.Links.LittleDiscs
