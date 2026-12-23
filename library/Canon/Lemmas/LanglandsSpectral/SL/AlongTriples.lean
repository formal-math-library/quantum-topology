import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct

/-!
# Triples along a map of bases

A map of bases takes triples of a point, an arrow and an end to such triples: the point stays, the
arrow is taken to the other base and the end goes along the map of families.

## Main results

* `LanglandsSpectral.alongTriples_point`, `LanglandsSpectral.alongTriples_arrow`,
  `LanglandsSpectral.alongTriples_end`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial
open SSet SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N : Over S} {N₁ : Over S'} (g : (Over.map s).obj N₁ ⟶ N)

/-- The point of a triple along a map of bases. -/
theorem alongTriples_point {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    alongTriples s g σ τ h ≫ triplePoint τ N.hom = triplePoint σ N₁.hom := by
  simp only [alongTriples, triplesAlong, triplePoint, pullback.lift_fst_assoc, Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_fst _ _ _)

/-- The arrow of a triple along a map of bases. -/
theorem alongTriples_arrow {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    alongTriples s g σ τ h ≫ tripleArrow τ N.hom =
      tripleArrow σ N₁.hom ≫ (ihom Δ[1]).map s := by
  simp only [alongTriples, triplesAlong, tripleArrow, pullback.lift_fst_assoc, Category.assoc]
  exact congrArg (pullback.fst _ _ ≫ ·) (pullback.lift_snd _ _ _)

/-- The end of a triple along a map of bases. -/
theorem alongTriples_end {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    alongTriples s g σ τ h ≫ tripleEnd τ N.hom = tripleEnd σ N₁.hom ≫ g.left :=
  pullback.lift_snd _ _ _

end LanglandsSpectral

end
