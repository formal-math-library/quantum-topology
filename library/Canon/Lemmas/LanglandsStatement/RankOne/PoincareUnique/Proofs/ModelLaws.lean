import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.UniversalMaps
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.LinesMap
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.Proofs.PairClasses
import Canon.Lemmas.LanglandsStatement.StackLine.AffineBundles

/-!
# The product of the stack of a scheme with `pt/𝔾ₘ`

Derived stacks do not distinguish the stack of a scheme `W` times `pt/𝔾ₘ` from the prestack of
families of lines on `W`.

## Main results

* `LanglandsSpectral.RankOne.exists_isUniversalMapTo_prod`: the universal map.
* `DerivedGeometry.ClassicalPrestack.toPrestackPairs_comp`: the maps of pairs of a composite.
-/

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry ClassicalLanglands
open LanglandsStatement LanglandsSpectral.RK1
open DerivedGeometry.ClassicalPrestack (exists_toPrestackUnit_comp_eq
  isUniversalMapTo_toPrestackUnit_comp_iff isUniversalMapTo_prodLift
  isUniversalMapTo_toPrestackMap_comp)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

/-- The maps of pairs of a composite. -/
theorem toPrestackPairs_comp {k : Type u} [CommRing k] {T V : ClassicalPrestack k}
    {B B' : Prestack k} (β : T.toPrestack ⟶ B) (v : B ⟶ B') : toPrestackPairs (β ≫ v) V =
      toPrestackPairs β V ≫ Prestack.prod.map v (𝟙 V.toPrestack) := by
  refine Prestack.prod.hom_ext ?_ ?_
  · rw [Category.assoc, Prestack.prod.map_fst, ← Category.assoc, toPrestackPairs, toPrestackPairs,
      Prestack.prod.lift_fst, Prestack.prod.lift_fst, Category.assoc]
  · rw [Category.assoc, Prestack.prod.map_snd, Category.comp_id, toPrestackPairs, toPrestackPairs,
      Prestack.prod.lift_snd, Prestack.prod.lift_snd]

end DerivedGeometry.ClassicalPrestack

namespace LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra

/-- **The universal map** to the stack of a scheme times `pt/𝔾ₘ`. -/
theorem exists_isUniversalMapTo_prod {k : Type u} [Field k] [CharZero k] {J Z : Prestack k}
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) {W : Over (Spec (CommRingCat.of k))}
    {θ : (schemePrestack W).animatedPoints ⟶ J.obj} (hθ : IsUniversalMapTo IsDerivedStack θ) :
    ∃ β : ((schemePrestack W).prod (classifyingGm (CommRingCat.of k))).toPrestack ⟶
      Prestack.prod J Z, IsUniversalMapTo IsDerivedStack β.hom := by
  obtain ⟨j, hj, -⟩ := exists_linesMap hζ
  obtain ⟨μ, rfl⟩ := exists_toPrestackUnit_comp_eq _ θ
  exact ⟨_, isUniversalMapTo_prodLift (isUniversalMapTo_toPrestackUnit_comp_iff.1 hθ)
    (isUniversalMapTo_toPrestackMap_comp (gmLine k).toLines (reachesPoints_toLines_gmLine k) hj)⟩

end LanglandsSpectral.RankOne

end
