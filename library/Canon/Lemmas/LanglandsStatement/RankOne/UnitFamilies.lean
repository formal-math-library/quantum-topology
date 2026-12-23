import Canon.DerivedGeometry.PointPrestack
import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.SatakeTheory.GroundLinear.StructureSheaves

/-!
# Families of copies of the unit

In the monoidal infinity-category of sheaves on the point every length has a family of copies of the
structure sheaf.  A trivial action is one through these families.

## Main definitions

* `LanglandsTheory.RankOne.unitFamilies k`: the families of copies of the unit.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The family of `n` copies of the structure sheaf of the point, for every `n`. -/
def unitFamilies : NDelta.{u + 1} 1 ⟶ associativeMonoidalTotal (qcohProj (point k)) :=
  Limits.pullback.lift (NDelta.cut 1 ≫ (SatakeTheory.exists_structureSheaves (point k)).choose) (𝟙 _)
    (by rw [Category.assoc, (SatakeTheory.exists_structureSheaves (point k)).choose_spec.1,
      Category.comp_id, Category.id_comp])

/-- The family for `n` lies over `[n]`. -/
theorem unitFamilies_proj : unitFamilies k ≫ associativeMonoidal (qcohProj (point k)) = 𝟙 _ :=
  Limits.pullback.lift_snd _ _ _

/-- The family of one copy is a unit. -/
theorem isUnitVertex_unitFamilies : IsUnitVertex (qcohProj (point k))
    ((unitFamilies k ≫ Limits.pullback.fst _ _).app _ (NDelta.corolla 1)) := by
  rw [unitFamilies, Limits.pullback.lift_fst]
  convert (SatakeTheory.exists_structureSheaves (point k)).choose_spec.2.2
  exact congrArg (((SatakeTheory.exists_structureSheaves (point k)).choose).app _) cut_corolla

end LanglandsTheory.RankOne

end
