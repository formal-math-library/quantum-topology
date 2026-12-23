import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut
import Canon.Lemmas.LanglandsTheory.UnitSection.Point

/-!
# The unit section lies in the unit locus

The trivialisation of the trivial bundles extends over the points, so the unit section has trivial
modification.

## Main results

* `LanglandsTheory.UnitSection.isTrivialModification_unitPoint`: the unit point has trivial
  modification.
* `LanglandsTheory.UnitSection.unitSection_mem_unitLocus`: the unit section lands in the unit locus.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat HopfAlgebra DerivedGeometry

open scoped MonObj

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation
  LanglandsStatement.ChainPoint.Sanity

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The unit of trivial bundles goes to the unit along their maps. -/
theorem unit_trivialMap {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    CartesianMonoidalCategory.lift (𝟙 Y') (1 : Y' ⟶ hopfGroup k H) ≫ (trivialMap f).hom =
      f ≫ CartesianMonoidalCategory.lift (𝟙 Y) 1 := by
  change CartesianMonoidalCategory.lift (𝟙 Y') (1 : Y' ⟶ hopfGroup k H) ≫
      CartesianMonoidalCategory.lift (fst _ _ ≫ f) (snd _ _) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- **The unit point has trivial modification.** -/
theorem isTrivialModification_unitPoint {R : CommAlgCat.{u} k}
    (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    UnitLocus.IsTrivialModification (unitPoint hH x) :=
  ⟨CartesianMonoidalCategory.lift (𝟙 _) 1, CartesianMonoidalCategory.lift (𝟙 _) 1, lift_fst _ _,
    ⟨lift_fst _ _, unit_trivialMap _⟩, unit_trivialMap _⟩

/-- **The unit section lands in the unit locus.** -/
theorem unitSection_mem_unitLocus (e : (pointsStack X (ULift.{u} (Fin (n + 1)))).obj) :
    (unitSection hH).obj e ∈ UnitLocus.unitLocus k H X n :=
  isTrivialModification_unitPoint hH fun i => e.2 ⟨i⟩

end LanglandsTheory.UnitSection

end
