import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.LanglandsStatement.RestrictionSquares

/-!
# Restriction to tuples for the point

With values in the point there is one local system, and over each tuple one point of the spread
prestack.  So the projection to the tuples and the restriction of local systems are isomorphisms.

## Main results

* `LanglandsStatement.isIso_localSystems_point`, `LanglandsStatement.isIso_spreadProj_point`,
  `LanglandsStatement.isIso_restrictToTuple_point`: the three isomorphisms.
* `LanglandsStatement.spreadDiagonal_spreadProj`: the diagonals lie over those of the tuples.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

/-- The mapping fibration to an object with one section over each simplex is the base. -/
theorem InfinityCat.isIso_mappingFibration_hom {S : SSet.{u}} (T : Over S) {Y : Over S}
    (h : ∀ {U : Over S} (a b : U ⟶ Y), a = b) (s : Over.mk (𝟙 S) ⟶ Y) :
    IsIso (mappingFibration T Y).hom := by
  have : ∀ n, IsIso ((mappingFibration T Y).hom.app n) := fun n =>
    (isIso_iff_bijective _).2 ⟨fun (x : MappingSimplex T Y n) (y : MappingSimplex T Y n)
        (e : SSet.yonedaEquiv x.base = SSet.yonedaEquiv y.base) =>
      MappingSimplex.eq_of_map_eq (SSet.yonedaEquiv.injective e) (h _ _),
      fun σ => ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm σ)
        (Over.homMk ((arrowsOut _).obj _).hom (Category.comp_id _) ≫ s),
        Equiv.apply_symm_apply _ _⟩⟩
  exact NatIso.isIso_of_isIso_app _

namespace LanglandsStatement

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- Local systems with values in the point form the point. -/
theorem isIso_localSystems_point : IsIso (localSystems X (Prestack.point k)).proj :=
  isIso_mappingFibration_hom _ (fun a b => Over.OverMorphism.ext
    ((Category.comp_id a.left).symm.trans ((Over.w a).trans ((Over.w b).symm.trans
      (Category.comp_id b.left))))) (𝟙 _)

/-- With values in the point the spread prestack is `(X^ι)_dR`. -/
theorem isIso_spreadProj_point (ι : Type u) :
    IsIso (Prestack.Hom.points (spreadProj X (Prestack.point k) ι)) := by
  have key {U : Over (tuplesDeRham X ι).points}
      (a : U ⟶ targetOverTuples X (Prestack.point k) ι) :
      a.left ≫ pullback.fst _ _ = U.hom ≫ (tuplesDeRham X ι).proj :=
    (congrArg (a.left ≫ ·) (Category.comp_id _).symm).trans
      ((congrArg (a.left ≫ ·) pullback.condition).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w a))))
  exact isIso_mappingFibration_hom _ (fun a b => Over.OverMorphism.ext (pullback.hom_ext
    ((key a).trans (key b).symm) ((Over.w a).trans (Over.w b).symm)))
    (Over.homMk (pullback.lift (tuplesDeRham X ι).proj (𝟙 _) rfl) (pullback.lift_snd _ _ _))

/-- With values in the point restriction to tuples is an isomorphism. -/
theorem isIso_restrictToTuple_point (ι : Type u) :
    IsIso (Prestack.Hom.points (restrictToTuple X (Prestack.point k) ι)) := by
  have := isIso_spreadProj_point X ι
  have h : IsIso (Prestack.Hom.points (restrictToTuple X (Prestack.point k) ι) ≫
      Prestack.Hom.points (spreadProj X (Prestack.point k) ι)) :=
    (restrictToTuple_spreadProj X (Prestack.point k) ι).symm ▸
      IsPullback.isIso_snd_of_isIso (IsPullback.of_hasPullback
        (localSystems X (Prestack.point k)).proj (tuplesDeRham X ι).proj)
        (isIso_localSystems_point X)
  exact IsIso.of_isIso_comp_right _ (Prestack.Hom.points (spreadProj X (Prestack.point k) ι))

/-- The map along a diagonal lies over the diagonal of the tuples. -/
theorem spreadDiagonal_spreadProj {ι κ : Type u} (W : Prestack k) (φ : ι → κ) :
    spreadDiagonal X W φ ≫ spreadProj X W ι = spreadProj X W κ ≫ tuplesDiagonal X φ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Over.w
    (mappingFibration.pushBase (isDiscreteLeftFibration_tuplesDiagonal X φ)
      (incidenceRestrict X φ) (targetRestrict X W φ))))

end LanglandsStatement

end
