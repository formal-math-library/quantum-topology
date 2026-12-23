import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamily

/-!
# The underlying modules of the algebras over themselves

Forgetting the algebra structure takes the algebras over themselves to the section of unit
modules at the set with one element.

## Main results

* `LanglandsSpectral.unitAlgebras_comp_forget`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The underlying modules of the algebras over themselves. -/
theorem unitAlgebras_comp_forget :
    unitAlgebras k ≫ algebraFamilyForget k =
      lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) ≫ UnitPower.section_ k := by
  rw [unitAlgebras, algebraFamilyForget, Subcomplex.lift_ι_assoc, lift_fst_assoc, evalVertex,
    comp_lift_assoc, comp_const, Category.comp_id]
  let g := (β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k
  have h : lift (SSet.const (NFin.pt.{u + 1} 1)) (MonoidalClosed.curry g) =
      lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 (DGAlgebra k)) ≫
        NFin.{u + 1} ◁ MonoidalClosed.curry g := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [h, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← Category.assoc,
    lift_braiding_hom]

end LanglandsSpectral
