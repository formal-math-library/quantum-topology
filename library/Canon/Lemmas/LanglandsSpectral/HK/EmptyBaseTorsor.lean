import Canon.ClassicalLanglands.TorsorMap

/-!
# Torsors over an empty base

Between a torsor over an empty scheme and any torsor there is exactly one map over each map of
their bases.

## Main results

* `LanglandsSpectral.exists_mapOver_of_isEmpty`, `LanglandsSpectral.mapOver_eq_of_isEmpty`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' : Over B}

/-- A scheme over the base mapping to an empty one is empty, and has one map to any other. -/
theorem hom_ext_of_isEmpty [IsEmpty Y'.left] {T Z : Over B} (p : T ⟶ Y') (f g : T ⟶ Z) : f = g := by
  have : IsEmpty T.left := Function.isEmpty p.left
  exact Over.OverMorphism.ext ((isInitialOfIsEmpty (X := T.left)).hom_ext _ _)

/-- From a torsor over an empty base there is a map to any torsor. -/
theorem exists_mapOver_of_isEmpty [IsEmpty Y'.left] (P : SchemeTorsor G Y) (Q : SchemeTorsor G Y')
    (f : Y' ⟶ Y) : Nonempty (MapOver f Q P) := by
  have : IsEmpty Q.tot.left := Function.isEmpty Q.proj.left
  have : IsEmpty (P.pullback f).tot.left := Function.isEmpty (P.pullback f).proj.left
  let e : Q.tot ≅ (P.pullback f).tot :=
    { hom := Over.homMk ((isInitialOfIsEmpty (X := Q.tot.left)).to _)
        ((isInitialOfIsEmpty (X := Q.tot.left)).hom_ext _ _)
      inv := Over.homMk ((isInitialOfIsEmpty (X := (P.pullback f).tot.left)).to _)
        ((isInitialOfIsEmpty (X := (P.pullback f).tot.left)).hom_ext _ _)
      hom_inv_id := hom_ext_of_isEmpty Q.proj _ _
      inv_hom_id := hom_ext_of_isEmpty (P.pullback f).proj _ _ }
  exact ⟨{ hom := e.hom ≫ P.pullbackFst f
           isPullback := (P.isPullback_pullbackFst f).of_iso e.symm (Iso.refl _) (Iso.refl _)
            (Iso.refl _)
            (by simp) (hom_ext_of_isEmpty (P.pullback f).proj _ _) (by simp) (by simp)
           act_hom := hom_ext_of_isEmpty (CartesianMonoidalCategory.fst _ _ ≫ Q.proj) _ _ }⟩

/-- There is at most one map from a torsor over an empty base. -/
theorem mapOver_eq_of_isEmpty [IsEmpty Y'.left] {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'}
    {f : Y' ⟶ Y} (m m' : MapOver f Q P) : m = m' :=
  MapOver.ext (hom_ext_of_isEmpty Q.proj _ _)

end LanglandsSpectral
