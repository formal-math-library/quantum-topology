/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.CupProduct.AmbientClasses
import Canon.Lemmas.LanglandsSatake.DeterminantLineLevels
import Canon.Lemmas.LanglandsSatake.Fibre.SumClass

/-!
# The determinant classes commute with the Gysin maps

The determinant class of every level is the inverse image of that of the next, so the determinant
classes are a class on the ind-variety of lattices and satisfy the projection formula.

## Main results

* `LanglandsStatement.MatrixRealisation.map_determinantClass_ambientInclusion`
* `LanglandsStatement.MatrixRealisation.commutesWithCup_determinantClass`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry Abelian DerivedGeometry ClassicalLanglands
  LanglandsSatake

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] smooth_latticeAmbient SheafOfModules.hasExt

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (j : Fin ρ.count)

/-- The determinant class of level `n + 1` has that of level `n` as its inverse image. -/
theorem map_determinantClass_ambientInclusion [∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))] (n : ℕ) :
    ShiftedHom.map (ρ.determinantClass j (n + 1)).hom
        (derivedInverseImage (ρ.ambientInclusion n k)) ≫
        (derivedInverseImageStructureModuleIso (ρ.ambientInclusion n k)).hom⟦((2 : ℕ) : ℤ)⟧' =
      (derivedInverseImageStructureModuleIso (ρ.ambientInclusion n k)).hom ≫
        (ρ.determinantClass j n).hom := by
  rw [← chernClass_pulledDeterminantLine_ambientInclusion ρ j n]
  exact map_determinantClass_comp j (ρ.ambientInclusion n k)

/-- **The determinant classes commute with every family of Gysin maps.** -/
theorem commutesWithCup_determinantClass [IsAlgClosed k] {d : ℕ → ℕ}
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]
    (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)) :
    ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n) :=
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  ρ.commutesWithCup_of_even even_two (c := fun n => ρ.determinantClass j n)
    (ρ.map_determinantClass_ambientInclusion j) γ

end LanglandsStatement.MatrixRealisation

end
