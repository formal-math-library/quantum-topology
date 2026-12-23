import Canon.Lemmas.ClassicalLanglands.Mukai.LineComplex
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmoothPullback
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Inverse images of flat D-modules in one degree

A D-module whose underlying module is invertible is flat over the functions, so placed in one degree
it is a K-flat complex. The derived inverse image of this complex is the inverse image of the
D-module in the same degree.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Miličić, Lectures on Algebraic Theory of D-Modules, Chapter IV, Section 3 (Lemma 3.2,
Theorem 3.6); Schnell, Algebraic D-modules, Example 14.3; Etingof, Introduction to algebraic
D-modules.

## Main results

* `SatakeTheory.exists_fromKFlat_single_iso`
* `SatakeTheory.nonempty_transferKFlat_single_iso`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DerivedGeometry.SmoothCrystals (fromKFlat fromKFlatIso)
open AlgebraicGeometry.Scheme (isKFlatQuasicoherent_single)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- A D-module whose underlying module is invertible is a K-flat complex. -/
theorem exists_fromKFlat_single_iso (N : DModule X)
    (hN : Scheme.Modules.IsInvertible ((forgetAction X).obj N.obj)) :
    ∃ κ : (isKFlatDModuleComplex X).FullSubcategory,
      Nonempty ((fromKFlat X).obj κ ≅ (CochainComplex.singleFunctor (DModule X) 0).obj N) := by
  let S := HomologicalComplex.single (SheafOfModules.{u} (differentialOperatorSheaf X))
    (ComplexShape.up ℤ) 0
  let κ : (isKFlatDModuleComplex X).FullSubcategory := ⟨S.obj N.obj,
    isKFlatQuasicoherent_of_iso ((HomologicalComplex.singleMapHomologicalComplex
      (forgetAction X) (ComplexShape.up ℤ) 0).symm.app N.obj) (isKFlatQuasicoherent_single hN 0)⟩
  refine ⟨κ, ⟨((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).preimageIso
    ((fromKFlatIso X).app κ ≪≫ ?_)⟩⟩
  exact ((HomologicalComplex.singleMapHomologicalComplex
      (isQuasicoherentDModule X).ι (ComplexShape.up ℤ) 0).symm.app N)

/-- The inverse image of a D-module in one degree, as a K-flat complex, is the inverse image. -/
theorem nonempty_transferKFlat_single_iso [Smooth X.hom] (f : Y ⟶ X) {N : DModule X}
    {κ : (isKFlatDModuleComplex X).FullSubcategory}
    (e : (fromKFlat X).obj κ ≅ (CochainComplex.singleFunctor (DModule X) 0).obj N) :
    Nonempty ((fromKFlat Y).obj ((transferKFlat f).obj κ) ≅
      (CochainComplex.singleFunctor (DModule Y) 0).obj ((transferDModule f).obj N)) := by
  obtain ⟨i⟩ := nonempty_fromKFlat_transfer_iso f
  let T := transferDModule f
  exact ⟨i.symm.app κ ≪≫ (T.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso e ≪≫
    (HomologicalComplex.singleMapHomologicalComplex T (ComplexShape.up ℤ) 0).app N⟩

end SatakeTheory

end
