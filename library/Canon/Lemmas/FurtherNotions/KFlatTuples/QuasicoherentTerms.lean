/-
Operations on complexes of quasi-coherent sheaves.
-/
import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category

/-!
# Complexes of quasi-coherent sheaves

Complexes of quasi-coherent sheaves are closed under shifts in both directions and under mapping
cones, and a sheaf placed in one degree is such a complex exactly when it is quasi-coherent.
-/

open CategoryTheory Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

variable {X : Scheme.{u}}

/-- The terms of a shifted complex are quasi-coherent exactly when those of the complex are. -/
theorem isQuasicoherentComplex_shift_iff (K : CochainComplex X.Modules ℤ) (n : ℤ) :
    isQuasicoherentComplex X (K⟦n⟧) ↔ isQuasicoherentComplex X K :=
  ⟨fun h i => by simpa using h (i - n), fun h i => h (i + n)⟩

/-- A sheaf placed in one degree is a complex of quasi-coherent sheaves exactly when it is
quasi-coherent. -/
theorem isQuasicoherentComplex_single_iff (M : X.Modules) (n : ℤ) :
    isQuasicoherentComplex X ((HomologicalComplex.single _ (ComplexShape.up ℤ) n).obj M) ↔
      M.IsQuasicoherent := by
  refine ⟨fun h => ((qcProp X).prop_iff_of_iso (HomologicalComplex.singleObjXSelf _ n M)).1 (h n),
    fun h i => ?_⟩
  by_cases hi : i = n
  · subst hi
    exact ((qcProp X).prop_iff_of_iso (HomologicalComplex.singleObjXSelf _ i M)).2 h
  · exact (qcProp X).prop_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)

/-- The mapping cone of a map of complexes of quasi-coherent sheaves is one. -/
theorem isQuasicoherentComplex_mappingCone {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hK : isQuasicoherentComplex X K) (hL : isQuasicoherentComplex X L) :
    isQuasicoherentComplex X (CochainComplex.mappingCone φ) := fun n =>
  (qcProp X).prop_of_iso
    ((biprod.isoProd _ _).symm ≪≫
      (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm)
    ((qcProp X).prop_prod _ _ (hK (n + 1)) (hL n))

end FurtherNotions.KFlatTuples

end
