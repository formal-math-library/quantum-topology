/-
Extension of scalars of a map of free modules given by a matrix.
-/
import Canon.Lemmas.Homology.MatrixBaseChange
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars of matrices

A map of free modules `ι → R` given by a matrix goes, under extension of scalars along
`φ : R →+* S`, to the map of the image of the matrix.

## Main results

* `MatrixBaseChange.extendScalarsFreeIso`: the isomorphism on one free module.
* `MatrixBaseChange.extendScalarsFreeIso_naturality`: naturality in matrices.
-/

universe u

open CategoryTheory

namespace MatrixBaseChange

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Extension of scalars of a finite free module. -/
noncomputable def extendScalarsFreeIso (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ModuleCat.extendScalars φ).obj (ModuleCat.of R (ι → R)) ≅ ModuleCat.of S (ι → S) :=
  letI := φ.toAlgebra
  (TensorProduct.piScalarRight R S S ι).toModuleIso

/-- The isomorphism carries the extension of a matrix to the image of the matrix. -/
theorem extendScalarsFreeIso_naturality {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (M : Matrix ι κ R) :
    (ModuleCat.extendScalars φ).map (ModuleCat.ofHom M.vecMulLinear) ≫
        (extendScalarsFreeIso φ κ).hom =
      (extendScalarsFreeIso φ ι).hom ≫ ModuleCat.ofHom (M.map φ).vecMulLinear := by
  let := φ.toAlgebra
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact piScalarRight_baseChange_vecMulLinear R S M x

end MatrixBaseChange
