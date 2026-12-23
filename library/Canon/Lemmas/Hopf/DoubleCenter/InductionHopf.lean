/-
The monad of induction along a morphism of Hopf algebras is a quasitriangular Hopf monad.
-/
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Hopf.FDRep.Dual
import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.CategoryTheory.AdjunctionHopfMonad.Monad

/-!
# The Hopf monad of induction

For a morphism of bialgebras `φ : A → B` into a finite-dimensional Hopf algebra, `X ↦ B ⊗_A X` is
a bimonad and a Hopf monad; a universal R-matrix of `B` gives it an R-matrix.

* `Hopf.FDRep.inductionMonad_isBimonad`, `Hopf.FDRep.inductionMonad_isHopfMonad`.
* `Hopf.FDRep.isRMatrix_inducedRMatrix`.
-/

universe u v

open TensorProduct

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] (φ : A →ₐc[k] B)

/-- The monad `X ↦ B ⊗_A X` is a bimonad. -/
theorem inductionMonad_isBimonad : (inductionMonad φ).IsBimonad :=
  (induceAdjunction (φ : A →ₐ[k] B)).isBimonad_toMonad

/-- The monad `X ↦ B ⊗_A X` is a Hopf monad. -/
theorem inductionMonad_isHopfMonad : (inductionMonad φ).IsHopfMonad :=
  letI := (rigidCategory (k := k) (A := B)).toLeftRigidCategory
  (induceAdjunction (φ : A →ₐ[k] B)).isHopfMonad_toMonad

/-- The family induced by a universal R-matrix of `B` is an R-matrix of `X ↦ B ⊗_A X`, for a
Hopf algebra `A`, whose representations have duals. -/
theorem isRMatrix_inducedRMatrix {A : Type v} [Ring A] [HopfAlgebra k A] (φ : A →ₐc[k] B)
    {R : B ⊗[k] B} (hR : IsUniversalRMatrix k R) :
    letI := inductionMonad_isHopfMonad φ
    (inductionMonad φ).IsRMatrix fun X Y => inducedRMatrix φ hR X Y :=
  letI := (rigidCategory (k := k) (A := B)).toLeftRigidCategory
  letI := braidedCategory hR
  (induceAdjunction (φ : A →ₐ[k] B)).isRMatrix_braidingRMatrix

end Hopf.FDRep
