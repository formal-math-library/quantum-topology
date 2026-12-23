/-
The regular representation of a finite-dimensional algebra inside the category of
finite-dimensional representations.
-/
import Canon.Hopf.FDRep.Tensor

/-!
# The regular representation on coordinates

The category `Hopf.FDRep k A` consists of representations on spaces in the universe of `k`. For a
finite-dimensional algebra `A` in any universe the left regular representation is transported
along a basis to the space of coordinates, `Hopf.FDRep.regCoord k A`. A vector `x` of a
representation `X` gives the morphism `Hopf.FDRep.orbitHom X x` that sends `1` to `x`. For a
bialgebra the coproduct and the counit are morphisms out of the regular representation.
-/

noncomputable section

namespace Hopf

namespace FDRep

universe u v

open CategoryTheory MonoidalCategory TensorProduct
open scoped Coalgebra

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

/-- The coordinates of a finite-dimensional algebra in a fixed basis. -/
def regCoordEquiv : A ≃ₗ[k] (Fin (Module.finrank k A) → k) :=
  (Module.finBasis k A).equivFun

/-- The left regular representation of a finite-dimensional algebra, on coordinates. -/
abbrev regCoord : FDRep k A where
  V := Fin (Module.finrank k A) → k
  ρ := ((regCoordEquiv k A).conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k A)

/-- The coordinate map is a homomorphism from the left regular representation. -/
theorem isRepHom_regCoordEquiv :
    IsRepHom (Algebra.lmul k A) (regCoord k A).ρ (regCoordEquiv k A).toLinearMap := fun a => by
  ext x
  simp [LinearEquiv.conjAlgEquiv]

variable {k A}

/-- The action of `a` on the coordinates of `x` gives the coordinates of `a * x`. -/
@[simp]
theorem regCoord_apply (a x : A) :
    (regCoord k A).ρ a (regCoordEquiv k A x) = regCoordEquiv k A (a * x) :=
  ((isRepHom_regCoordEquiv k A).apply a x).symm

/-- The morphism from the regular representation that sends `1` to a given vector. -/
def orbitHom (X : FDRep k A) (x : X.V) : regCoord k A ⟶ X :=
  ⟨X.ρ.toLinearMap.flip x ∘ₗ (regCoordEquiv k A).symm.toLinearMap, mem_intertwiners fun a =>
    LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := (regCoordEquiv k A).surjective y
      simp⟩

/-- The orbit morphism on coordinates. -/
@[simp]
theorem orbitHom_apply (X : FDRep k A) (x : X.V) (a : A) :
    (orbitHom X x).1 (regCoordEquiv k A a) = X.ρ a x := by
  simp [orbitHom]

variable (k A) {B : Type v} [Ring B] [Bialgebra k B] [Module.Finite k B]

variable (B) in
/-- The coproduct as a morphism out of the regular representation. -/
def regCoordComul : regCoord k B ⟶ regCoord k B ⊗ regCoord k B :=
  orbitHom (regCoord k B ⊗ regCoord k B) (regCoordEquiv k B 1 ⊗ₜ[k] regCoordEquiv k B 1)

/-- The coproduct morphism on coordinates: the coordinates of `Δ a`. -/
@[simp]
theorem regCoordComul_apply (a : B) :
    (regCoordComul k B).1 (regCoordEquiv k B a) =
      TensorProduct.map (regCoordEquiv k B).toLinearMap (regCoordEquiv k B).toLinearMap
        (Coalgebra.comul a) := by
  refine (orbitHom_apply _ _ a).trans ?_
  change tensorRep (regCoord k B).ρ (regCoord k B).ρ a _ = _
  rw [tensorRep_eq_sum, ← (ℛ k a).eq]
  simp

end FDRep

end Hopf
