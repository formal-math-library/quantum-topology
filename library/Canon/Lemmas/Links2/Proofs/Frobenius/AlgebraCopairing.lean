import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.Links2.Proofs.Category.FrobeniusObject
import Canon.Other.Proofs.Lemmas.Category.Frobenius.Pairing

/-!
# The copairing of a Frobenius algebra

The proofs' copairing of a Frobenius algebra `A` over a commutative ring `k` is an element of
`A ⊗ A`, the comultiplication of the unit. The official one is a morphism from the unit object to
`A ⊗ A`, for a Frobenius object of any monoidal category. Among the `k`-modules the unit object is
`k`, so such a morphism is determined by its value at `1`, and this value is the proofs' copairing.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace Published2.Links.Frobenius

variable {k : Type u} [CommRing k]

/-- For every Frobenius algebra `A` of the proofs, the official morphism `Δ ∘ η` of the Frobenius
object `A` among the modules is the linear map `k → A ⊗ A` that sends `1` to the proofs' copairing
of `A`. -/
theorem pairMorphism_toFrob (A : Canon.FrobeniusAlgebra k) :
    DefectTQFT.FRS.pairMorphism (Category.toFrob k A).X =
      ModuleCat.ofHom (LinearMap.toSpanSingleton k (A.X ⊗[k] A.X) A.copairing) := by
  ext
  exact (one_smul k _).symm

/-- For every official Frobenius object `A` among the `k`-modules, the proofs' copairing of the
Frobenius algebra `A` is the value at `1` of the official morphism `Δ ∘ η : k ⟶ A ⊗ A`. -/
theorem copairing_ofFrob (A : Frob.Obj (ModuleCat.{u} k)) :
    (Category.ofFrob k A).copairing = (DefectTQFT.FRS.pairMorphism A.X).hom (1 : k) :=
  rfl

end Published2.Links.Frobenius
