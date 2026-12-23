import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Published.CompactQuantumGroup.Morphism

/-!
# Morphisms of compact matrix quantum groups

The maps of coefficient algebras that respect the comultiplications are the morphisms of compact
matrix quantum groups.

## Main results

* `Published.Links.CoefficientHom.equivMorphism`: the bijection.
* `Published.Links.CoefficientHom.toStarAlgHom_equivMorphism`: it keeps the map of algebras.
-/

universe u

namespace Published.Links.CoefficientHom

open CompactMatrixQuantumGroup

variable {n m : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {H : CompactMatrixQuantumGroup.{u} m}

/-- **The morphisms agree**: a `CompactMatrixQuantumGroup.CoefficientHom` is a morphism
`Published.CompactQuantumGroup.Morphism` with the same homomorphism of the algebras of
coefficients. -/
def equivMorphism : CoefficientHom G H ≃ CompactQuantumGroup.Morphism G H where
  toFun φ := ⟨φ.toHom, φ.comul_toHom⟩
  invFun φ := ⟨φ.toStarAlgHom, φ.comul_apply⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the homomorphism of the algebras of coefficients. -/
theorem toStarAlgHom_equivMorphism (φ : CoefficientHom G H) :
    (equivMorphism φ).toStarAlgHom = φ.toHom :=
  rfl

end Published.Links.CoefficientHom
