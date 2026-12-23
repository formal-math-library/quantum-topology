import Canon.Other.Proofs.Lemmas.Category.Frobenius.ExampleTriples
import Canon.Published3.Frobenius.Structures

/-!
# The Frobenius algebras of the ground ring and of the matrices

Some proofs use a structure of their own for a Frobenius algebra. It has the same data and laws as
the official one, and its two examples, on the ground ring and on the matrices, are the official
ones.
-/

open scoped TensorProduct

universe u

namespace Published3.Links.FrobeniusExamples

variable {k : Type u} [CommRing k]

/-- A Frobenius structure of the proofs has the same data and laws as an official one. -/
def structureEquiv {A : Type*} [Ring A] [Algebra k A] :
    Canon.FrobeniusTriple k A ≃ Algebra.FrobeniusStructure k A where
  toFun F := ⟨F.counit, F.copairing, F.central, F.counit_left, F.counit_right⟩
  invFun F := ⟨F.counit, F.copairing, F.isBimoduleCentral, F.lid_rTensor_copairing,
    F.rid_lTensor_copairing⟩

/-- **The ground ring.** The counit of the proofs is multiplication by `c`; this is the official
Frobenius algebra of the unit `c⁻¹`. -/
theorem structureEquiv_scaledPair (c : kˣ) :
    structureEquiv (Canon.Examples.Frobenius.scaledPair c) = Frobenius.groundRing c⁻¹ := by
  have h : (↑c⁻¹ : k) • ((1 : k) ⊗ₜ[k] (1 : k)) = (↑c⁻¹ : k) ⊗ₜ[k] (1 : k) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [structureEquiv, Canon.Examples.Frobenius.scaledPair, Frobenius.groundRing, inv_inv, h,
    Equiv.coe_fn_mk]

/-- **The matrices.** The two Frobenius algebras of matrices agree. -/
theorem structureEquiv_matrixPair {n : Type u} [Fintype n] [DecidableEq n] :
    structureEquiv (Canon.Examples.Frobenius.matrixPair (k := k) (n := n)) =
      Frobenius.matrix k n :=
  rfl

end Published3.Links.FrobeniusExamples
