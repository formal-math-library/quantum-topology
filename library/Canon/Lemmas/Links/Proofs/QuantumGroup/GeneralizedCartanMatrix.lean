import Canon.LinearAlgebra.Matrix.CartanMatrix
import Canon.Other.Proofs.QuantumGroup.GeneralizedCartanMatrix

/-!
# Generalised Cartan matrices: the two definitions agree

`Canon.GeneralizedCartanMatrix I` is a structure that bundles the entries of a matrix with the
axioms of a generalised Cartan matrix, and `Matrix.IsCartanMatrix` is the property of a matrix. The
bundled matrices are exactly the matrices with the property.

## Main definitions

* `Published.Links.GeneralizedCartanMatrix.equiv`: generalised Cartan matrices in the first sense
  are the integer matrices that satisfy the second definition.
-/

namespace Published.Links.GeneralizedCartanMatrix

variable {I : Type*}

/-- **The two notions of a generalised Cartan matrix agree**: the structure
`Canon.GeneralizedCartanMatrix` on `I` is the type of the integer matrices indexed by `I` that
satisfy `Matrix.IsCartanMatrix`, with the same entries. -/
@[simps]
def equiv : Canon.GeneralizedCartanMatrix I ≃ {C : Matrix I I ℤ // C.IsCartanMatrix} where
  toFun C := ⟨C.a, C.a_self, fun _ _ h => C.a_nonpos h, C.a_eq_zero_iff⟩
  invFun C := ⟨C.1, C.2.diag, fun _ _ h => C.2.nonpos _ _ h, C.2.eq_zero_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An integer matrix satisfies `Matrix.IsCartanMatrix` exactly when it is the matrix of entries of
some `Canon.GeneralizedCartanMatrix`. -/
theorem isCartanMatrix_iff_exists (C : Matrix I I ℤ) :
    C.IsCartanMatrix ↔ ∃ D : Canon.GeneralizedCartanMatrix I, ∀ i j, D.a i j = C i j :=
  ⟨fun h => ⟨equiv.symm ⟨C, h⟩, fun _ _ => rfl⟩, fun ⟨D, hD⟩ => by
    have h : C = (equiv D).1 := Matrix.ext fun i j => (hD i j).symm
    exact h ▸ (equiv D).2⟩

end Published.Links.GeneralizedCartanMatrix
