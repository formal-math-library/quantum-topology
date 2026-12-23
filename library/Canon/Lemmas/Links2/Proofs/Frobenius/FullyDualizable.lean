import Canon.Frobenius.Separable
import Canon.Other.Proofs.Category.Frobenius.Symmetric

/-!
# Fully dualizable algebras

The classification of extended two-dimensional field theories uses a notion of separable algebra and
a notion of fully dualizable algebra of its own. Both are the official ones, for every algebra over
every commutative ring.
-/

open scoped TensorProduct

namespace Published2.Links.Frobenius

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- A tensor `e` of `A ⊗ A` is central in the sense of the proofs if and only if it is central in
the official sense. -/
theorem isCentralTensor_iff (e : A ⊗[k] A) :
    Canon.IsCentralTensor k e ↔ _root_.Frobenius.IsCentralElement e :=
  Iff.rfl

variable (k A)

/-- An algebra over a commutative ring has a separability idempotent in the sense of the proofs if
and only if it is separable in the official sense. -/
theorem isSeparableAlgebra_iff :
    Canon.IsSeparableAlgebra k A ↔ _root_.Frobenius.IsSeparableAlgebra k A :=
  exists_congr fun e ↦ and_congr_left' (isCentralTensor_iff e)

/-- An algebra over a commutative ring is fully dualizable in the sense of the proofs if and only if
it is fully dualizable in the official sense: separable, and finitely generated and projective as a
module. -/
theorem isFullyDualizableAlgebra_iff :
    Canon.IsFullyDualizableAlgebra k A ↔ _root_.Frobenius.IsFullyDualizable k A :=
  ⟨fun h ↦ ⟨(isSeparableAlgebra_iff k A).1 h.1, h.2.2, h.2.1⟩,
    fun h ↦ ⟨(isSeparableAlgebra_iff k A).2 h.separable, h.finite, h.projective⟩⟩

end Published2.Links.Frobenius
