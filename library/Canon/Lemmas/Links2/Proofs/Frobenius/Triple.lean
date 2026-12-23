import Canon.Frobenius.Triple
import Canon.Other.Proofs.Category.Frobenius.Symmetric

/-!
# Frobenius algebras as triples: the proofs' version and the official one

The proofs bundle a Frobenius algebra structure on an algebra `A` as a triple
`Canon.FrobeniusTriple k A` of the algebra, a functional and a tensor in `A ⊗ A`. Officially
`Frobenius.IsFrobeniusTriple ε e` is a property of the functional `ε` and the tensor `e`. The
triples are exactly the pairs with the property, for every algebra over a commutative ring, and the
symmetric triples are the pairs with the official property of symmetric Frobenius algebras.

## Main results

* `Published2.Links.FrobeniusTriple.isCentralTensor_iff`: the two notions of a central tensor.
* `Published2.Links.FrobeniusTriple.equiv`: the triples are the pairs with the property.
* `Published2.Links.FrobeniusTriple.isFrobeniusTriple_iff`: a pair has the property exactly when
  one triple consists of it.
* `Published2.Links.FrobeniusTriple.isSymmetric_iff`: the symmetric triples.
-/

open scoped TensorProduct

namespace Published2.Links.FrobeniusTriple

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- The central tensors of `A ⊗ A` in the sense of the proofs are the official ones. -/
theorem isCentralTensor_iff (e : A ⊗[k] A) :
    Canon.IsCentralTensor k e ↔ _root_.Frobenius.IsCentralElement e :=
  Iff.rfl

variable (k A) in
/-- **The Frobenius triples of the proofs are the official ones**: a triple goes to the pair of its
functional and its tensor, and every pair with the official property comes from one triple. -/
@[simps]
def equiv : Canon.FrobeniusTriple k A ≃
    {p : (A →ₗ[k] k) × (A ⊗[k] A) // _root_.Frobenius.IsFrobeniusTriple p.1 p.2} where
  toFun F := ⟨(F.counit, F.copairing), F.central, F.counit_left, F.counit_right⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.central, p.2.counit_rTensor, p.2.counit_lTensor⟩

/-- A functional `ε` and a tensor `e` form an official Frobenius triple exactly when they are the
functional and the tensor of a Frobenius triple of the proofs. -/
theorem isFrobeniusTriple_iff {ε : A →ₗ[k] k} {e : A ⊗[k] A} :
    _root_.Frobenius.IsFrobeniusTriple ε e ↔
      ∃! F : Canon.FrobeniusTriple k A, F.counit = ε ∧ F.copairing = e := by
  refine ⟨fun h => ⟨(equiv k A).symm ⟨(ε, e), h⟩, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨_, _, _, _, _⟩ ⟨rfl, rfl⟩
    rfl
  · rintro ⟨F, ⟨rfl, rfl⟩, -⟩
    exact (equiv k A F).2

/-- A Frobenius triple of the proofs is symmetric exactly when its functional and its tensor form an
official symmetric Frobenius triple. -/
theorem isSymmetric_iff {F : Canon.FrobeniusTriple k A} :
    F.IsSymmetric ↔ _root_.Frobenius.IsSymmetricFrobeniusTriple F.counit F.copairing :=
  ⟨fun h => ⟨(equiv k A F).2, h⟩, fun h => h.2⟩

end Published2.Links.FrobeniusTriple
