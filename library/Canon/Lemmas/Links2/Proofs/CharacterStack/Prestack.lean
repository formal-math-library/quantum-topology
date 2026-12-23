/-
The prestack of homomorphisms and conjugations.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Trivial
import Canon.Published2.CharacterStack.Prestack

/-!
# The prestack of homomorphisms and conjugations

The prestack `FactorizationHomology.Bridge.Stack.pointsStack` of the proofs on factorization
homology is isomorphic over the algebras to the official quotient prestack
`Published2.CharacterStack.quotientPrestack`.
-/

open CategoryTheory AffineGroup FactorizationHomology.Bridge.Stack

universe u

namespace Published2.Links.CharacterStack

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (Γ : Type u) [Group Γ]

/-- **The prestack of homomorphisms and conjugations of the proofs is the official quotient
prestack.** The isomorphism keeps the algebra, the homomorphism and the conjugating element. -/
noncomputable def pointsStackIso :
    pointsStack k H Γ ≅ Published2.CharacterStack.quotientPrestack k H Γ where
  hom := {
    obj := fun q => ⟨q.ring, q.hom⟩
    map := fun f => ⟨(f.ringHom, f.conj), f.conj_hom⟩ }
  inv := {
    obj := fun q => ⟨q.1, q.2⟩
    map := fun f => ⟨f.1.1, f.1.2, f.2⟩ }

end Published2.Links.CharacterStack
