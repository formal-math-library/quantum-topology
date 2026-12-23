/-
The character of a representation of the restricted quantum group at a point of the torus.
-/
import Canon.Lemmas.Tilting.Modular.CharacterAt
import Canon.Published.QuantumGroup.CharacterAt

/-!
# The value of a character at a point of the torus

`Tilting.characterAt C s N x` is the value of a character at the point `q ^ (2 (x + ρ))` of the
torus, for an object `N` of the category of finite-dimensional representations of the restricted
quantum group at `q = s ^ D`, where `D` is the determinant of the Cartan matrix.
`Published.QuantumGroup.characterAt φ s x` is defined for a homomorphism `φ` from the restricted
quantum group at any unit `q` to the endomorphisms of any vector space. The two values are equal
for every object `N`, and every homomorphism `φ` at `s ^ D` to the endomorphisms of a
finite-dimensional space in the universe of the field comes from such an object.

* `Published.Links.Tilting.characterAt_eq`: the equality for an object of the category.
* `Published.Links.Tilting.characterAt_eq_of_finite`: the equality for a homomorphism.
-/

universe u

namespace Published.Links.Tilting

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

/-- **The value of a character at a point of the torus.** For a finite-dimensional representation
`N` of the restricted quantum group at `s ^ D`, the value `Tilting.characterAt` of `N` is the value
`Published.QuantumGroup.characterAt` of the homomorphism by which the quantum group acts. -/
theorem characterAt_eq
    (N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) (x : I → ℤ) :
    _root_.Tilting.characterAt C s N x = Published.QuantumGroup.characterAt N.ρ s x :=
  rfl

/-- The same for an action on a finite-dimensional vector space `V` as the given datum: the value
`Published.QuantumGroup.characterAt` is the value `Tilting.characterAt` of the representation that
consists of `V` with this action. -/
theorem characterAt_eq_of_finite {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (φ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
    (x : I → ℤ) :
    Published.QuantumGroup.characterAt φ s x =
      _root_.Tilting.characterAt C s { V := V, ρ := φ } x :=
  rfl

end Published.Links.Tilting
