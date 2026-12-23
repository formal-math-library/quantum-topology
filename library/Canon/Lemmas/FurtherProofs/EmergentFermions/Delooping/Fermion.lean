import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Linear

/-!
# Fermions

A fermion of an object of a linear 2-category is its only simple endomorphism beside the identity, and
its own inverse. In the delooping over an Ising category the fermion of the category is one at every
object.
-/

universe w w' v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions

/-- The identity and `p` are the simple endomorphisms of `x`, and `p` is its own inverse. -/
structure IsFermion {A : Type u} [Bicategory.{w', v} A] [∀ a b : A, Preadditive (a ⟶ b)] {x : A}
    (p : x ⟶ x) : Prop where
  simple_id : Simple (𝟙 x)
  simple : Simple p
  isEmpty_iso : IsEmpty (p ≅ 𝟙 x)
  square : Nonempty (p ≫ p ≅ 𝟙 x)
  iso_of_simple (f : x ⟶ x) : Simple f → Nonempty (f ≅ 𝟙 x) ∨ Nonempty (f ≅ p)

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] (F : FermionLines M)

/-- The simple objects are the lines of the fermion and one object of charge one. -/
def FermionLines.IsIsing : Prop :=
  ∃ σ : M, Simple σ ∧ F.HasCharge 1 σ ∧
    ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ)

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type w} [Group K]
  {c : CentralInvolution K}

/-- The fermion as an endomorphism of an object of the delooping. -/
def FermionDelooping.loop (x : FermionDelooping F c) : x ⟶ x :=
  ⟨F.line 1, FermionDelooping.isStep_line rfl 1⟩

end FurtherProofs.EmergentFermions
