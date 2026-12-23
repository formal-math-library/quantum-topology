/-
Families of Hamiltonian algebras closed under gluing, the input of a field theory.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Twisted

/-!
# Gluing families

A gluing family is an involution of the group and a reduced Hamiltonian algebra of finite type
for every finite set of legs and every genus, symmetric in the legs, such that gluing two members
along one leg through the involution adds the genera and gluing a member to itself raises the
genus by one.  It is what a connected surface is
sent to by a field theory.

## Main definitions

* `GarsideBaxter.MooreTachikawa.GluingFamily G`: such a family.
-/

noncomputable section

namespace GarsideBaxter.MooreTachikawa

/-- An involution of the group and a reduced Hamiltonian algebra of finite type for every finite
set of legs and every genus, compatible with relabelling and with gluing along one pair of legs
through the involution. -/
structure GluingFamily (G : ComplexAlgebraicGroup) where
  /-- The involution through which glued legs are read. -/
  involution : GroupInvolution G
  /-- The member for the legs `α` and the genus `g`. -/
  value : ∀ (α : Type) [Finite α], ℕ → HamiltonianAlgebra fun _ : α ↦ G
  /-- The members are of finite type. -/
  finiteType : ∀ (α : Type) [Finite α] (g : ℕ), Algebra.FiniteType ℂ (value α g).carrier
  /-- The members are reduced. -/
  isReduced : ∀ (α : Type) [Finite α] (g : ℕ), IsReduced (value α g).carrier
  /-- The members have tame covers, so that the zero loci in their products are coisotropic. -/
  tameCover : ∀ (α : Type) [Finite α] (g : ℕ), HasTameCover (value α g)
  /-- The members are symmetric in their legs. -/
  relabel : ∀ {α β : Type} [Finite α] [Finite β] (σ : α ≃ β) (g : ℕ),
    (value α g).Isomorphic ((value β g).reindex σ)
  /-- Gluing two members along one leg adds the genera. -/
  glue : ∀ {α β γ : Type} [Finite α] [Finite β] [Finite γ] (a : α) (b : β) (e : γ → α ⊕ β)
    (g h : ℕ), IsPairing (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e →
    IsTwistedContraction involution (prod (value α g) (value β h)) (fun _ : Unit ↦ Sum.inl a)
      (fun _ ↦ Sum.inr b) e
      (value γ (g + h))
  /-- Gluing a member to itself raises the genus by one. -/
  selfGlue : ∀ {α γ : Type} [Finite α] [Finite γ] (a b : α) (e : γ → α) (g : ℕ),
    IsPairing (fun _ : Unit ↦ a) (fun _ ↦ b) e →
    IsTwistedContraction involution (value α g) (fun _ : Unit ↦ a) (fun _ ↦ b) e (value γ (g + 1))

end GarsideBaxter.MooreTachikawa
