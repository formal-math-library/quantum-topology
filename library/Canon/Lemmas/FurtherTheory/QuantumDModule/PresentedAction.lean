/-
Module algebras given by generators and relations.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Module algebras given by generators and relations

Let a bialgebra `U` act on a space `X` of generators.  On an algebra with these generators it then
acts by `x ▷ (ab) = (x₁ ▷ a) (x₂ ▷ b)`, if the relations allow this.

* `FurtherTheory.orbitHom`: the homomorphism `t ↦ (x ↦ x ▷ t)` from the tensor algebra.
* `FurtherTheory.presentedAction`: the module algebra, for relations that it respects.
-/

open WithConv

noncomputable section

namespace FurtherTheory

variable {k U X : Type*} [CommRing k] [Ring U] [Bialgebra k U] [AddCommMonoid X] [Module k X]
  (ρ : U →ₐ[k] Module.End k X) (r : TensorAlgebra k X → TensorAlgebra k X → Prop)

/-- The homomorphism `t ↦ (x ↦ x ▷ t)` from words in the generators to the convolution algebra of
maps from `U` to the algebra with the relations `r`. -/
def orbitHom : TensorAlgebra k X →ₐ[k] WithConv (U →ₗ[k] RingQuot r) :=
  TensorAlgebra.lift k
    { toFun := fun p => toConv
        ((RingQuot.mkAlgHom k r).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ ρ.toLinearMap.flip p)
      map_add' := fun p q => by ext; simp
      map_smul' := fun c p => by ext; simp }

theorem orbitHom_ι (p : X) (x : U) : (orbitHom ρ r (TensorAlgebra.ι k p)).ofConv x =
    RingQuot.mkAlgHom k r (TensorAlgebra.ι k (ρ x p)) := by
  simp [orbitHom]

theorem adjoin_mkAlgHom_ι :
    Algebra.adjoin k (RingQuot.mkAlgHom k r '' Set.range (TensorAlgebra.ι k)) = ⊤ := by
  rw [← AlgHom.map_adjoin, TensorAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective k r

variable {r} (h : ∀ ⦃s t⦄, r s t → orbitHom ρ r s = orbitHom ρ r t)

/-- The action on an algebra given by generators and relations: that of `ρ` on the generators and
`x ▷ (ab) = (x₁ ▷ a) (x₂ ▷ b)`, when it respects the relations. -/
def presentedAction : Bialgebra.ModuleAlgebra k U (RingQuot r) :=
  QuantumGroup.QuiverFrobenius.moduleAlgebraOfHom (RingQuot.liftAlgHom k ⟨orbitHom ρ r, h⟩) _
    (adjoin_mkAlgHom_ι r)
    (by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, orbitHom_ι, map_one, Module.End.one_apply])
    (by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ x y
      simp only [RingQuot.liftAlgHom_mkAlgHom_apply, orbitHom_ι, map_mul, Module.End.mul_apply])

theorem presentedAction_act (x : U) (t : TensorAlgebra k X) :
    (presentedAction ρ h).act x (RingQuot.mkAlgHom k r t) = (orbitHom ρ r t).ofConv x :=
  LinearMap.congr_fun (congrArg WithConv.ofConv (RingQuot.liftAlgHom_mkAlgHom_apply k _ h t)) x

end FurtherTheory
