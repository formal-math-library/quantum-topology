/-
Duals of the representations of a quasi-Hopf algebra.
-/
import Canon.Lemmas.QuasiHopf.Rigid
import Canon.Published2.QuasiHopf.Rigid

/-!
# Duals of the representations of a quasi-Hopf algebra

The associativity constraint, the dual representations and the right duals of the representations
of a quasi-bialgebra are the official ones, for all quasi-bialgebras, antipodes and representations.
The left duals are the official ones for every bijective antipode. The official left duals need this
hypothesis, and the others need a left inverse of the antipode.

## Main results

* `Published2.Links.QuasiHopf.assocEquiv_eq`: the associativity constraints.
* `Published2.Links.QuasiHopf.antiDualRep_eq`: the dual representations.
* `Published2.Links.QuasiHopf.rightRigidCategory_eq`: the right duals.
* `Published2.Links.QuasiHopf.leftRigidCategory_eq`: the left duals.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Published2.Links.QuasiHopf

universe u v

section Associator

variable {k H V W X : Type*} [CommRing k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X] (Q : Hopf.QuasiBialgebra k H)
  (ρ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) (τ : H →ₐ[k] Module.End k X)

/-- **Associativity constraints.** The isomorphism from `(V ⊗ W) ⊗ X` to `V ⊗ (W ⊗ X)` for three
representations of a quasi-bialgebra is the official associativity constraint, for all
quasi-bialgebras and all representations. -/
theorem assocEquiv_eq : Q.assocEquiv ρ σ τ = Published2.QuasiHopf.assoc Q ρ σ τ := rfl

/-- The linear map of the associativity constraint is the official one. -/
theorem assocMap_eq : Q.assocMap ρ σ τ = (Published2.QuasiHopf.assoc Q ρ σ τ).toLinearMap := rfl

/-- The inverse of the associativity constraint is the official one. -/
theorem assocInv_eq :
    Q.assocInv ρ σ τ = (Published2.QuasiHopf.assoc Q ρ σ τ).symm.toLinearMap := rfl

end Associator

/-- **Dual representations.** The dual of a representation by an anti-endomorphism `S` of the
algebra is the official one, for all `S` and all representations. -/
theorem antiDualRep_eq {k H V : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V]
    [Module k V] (S : H →ₗ[k] H) (one : S 1 = 1) (mul : ∀ a b : H, S (a * b) = S b * S a)
    (ρ : H →ₐ[k] Module.End k V) :
    Hopf.antiDualRep S one mul ρ = Published2.QuasiHopf.dualRep S one mul ρ := rfl

/-- Two exact pairings of the same objects with the same evaluation are equal. -/
private theorem exactPairing_ext {C : Type*} [Category C] [MonoidalCategory C] {X Y : C}
    (p q : ExactPairing X Y) (h : p.evaluation' = q.evaluation') : p = q := by
  have key : p.coevaluation' = q.coevaluation' := by
    refine (@tensorLeftHomEquiv C _ _ (𝟙_ C) X Y Y q).symm.injective ?_
    have hp := p.coevaluation_evaluation'
    rw [h] at hp
    have := congrArg (· ≫ (λ_ Y).hom) (hp.trans q.coevaluation_evaluation'.symm)
    simp only [Category.assoc] at this
    exact this
  cases p
  cases q
  congr

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] {Q : Hopf.QuasiBialgebra k H}
  {S : H →ₗ[k] H} {α β : H}

/-- **Right duals.** The right duals of the finite-dimensional representations of a quasi-bialgebra
with an antipode are the official ones: the dual objects, their evaluations and their coevaluations
agree, for all quasi-bialgebras and all antipodes. -/
theorem rightRigidCategory_eq (h : Q.IsAntipode S α β) :
    Hopf.QuasiBialgebra.Rep.rightRigidCategory h = Published2.QuasiHopf.rightRigidCategory h := rfl

/-- The exact pairing of a representation with its dual is the official one. -/
theorem exactPairing_eq (h : Q.IsAntipode S α β) (M : Hopf.QuasiBialgebra.Rep Q) :
    Hopf.QuasiBialgebra.Rep.exactPairing h M =
      ((Published2.QuasiHopf.rightRigidCategory h).rightDual M).exact := rfl

/-- **Left duals.** Let `(S, α, β)` be an antipode of a quasi-bialgebra, where `S` is bijective. The
left duals of the finite-dimensional representations are the official ones: the dual objects, their
evaluations and their coevaluations agree. -/
theorem leftRigidCategory_eq (h : Q.IsAntipode S α β) (hS : Function.Bijective S) {T : H →ₗ[k] H}
    (one : T 1 = 1) (mul : ∀ a b : H, T (a * b) = T b * T a) (hT : ∀ a, T (S a) = a) :
    Hopf.QuasiBialgebra.Rep.leftRigidCategory h one mul hT =
      Published2.QuasiHopf.leftRigidCategory h hS := by
  obtain rfl : T = (LinearEquiv.ofBijective S hS).symm.toLinearMap :=
    LinearMap.ext fun a => by
      obtain ⟨b, rfl⟩ := hS.2 a
      exact (hT b).trans ((LinearEquiv.ofBijective S hS).symm_apply_apply b).symm
  refine congrArg (fun d => @LeftRigidCategory.mk _ _ _ d) (funext fun M => ?_)
  refine congrArg (fun p => @HasLeftDual.mk _ _ _ _ _ p) (exactPairing_ext _ _ ?_)
  exact Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

end Published2.Links.QuasiHopf

end
