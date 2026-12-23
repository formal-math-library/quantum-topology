/-
Symmetric Hamiltonian algebras and actions of the semidirect product.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Permuting the factors of a power of a group

The permutations of a finite set `α` act on the power `G^α` of a group.  An action of them on a
Hamiltonian algebra of `G^α` that permutes the actions of the factors is the same as an action of
the semidirect product of the permutations and `G^α`.

## Main results

* `HamiltonianAlgebra.isSymmetric_iff_semidirectProduct`: a Hamiltonian algebra is symmetric exactly
  when the action of `G^α` extends to one of the semidirect product by Poisson automorphisms, the
  permutations moving the comoment maps.
-/

noncomputable section

open WithConv ComplementaryLemmas.GroupSchemeAction

namespace SemidirectProduct

variable {α N M : Type*} [DecidableEq α] [Group N] [Group M]

/-- A permutation moves an element of one factor of a power to the factor in its place. -/
theorem mulAutArrow_perm_mulSingle (p : Equiv.Perm α) (i : α) (n : N) :
    mulAutArrow p (Pi.mulSingle i n : α → N) = Pi.mulSingle (p i) n := by
  funext j
  change (Pi.mulSingle i n : α → N) (p.symm j) = _
  rcases eq_or_ne j (p i) with rfl | h
  · rw [Equiv.symm_apply_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne fun h' ↦ h (p.symm_apply_eq.1 h')]

/-- Commuting homomorphisms from the factors of a power, permuted by elements of the target, give a
homomorphism from the semidirect product of the permutations and the power. -/
theorem exists_lift_perm [Finite α] (τ : α → N →* M)
    (hτ : Pairwise fun i j ↦ ∀ x y, Commute (τ i x) (τ j y)) (σ : Equiv.Perm α →* M)
    (h : ∀ p i n, σ p * τ i n = τ (p i) n * σ p) (S : Submonoid M) (hS : ∀ i n, τ i n ∈ S)
    (hS' : ∀ p, σ p ∈ S) :
    ∃ ρ : (α → N) ⋊[mulAutArrow] Equiv.Perm α →* M, (∀ s, ρ s ∈ S) ∧
      (∀ i n, ρ (inl (Pi.mulSingle i n)) = τ i n) ∧ ∀ p, ρ (inr p) = σ p := by
  cases nonempty_fintype α
  have hθ (i : α) (n : N) : MonoidHom.noncommPiCoprod τ hτ (Pi.mulSingle i n) = τ i n :=
    MonoidHom.noncommPiCoprod_mulSingle (N := fun _ ↦ N) τ i n
  refine ⟨lift (MonoidHom.noncommPiCoprod τ hτ) σ fun p ↦ MonoidHom.pi_ext fun i n ↦ ?_,
    fun s ↦ S.mul_mem (S.noncommProd_mem _ _ (fun _ _ _ _ h ↦ hτ h _ _) fun i _ ↦ hS i _) (hS' _),
    fun i n ↦ (lift_inl ..).trans (hθ i n), fun p ↦ lift_inr ..⟩
  change MonoidHom.noncommPiCoprod τ hτ (mulAutArrow p (Pi.mulSingle i n)) =
    σ p * MonoidHom.noncommPiCoprod τ hτ (Pi.mulSingle i n) * (σ p)⁻¹
  rw [mulAutArrow_perm_mulSingle, hθ, hθ, eq_mul_inv_iff_mul_eq, h]

end SemidirectProduct

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} {α : Type}

/-- The Hamiltonian algebra `X` of `G^α`, for a finite set `α`, is symmetric exactly when the
semidirect product of the permutations of `α` and `G^α` acts on it by Poisson automorphisms, the
factors acting as before and the permutations moving the comoment maps. -/
theorem isSymmetric_iff_semidirectProduct [Finite α] [DecidableEq α]
    (X : HamiltonianAlgebra fun _ : α ↦ G) :
    X.IsSymmetric ↔ ∃ ρ : (α → WithConv G.Point) ⋊[mulAutArrow] Equiv.Perm α →*
        (X.carrier ≃ₐ[ℂ] X.carrier),
      (∀ s a b, ρ s (X.poisson.bracket a b) = X.poisson.bracket (ρ s a) (ρ s b)) ∧
      (∀ i g a, ρ (.inl (Pi.mulSingle i (toConv g))) a = (X.action i).act g a) ∧
      ∀ p i ξ, ρ (.inr p) ((X.action i).comoment ξ) = (X.action (p i)).comoment ξ := by
  constructor
  · rintro ⟨σ, hσ, hact, hcom⟩
    obtain ⟨ρ, hρ, hleft, hright⟩ := SemidirectProduct.exists_lift_perm
      (fun i ↦ automorphisms (X.action i).isAlgebraCoaction)
      (fun i j hij g h ↦ AlgEquiv.ext fun a ↦ X.act_comm i j hij g.ofConv h.ofConv a) σ
      (fun p i g ↦ AlgEquiv.ext fun a ↦ hact p i g.ofConv a)
      { carrier := {e | ∀ a b, e (X.poisson.bracket a b) = X.poisson.bracket (e a) (e b)}
        one_mem' := fun _ _ ↦ rfl
        mul_mem' := fun {e f} he hf a b ↦ (congrArg e (hf a b)).trans (he _ _) }
      (fun i g a b ↦ (X.action i).act_bracket_apply g.ofConv a b) hσ
    exact ⟨ρ, hρ, fun i g a ↦ AlgEquiv.congr_fun (hleft i _) a, fun p i ξ ↦ by rw [hright, hcom]⟩
  · rintro ⟨ρ, hρ, hact, hcom⟩
    refine ⟨ρ.comp SemidirectProduct.inr, fun p ↦ hρ _, fun p i g a ↦ ?_, hcom⟩
    rw [← hact, ← hact, MonoidHom.comp_apply, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply,
      ← map_mul, ← map_mul, ← SemidirectProduct.mulAutArrow_perm_mulSingle,
      SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]

end HamiltonianAlgebra
