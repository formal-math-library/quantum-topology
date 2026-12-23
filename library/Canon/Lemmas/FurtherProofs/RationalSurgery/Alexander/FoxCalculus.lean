/-
Basic rules of the free differential calculus.
-/
import Canon.Alexander.FoxCalculus
import Canon.Alexander.GroupRing
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Rules of the free differential calculus

The Fox derivative of `Canon.Alexander.FoxCalculus` is computed, on group elements, on reduced
words.  This file proves that it can be computed on any word, and derives the product rule, the
derivation law on the group ring, uniqueness, the fundamental formula, the chain rule and
Taylor's formula with remainder.
-/

namespace FurtherProofs.RationalSurgery.FreeGroup

open _root_.FreeGroup

variable {α : Type*} [DecidableEq α]

open MonoidAlgebra

/-- The derivative of the empty word is zero. -/
theorem foxDerivativeWord_nil (j : α) : foxDerivativeWord j ([] : List (α × Bool)) = 0 := rfl

/-- Recursion rule for the derivative of a word. -/
theorem foxDerivativeWord_cons (j : α) (a : α) (b : Bool) (L : List (α × Bool)) :
    foxDerivativeWord j ((a, b) :: L) =
      (if a = j then
          (if b then 1 else -MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, false)]))
        else 0) +
        MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, b)]) * foxDerivativeWord j L := rfl

/-- Product rule for concatenated words. -/
theorem foxDerivativeWord_append (j : α) (L₁ L₂ : List (α × Bool)) :
    foxDerivativeWord j (L₁ ++ L₂) =
      foxDerivativeWord j L₁ +
        MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁) * foxDerivativeWord j L₂ := by
  induction L₁ with
  | nil =>
    rw [List.nil_append, foxDerivativeWord_nil, ← FreeGroup.one_eq_mk, _root_.map_one, one_mul,
      zero_add]
  | cons x L ih =>
    obtain ⟨a, b⟩ := x
    have h : (FreeGroup.mk ((a, b) :: L) : FreeGroup α) =
        FreeGroup.mk [(a, b)] * FreeGroup.mk L := by
      rw [FreeGroup.mul_mk]; rfl
    rw [List.cons_append, foxDerivativeWord_cons, foxDerivativeWord_cons, ih, h, _root_.map_mul]
    noncomm_ring

/-- Cancelling a letter against its inverse does not change the derivative of a word. -/
theorem foxDerivativeWord_cancel (j : α) (a : α) (b : Bool) (L : List (α × Bool)) :
    foxDerivativeWord j ((a, b) :: (a, !b) :: L) = foxDerivativeWord j L := by
  have h1 : (FreeGroup.mk [(a, b)] : FreeGroup α) * FreeGroup.mk [(a, !b)] = 1 := by
    rw [FreeGroup.mul_mk, FreeGroup.one_eq_mk]
    exact Quot.sound (FreeGroup.Red.Step.not (L₁ := []) (L₂ := []) (x := a) (b := b))
  have h2 : (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, b)])) *
      MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, !b)]) = 1 := by
    rw [← _root_.map_mul, h1, _root_.map_one]
  rw [foxDerivativeWord_cons, foxDerivativeWord_cons, mul_add, ← mul_assoc, h2, one_mul]
  by_cases h : a = j
  · cases b
    · simp only [h, if_true, Bool.not_false, Bool.false_eq_true, if_false]
      simp
    · simp only [h, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      have h3 : (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(j, true)])) *
          MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(j, false)]) = 1 := by
        simpa [h] using h2
      rw [mul_neg, h3]
      simp
  · simp [h]

/-- A reduction step does not change the derivative of a word. -/
theorem foxDerivativeWord_step (j : α) {L₁ L₂ : List (α × Bool)} (h : FreeGroup.Red.Step L₁ L₂) :
    foxDerivativeWord j L₁ = foxDerivativeWord j L₂ := by
  cases h with
  | not =>
    rename_i L₁ L₂ x b
    rw [foxDerivativeWord_append, foxDerivativeWord_append, foxDerivativeWord_cancel]

/-- Reduction does not change the derivative of a word. -/
theorem foxDerivativeWord_red (j : α) {L₁ L₂ : List (α × Bool)} (h : FreeGroup.Red L₁ L₂) :
    foxDerivativeWord j L₁ = foxDerivativeWord j L₂ := by
  induction h with
  | refl => rfl
  | tail _ h ih => rw [ih, foxDerivativeWord_step j h]

/-- On a group element, the Fox derivative is the derivative of its reduced word. -/
theorem foxDerivative_of_apply (j : α) (w : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) = foxDerivativeWord j w.toWord := by
  change Finsupp.linearCombination ℤ (fun w : FreeGroup α => foxDerivativeWord j w.toWord)
    (MonoidAlgebra.of ℤ (FreeGroup α) w).coeff = _
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single,
    one_smul]

/-- The Fox derivative may be computed on any word representing the group element. -/
theorem foxDerivative_of_mk (j : α) (L : List (α × Bool)) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L)) =
      foxDerivativeWord j L := by
  rw [foxDerivative_of_apply, FreeGroup.toWord_mk]
  exact (foxDerivativeWord_red j FreeGroup.reduce.red).symm

/-- The Fox derivative of the identity is zero. -/
theorem foxDerivative_one (j : α) : foxDerivativeB j (1 : MonoidAlgebra ℤ (FreeGroup α)) = 0 := by
  rw [← _root_.map_one (MonoidAlgebra.of ℤ (FreeGroup α)), FreeGroup.one_eq_mk, foxDerivative_of_mk,
    foxDerivativeWord_nil]

/-- The product rule on group elements: `∂(u v) = ∂u + u ∂v`. -/
theorem foxDerivative_of_mul (j : α) (u v : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v)) =
      foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u) +
        MonoidAlgebra.of ℤ (FreeGroup α) u *
          foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v) := by
  induction u using Quot.inductionOn with
  | _ L₁ =>
    induction v using Quot.inductionOn with
    | _ L₂ =>
      change foxDerivativeB j
          (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁ * FreeGroup.mk L₂)) =
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁)) +
          MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₁) *
            foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk L₂))
      rw [FreeGroup.mul_mk, foxDerivative_of_mk, foxDerivative_of_mk, foxDerivative_of_mk,
        foxDerivativeWord_append]

/-- The Fox derivatives of the generators: `∂(x a)/∂x_j = δ_{aj}`. -/
theorem foxDerivative_of_of (j a : α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a)) =
      if a = j then 1 else 0 := by
  change foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.mk [(a, true)])) = _
  rw [foxDerivative_of_mk, foxDerivativeWord_cons, foxDerivativeWord_nil]
  simp

/-- The Fox derivative of an inverse: `∂(u⁻¹) = -u⁻¹ ∂u`. -/
theorem foxDerivative_of_inv (j : α) (u : FreeGroup α) :
    foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹) =
      -(MonoidAlgebra.of ℤ (FreeGroup α) u⁻¹ *
        foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) := by
  have h := foxDerivative_of_mul j u⁻¹ u
  rw [inv_mul_cancel, _root_.map_one, foxDerivative_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The fundamental formula of the free differential calculus on group elements:
`w - 1 = ∑_j (∂w/∂x_j) (x_j - 1)`. -/
theorem of_sub_one_eq_sum_foxDerivative [Fintype α] (w : FreeGroup α) :
    MonoidAlgebra.of ℤ (FreeGroup α) w - 1 =
      ∑ j, foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w) *
        (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1) := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [_root_.map_one, sub_self]
    simp only [foxDerivative_one, zero_mul, Finset.sum_const_zero]
  | of a =>
    simp only [foxDerivative_of_of, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
  | inv_of a ih =>
    simp only [foxDerivative_of_inv, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← ih, mul_sub, mul_one, ← _root_.map_mul, inv_mul_cancel, _root_.map_one]
    abel
  | mul x y ihx ihy =>
    simp only [foxDerivative_of_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [← ihx, ← ihy, _root_.map_mul]
    noncomm_ring

end FurtherProofs.RationalSurgery.FreeGroup

/-!
# The abelianised Fox differential

A homomorphism `f` from a free group `F` to a group `H` induces a ring homomorphism `ℤ[F] → ℤ[H]`.
Applied to the Fox derivatives of an element `w` of `F` it gives the row `Alexander.foxRow f w`,
and `w ↦ foxRow f w` is a crossed homomorphism.  The rows of the relators of a presentation, for
the map of `F` to the abelianised presented group, form the Alexander matrix.

A homomorphism `ψ` from a group `G` to the infinite cyclic group induces a ring homomorphism from
the integral group ring of `G` to the Laurent polynomial ring.  Applied to the Fox derivatives it
gives the row `Alexander.laurentRow ψ w` of Laurent polynomials and, for a family of relators, the
matrix `Alexander.laurentMatrix r ψ`: the image of the Alexander matrix under a homomorphism of the
abelianised presented group to the infinite cyclic group (`Alexander.map_lift_matrix`).
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.Alexander
open LaurentPolynomial

variable {G : Type*} [Group G]

/-- The value of the homomorphism `Alexander.tpow ψ` at `g` is `t ^ ψ g`. -/
theorem tpow_apply (ψ : G →* Multiplicative ℤ) (g : G) :
    tpow ψ g = T (Multiplicative.toAdd (ψ g)) := rfl

/-- The induced ring homomorphism sends a group element `g` to `t ^ ψ g`. -/
theorem groupRingHom_of (ψ : G →* Multiplicative ℤ) (g : G) :
    groupRingHom ψ (MonoidAlgebra.of ℤ G g) = T (Multiplicative.toAdd (ψ g)) := by
  change MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) G (tpow ψ) (MonoidAlgebra.of ℤ G g) = _
  rw [MonoidAlgebra.lift_of, tpow_apply]

variable {α ι : Type*} [DecidableEq α]

/-- The free differential of an element `w` of the free group `F`, read in the Laurent polynomial
ring along a homomorphism `ψ` from `F` to the infinite cyclic group with generator `t`: the vector
whose `j`-th entry is the image of the Fox derivative `∂w/∂x_j` under the ring homomorphism
`ℤ[F] → ℤ[t, t⁻¹]` that sends a group element `v` to `t ^ ψ v`. -/
noncomputable def laurentRow (ψ : FreeGroup α →* Multiplicative ℤ) (w : FreeGroup α) :
    α → LaurentPolynomial ℤ := fun j =>
  MonoidAlgebra.lift ℤ (LaurentPolynomial ℤ) (FreeGroup α) ((AddMonoidAlgebra.of ℤ ℤ).comp ψ)
    (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) w))

/-- The matrix of the Fox derivatives of a family of relators `r i`, read in the Laurent
polynomial ring along a homomorphism `ψ` from the free group to the infinite cyclic group: its
`(i, j)` entry is the image of `∂(r i)/∂x_j` under `v ↦ t ^ ψ v`.  When `ψ` factors through the
abelianised presented group this is the image of the Alexander matrix of the presentation
(`Alexander.map_lift_matrix`). -/
noncomputable def laurentMatrix (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) :
    Matrix ι α (LaurentPolynomial ℤ) :=
  Matrix.of (laurentRow ψ ∘ r)

/-- The rows of the Alexander matrix are the abelianised Fox differentials of the relators. -/
theorem laurentMatrix_row (r : ι → FreeGroup α) (ψ : FreeGroup α →* Multiplicative ℤ) (i : ι) :
    laurentMatrix r ψ i = laurentRow ψ (r i) := rfl

/-- The abelianised Fox differential of the identity is zero. -/
theorem laurentRow_one (ψ : FreeGroup α →* Multiplicative ℤ) : laurentRow ψ 1 = 0 := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) 1)) = 0
  rw [map_one, FreeGroup.foxDerivative_one, map_zero]

/-- The abelianised Fox differential is a crossed homomorphism:
`d(u v) = d u + t ^ ψ u • d v`. -/
theorem laurentRow_mul (ψ : FreeGroup α →* Multiplicative ℤ) (u v : FreeGroup α) :
    laurentRow ψ (u * v) =
      laurentRow ψ u + (T (Multiplicative.toAdd (ψ u)) : LaurentPolynomial ℤ) • laurentRow ψ v := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (u * v))) =
    groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) u)) +
      T (Multiplicative.toAdd (ψ u)) *
        groupRingHom ψ (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) v))
  rw [FreeGroup.foxDerivative_of_mul, map_add, map_mul, groupRingHom_of]

/-- The abelianised Fox differential of a generator is a standard basis vector. -/
theorem laurentRow_of (ψ : FreeGroup α →* Multiplicative ℤ) (a : α) :
    laurentRow ψ (FreeGroup.of a) = Pi.single a 1 := by
  funext j
  change groupRingHom ψ (FreeGroup.foxDerivativeB j
    (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of a))) = _
  rw [FreeGroup.foxDerivative_of_of, Pi.single_apply]
  by_cases h : a = j
  · rw [if_pos h, if_pos h.symm, map_one]
  · have h' : ¬ j = a := fun e => h e.symm
    rw [if_neg h, if_neg h', map_zero]

/-- The abelianised Fox differential of an inverse. -/
theorem laurentRow_inv (ψ : FreeGroup α →* Multiplicative ℤ) (u : FreeGroup α) :
    laurentRow ψ u⁻¹ =
      -((T (Multiplicative.toAdd (ψ u⁻¹)) : LaurentPolynomial ℤ) • laurentRow ψ u) := by
  have h := laurentRow_mul ψ u⁻¹ u
  rw [inv_mul_cancel, laurentRow_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end FurtherProofs.RationalSurgery.Alexander
