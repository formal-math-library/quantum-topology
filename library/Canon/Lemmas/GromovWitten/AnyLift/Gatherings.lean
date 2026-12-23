/-
Derivations applied to the sum over the gatherings of flags into vertices.
-/
import Canon.Lemmas.Combinatorics.GraphSum.Gathering

/-!
# Derivations of the sum over the gatherings

The sum over the gatherings of the elements of a multiset is the exponential of the weight of one
vertex, for the split product.  So a derivation applied to it is its split product with the
derivation applied to one vertex.  This holds for a derivation of the coefficients, for the sum of a
function over the flags, and for the change of one flag at a time; two flags more, at one vertex or
at two, are an operator of second order.

## Main results

* `GraphSum.gatheringSum_cons_cons`: the vertices of two flags.
* `GraphSum.derivation_gatheringSum`, `GraphSum.sum_map_gatheringSum`: the derivations.
-/

noncomputable section

open Finset SplitProduct

namespace GraphSum

variable {R : Type*} [CommRing R] {A : Type*}

/-- A derivation that changes one element at a time. -/
theorem sum_map_splitMul [DecidableEq A] (f : A → Multiset A → R) (g : Multiset A → R)
    (M : Multiset A) :
    (M.map fun k => splitMul (f k) g (M.erase k)).sum =
      splitMul (fun S => (S.map fun k => f k (S.erase k)).sum) g M := by
  induction M using Multiset.induction_on generalizing f g with
  | empty => simp
  | cons a M ih =>
    have h : ∀ (S : Multiset A) (F : A → Multiset A → R),
        ((a ::ₘ S).map fun k => F k ((a ::ₘ S).erase k)).sum =
          F a S + (S.map fun k => F k (a ::ₘ S.erase k)).sum := fun S F => by
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
      exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun k hk => by
        rw [Multiset.erase_cons_tail_of_mem hk]))
    rw [h M fun k => splitMul (f k) g, splitMul_cons]
    simp only [splitMul_cons, h, splitMul_add_left, Multiset.sum_map_add]
    rw [ih f fun e => g (a ::ₘ e), ih (fun k e => f k (a ::ₘ e)) g]
    ring

/-- The split product with a function that vanishes off the empty multiset. -/
theorem splitMul_ite_zero [∀ S : Multiset A, Decidable (S = 0)] (r : R) (g : Multiset A → R)
    (M : Multiset A) : splitMul (fun S => if S = 0 then r else 0) g M = r * g M := by
  induction M using Multiset.induction_on generalizing g with
  | empty => simp
  | cons a M ih =>
    rw [splitMul_cons, ih]
    simp [splitMul, Multiset.cons_ne_zero]

variable [Algebra ℚ R] {φ : Multiset A → R} (hφ : φ 0 = 0)
include hφ

/-- **The vertices of two flags**, which may be one. -/
theorem gatheringSum_cons_cons (a b : A) (M : Multiset A) :
    gatheringSum φ (a ::ₘ b ::ₘ M) =
      splitMul (fun S => φ (a ::ₘ b ::ₘ S) +
        splitMul (fun T => φ (a ::ₘ T)) (fun T => φ (b ::ₘ T)) S) (gatheringSum φ) M := by
  rw [gatheringSum_cons hφ, splitMul_cons, splitMul_add_left, add_comm]
  congr 1
  rw [show splitMul (fun S => splitMul (fun T => φ (a ::ₘ T)) (fun T => φ (b ::ₘ T)) S)
    (gatheringSum φ) M = _ from splitMul_assoc _ _ _ M]
  exact splitMul_congr (fun _ _ => rfl) fun e _ => gatheringSum_cons hφ b e

/-- **The change of one flag at a time**, with a factor, is a derivation. -/
theorem sum_map_gatheringSum [DecidableEq A] (c : A → R) (ρ : A → A) (M : Multiset A) :
    (M.map fun k => c k * gatheringSum φ (ρ k ::ₘ M.erase k)).sum =
      splitMul (fun S => (S.map fun k => c k * φ (ρ k ::ₘ S.erase k)).sum) (gatheringSum φ) M := by
  rw [← sum_map_splitMul fun k S => c k * φ (ρ k ::ₘ S)]
  exact congrArg _ (Multiset.map_congr rfl fun k _ => by
    rw [gatheringSum_cons hφ, splitMul_const_mul_left])

/-- The sum of a function over the flags is a derivation. -/
theorem sum_mul_gatheringSum (c : A → R) (M : Multiset A) :
    (M.map c).sum * gatheringSum φ M =
      splitMul (fun S => (S.map c).sum * φ S) (gatheringSum φ) M := by
  classical
  have h : ∀ (S : Multiset A) (f : Multiset A → R),
      (S.map fun k => c k * f (k ::ₘ S.erase k)).sum = (S.map c).sum * f S := fun S f => by
    rw [← Multiset.sum_map_mul_right]
    exact congrArg _ (Multiset.map_congr rfl fun k hk => by rw [Multiset.cons_erase hk])
  simpa only [id, h] using sum_map_gatheringSum hφ c id M

/-- **A derivation of the coefficients.** -/
theorem derivation_gatheringSum {E : Type*} [FunLike E R R] [AddMonoidHomClass E R R] (D : E)
    (hD : ∀ x y, D (x * y) = x • D y + y • D x) (M : Multiset A) :
    D (gatheringSum φ M) = splitMul (fun S => D (φ S)) (gatheringSum φ) M := by
  have hsplit : ∀ (f g : Multiset A → R) (M : Multiset A), D (splitMul f g M) =
      splitMul (fun S => D (f S)) g M + splitMul f (fun S => D (g S)) M := fun f g M => by
    simp only [splitMul, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_add]
    refine congrArg _ (Multiset.map_congr rfl fun p _ => ?_)
    simp only [Function.comp_apply, hD, smul_eq_mul]
    ring
  have h1 : D 1 = 0 := by simpa using hD 1 1
  induction hn : M.card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    induction M using Multiset.induction_on with
    | empty => simp [hφ, h1]
    | cons a M _ =>
      rw [gatheringSum_cons hφ, hsplit, splitMul_cons, add_comm]
      congr 1
      rw [splitMul_congr (f' := fun S => φ (a ::ₘ S)) (fun _ _ => rfl) fun e he =>
        ih e.card (by
          have := Multiset.card_le_card he
          rw [← hn, Multiset.card_cons]
          omega) e rfl, splitMul_left_comm]
      exact splitMul_congr (fun _ _ => rfl) fun e _ => (gatheringSum_cons hφ a e).symm

end GraphSum
