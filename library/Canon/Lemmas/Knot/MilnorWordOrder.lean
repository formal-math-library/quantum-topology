/-
The order of the letters of a word of loops, for Milnor's μ-invariants.
-/
import Canon.Lemmas.Knot.MilnorGreatCircle
import Canon.Lemmas.Knot.MilnorSecondOrder
import Mathlib.Algebra.Group.Opposite

/-!
# The order of the letters of a word of loops

In Mathlib's fundamental group `g * h` runs along `h` first, so a word of loops read from left to
right is evaluated in the opposite group: it is `(FreeGroup.lift (MulOpposite.op ∘ f) w).unop`.

## Main results

* `FreeGroup.unop_lift_op_reverse`: on the reversed word this is `FreeGroup.lift f w`.
* `FreeGroup.map_unop_lift_op_eq_lift_single`: in a commutative group the order does not matter.
* `FreeGroup.unop_lift_op_fin_one`: nor does it for a word in one letter.
* `HeisenbergInt.wordCoeff_pair_eq_neg_unop`: read from left to right in the Heisenberg group, a
  word with vanishing first two coordinates has minus the coefficient of `X_i X_j` as the third.
* `Knot.Link.exists_unop_lift_inv_mul_mem_lowerCentralSeries`: meridians generate the group of a
  link modulo each term of its lower central series, also for this order.
-/

open scoped Manifold
open Metric GradedCompletion FreeAlgebra

namespace FreeGroup

variable {X G : Type*} [Group G]

/-- The reversed word, evaluated from left to right, is the word evaluated in the group. -/
theorem unop_lift_op_reverse (f : X → G) (w : FreeGroup X) :
    (lift (fun x => MulOpposite.op (f x))
      (lift (fun x => MulOpposite.op (of x)) w).unop).unop = lift f w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp
  | inv_of x ih => simp
  | mul v w hv hw =>
    rw [_root_.map_mul, MulOpposite.unop_mul, _root_.map_mul, MulOpposite.unop_mul, hv, hw, _root_.map_mul]

/-- In a commutative group the order of the letters of a word does not matter. -/
theorem map_unop_lift_op_eq_lift_single [DecidableEq X] (mer : X → G)
    (ψ : G →* Multiplicative (X → ℤ))
    (hψ : ∀ j, ψ (mer j) = Multiplicative.ofAdd (Pi.single j (1 : ℤ))) (w : FreeGroup X) :
    ψ (lift (fun x => MulOpposite.op (mer x)) w).unop =
      lift (fun j : X => Multiplicative.ofAdd (Pi.single j (1 : ℤ) : X → ℤ)) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [hψ]
  | inv_of x ih => simp [hψ]
  | mul v w hv hw =>
    rw [_root_.map_mul, MulOpposite.unop_mul, _root_.map_mul, hv, hw, _root_.map_mul, mul_comm]

/-- A word in one letter has the same value in both orders. -/
theorem unop_lift_op_fin_one (f : Fin 1 → G) (w : FreeGroup (Fin 1)) :
    (lift (fun x => MulOpposite.op (f x)) w).unop = lift f w := by
  obtain ⟨e, rfl⟩ := exists_eq_zpow_of_fin_one w
  simp

/-- A homomorphism takes the value of a word read from left to right to the value of the word
read from left to right. -/
theorem map_unop_lift_op {H : Type*} [Group H] (Θ : G →* H) (f : X → G) (w : FreeGroup X) :
    Θ (lift (fun x => MulOpposite.op (f x)) w).unop =
      (lift (fun x => MulOpposite.op (Θ (f x))) w).unop := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp
  | inv_of x ih => simp
  | mul v w hv hw =>
    rw [_root_.map_mul, MulOpposite.unop_mul, _root_.map_mul, hv, hw, _root_.map_mul,
      MulOpposite.unop_mul]

end FreeGroup

namespace HeisenbergInt

variable {X : Type*} [DecidableEq X]

/-- Let `h` send `x_i` to `(1, 0, *)`, `x_j` to `(0, 1, *)` and the other letters to the unit.
If the word `w`, read from left to right, goes to an element with vanishing first two
coordinates, its third coordinate is minus the coefficient of `X_i X_j` in the expansion of
`w`: reading from left to right exchanges `x_i x_j` and `x_j x_i`. -/
theorem wordCoeff_pair_eq_neg_unop {i j : X} (hij : i ≠ j) (h : X → HeisenbergInt)
    (hi : (h i).a = 1 ∧ (h i).b = 0) (hj : (h j).a = 0 ∧ (h j).b = 1)
    (hk : ∀ x, x ≠ i → x ≠ j → h x = 1) (w : FreeGroup X)
    (ha : (FreeGroup.lift (fun x => MulOpposite.op (h x)) w).unop.a = 0)
    (hb : (FreeGroup.lift (fun x => MulOpposite.op (h x)) w).unop.b = 0) :
    wordCoeff ℤ [i, j] (FreeGroup.magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) =
      -(FreeGroup.lift (fun x => MulOpposite.op (h x)) w).unop.c := by
  -- `(a, b, c) ↦ (a, b, a b - c)` reverses products
  let τ : HeisenbergInt → HeisenbergInt := fun g => ⟨g.a, g.b, g.a * g.b - g.c⟩
  have hτ : ∀ g g' : HeisenbergInt, τ (g * g') = τ g' * τ g := fun g g' => by
    ext <;> simp only [τ, mul_a, mul_b, mul_c] <;> ring
  let T : HeisenbergIntᵐᵒᵖ →* HeisenbergInt := MonoidHom.mk' (fun g => τ g.unop) fun g g' => by
    simp only [MulOpposite.unop_mul, hτ]
  have e : FreeGroup.lift (fun x => τ (h x)) w =
      τ (FreeGroup.lift (fun x => MulOpposite.op (h x)) w).unop := by
    have : T.comp (FreeGroup.lift fun x => MulOpposite.op (h x)) =
        FreeGroup.lift fun x => τ (h x) :=
      FreeGroup.ext_hom _ _ fun x => by simp [T]
    exact (DFunLike.congr_fun this w).symm
  rw [FreeGroup.wordCoeff_pair_magnus_eq_of_lift hij (fun x => τ (h x))
    (by simp [τ, hi.1, hi.2]) (by simp [τ, hj.1, hj.2])
    (fun x hxi hxj => by ext <;> simp [τ, hk x hxi hxj, one_a, one_b, one_c])
    w (by rw [e]; exact ha) (by rw [e]; exact hb), e]
  simp only [τ, ha, zero_mul, zero_sub]

end HeisenbergInt

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Meridians generate the group of a link modulo each term of its lower central series: some
word, read from left to right, is congruent to a given element. -/
theorem exists_unop_lift_inv_mul_mem_lowerCentralSeries {x : L.complement}
    (mer : Fin n → FundamentalGroup L.complement x) (hmer : ∀ i, L.IsMeridian i (mer i))
    (g : FundamentalGroup L.complement x) (r : ℕ) :
    ∃ w : FreeGroup (Fin n), (FreeGroup.lift (fun i => MulOpposite.op (mer i)) w).unop⁻¹ * g ∈
      (⊤ : Subgroup (FundamentalGroup L.complement x)).lowerCentralSeries r := by
  obtain ⟨w, hw⟩ := L.exists_lift_inv_mul_mem_lowerCentralSeries mer hmer g r
  exact ⟨_, by rwa [FreeGroup.unop_lift_op_reverse]⟩

end Knot.Link
