/-
The average over all permutations of the products of Chebyshev polynomials over the cycles.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.Skein.Chebyshev

/-!
# The average of the Chebyshev polynomials of the cycles

For a permutation `σ` of `k` letters let `T_σ` be the product over the cycles of `σ`, fixed
points included, of the Chebyshev polynomials `T_l`, where `l` is the length of the cycle and
`T_0 = 2`, `T_1 = z`, `T_(n+1) = z T_n - T_(n-1)`.  The sum of the polynomials `T_σ` over the
`k!` permutations is `k! U_k`, where `U_0 = 1`, `U_1 = z`, `U_(n+1) = z U_n - U_(n-1)`.

For `z = x + y` with `x y = 1` one has `T_l = x ^ l + y ^ l`, so `T_σ` is the sum over the
colourings of the letters with two colours that are constant on the cycles of `σ` of the product
of `x` over the letters of the first colour and of `y` over the others.  A colouring with `a`
letters of the first colour is constant on the cycles of `a! (k - a)!` permutations.

## Main results

* `FurtherNotions.sum_perm_prod_cycles_chebyshev`: the identity.
-/

open Polynomial Equiv Finset

namespace FurtherNotions

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The value of the Chebyshev polynomial `U_n` at `x + y`, where `x y = 1`. -/
theorem eval_S_add_of_mul_eq_one {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (n : ℕ) :
    (Chebyshev.S R n).eval (x + y) = ∑ a ∈ range (n + 1), x ^ a * y ^ (n - a) := by
  have hs : ∀ m, ∑ a ∈ range (m + 2), x ^ a * y ^ (m + 1 - a) =
      x ^ (m + 1) + y * ∑ a ∈ range (m + 1), x ^ a * y ^ (m - a) := by
    intro m
    rw [sum_range_succ, mul_sum, add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun a ha => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (mem_range.1 ha)), pow_succ]
      ring
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [sum_range_succ, add_comm]
  | more n h0 h1 =>
    have e : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e, Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, ← e1, h0, h1, hs (n + 1), hs n]
    linear_combination (∑ a ∈ range (n + 1), x ^ a * y ^ (n - a)) * h

omit [Fintype α] [DecidableEq α] in
/-- A function which does not change under `σ` is constant on the cycles of `σ`. -/
theorem eq_of_sameCycle {β : Type*} {σ : Perm α} {f : α → β} (hf : f ∘ σ = f) {a b : α}
    (h : σ.SameCycle a b) : f a = f b := by
  have h1 : ∀ c, f (σ c) = f c := congrFun hf
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_one_add, Perm.mul_apply, h1, ih]
  | pred n ih =>
    rw [ih, ← h1 ((σ ^ (-(n : ℤ) - 1)) a), ← Perm.mul_apply, ← zpow_one_add]
    congr 3
    ring

/-- For `x y = 1` the product over the cycles of `σ`, the fibres of `q`, of the values
`T_l (x + y)` is the sum, over the colourings of the letters that are constant on the cycles, of
the products of `x` over the letters of the first colour and of `y` over the others. -/
theorem prod_cycles_eval_chebyshev {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {x y : R}
    (h : x * y = 1) (σ : Perm α) (q : α → ι) (hq : Function.Surjective q)
    (hσ : ∀ a b, q a = q b ↔ σ.SameCycle a b) :
    ∏ i, (Chebyshev.C R ((Fintype.card {a // q a = i} : ℕ) : ℤ)).eval (x + y) =
      ∑ f ∈ univ.filter fun f : α → Bool => f ∘ σ = f, ∏ a, if f a then x else y := by
  have h1 : ∀ i, (Chebyshev.C R ((Fintype.card {a // q a = i} : ℕ) : ℤ)).eval (x + y) =
      ∑ b : Bool, (if b then x else y) ^ Fintype.card {a // q a = i} := fun i => by
    rw [Chebyshev.eval_C_add_of_mul_eq_one h]
    simp
  have h2 : ∀ f : α → Bool, f ∘ σ = f → ∀ a, f (hq (q a)).choose = f a := fun f hf a =>
    eq_of_sameCycle hf ((hσ _ _).1 (hq (q a)).choose_spec)
  simp_rw [h1]
  rw [Fintype.prod_sum]
  refine (Finset.sum_bij (fun f _ => fun i => f (hq i).choose) (fun f _ => mem_univ _)
    ?_ ?_ ?_).symm
  · intro f hf g hg e
    funext a
    rw [← h2 f (mem_filter.1 hf).2, ← h2 g (mem_filter.1 hg).2]
    exact congrFun e (q a)
  · intro g _
    have hg : (g ∘ q) ∘ σ = g ∘ q := funext fun a =>
      congrArg g ((hσ _ _).2 (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl σ a)))
    refine ⟨g ∘ q, mem_filter.2 ⟨mem_univ _, hg⟩, funext fun i => ?_⟩
    exact congrArg g (hq i).choose_spec
  · intro f hf
    rw [← Finset.prod_fiberwise univ q]
    refine prod_congr rfl fun i _ => ?_
    rw [prod_congr rfl fun a ha => by
      rw [← h2 f (mem_filter.1 hf).2 a, (mem_filter.1 ha).2], prod_const, Fintype.card_subtype]

/-- The sum over all permutations `σ` of the products over the colourings with two colours that are
constant on the cycles of `σ`. -/
theorem sum_perm_sum_colourings {R : Type*} [CommRing R] (x y : R) :
    ∑ σ : Perm α, ∑ f ∈ univ.filter fun f : α → Bool => f ∘ σ = f, (∏ a, if f a then x else y) =
      (Fintype.card α).factorial •
        ∑ a ∈ range (Fintype.card α + 1), x ^ a * y ^ (Fintype.card α - a) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  have h1 : ∀ f : α → Bool, (∑ σ : Perm α, if f ∘ σ = f then (∏ a, if f a then x else y) else 0) =
      (((univ.filter fun a => f a = true).card).factorial *
        (Fintype.card α - (univ.filter fun a => f a = true).card).factorial) •
        (x ^ (univ.filter fun a => f a = true).card *
          y ^ (Fintype.card α - (univ.filter fun a => f a = true).card)) := by
    intro f
    have hc : (univ.filter fun a => ¬ f a = true).card =
        Fintype.card α - (univ.filter fun a => f a = true).card := by
      rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := univ)
        (fun a => f a = true), Nat.add_sub_cancel_left]
    rw [← sum_filter, sum_const, ← Fintype.card_subtype, DomMulAct.stabilizer_card,
      Fintype.prod_bool, Fintype.card_subtype, Fintype.card_subtype, prod_ite, prod_const,
      prod_const, hc]
    simp only [Bool.not_eq_true] at hc
    rw [hc]
  rw [sum_congr rfl fun f _ => h1 f]
  have h2 := Finset.sum_powerset_apply_card (fun m => ((m.factorial *
    (Fintype.card α - m).factorial) • (x ^ m * y ^ (Fintype.card α - m))))
    (x := (univ : Finset α))
  rw [Finset.card_univ] at h2
  trans ∑ s ∈ (univ : Finset α).powerset, ((s.card.factorial *
    (Fintype.card α - s.card).factorial) • (x ^ s.card * y ^ (Fintype.card α - s.card)))
  · refine sum_bij (fun f _ => univ.filter fun a => f a = true) (fun f _ => by simp) ?_ ?_
      fun f _ => rfl
    · intro f _ g _ e
      funext a
      have := congrArg (fun s => a ∈ s) e
      simpa using this
    · intro s _
      exact ⟨fun a => decide (a ∈ s), mem_univ _, by ext a; simp⟩
  · rw [h2, smul_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [smul_smul, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (mem_range.1 hm))]

/-- **The average of the Chebyshev polynomials of the cycles.**  For each permutation `σ` of a
finite set of `k` letters let `q σ` be a map whose fibres are the cycles of `σ`, fixed points
included.  The sum over the `k!` permutations of the products of the polynomials `T_l`, for `l` the
lengths of the cycles, is `k! U_k`. -/
theorem sum_perm_prod_cycles_chebyshev {ι : Perm α → Type*} [∀ σ, Fintype (ι σ)]
    [∀ σ, DecidableEq (ι σ)] (q : ∀ σ, α → ι σ) (hq : ∀ σ, Function.Surjective (q σ))
    (hσ : ∀ σ a b, q σ a = q σ b ↔ σ.SameCycle a b) :
    ∑ σ, ∏ i, Chebyshev.C ℤ ((Fintype.card {a // q σ a = i} : ℕ) : ℤ) =
      (Fintype.card α).factorial • Chebyshev.S ℤ (Fintype.card α : ℕ) := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  refine Polynomial.eq_of_infinite_eval_eq _ _ (((Set.Ioi_infinite (1 : ℝ)).image
    (f := fun x => x + x⁻¹) fun x hx y hy e => ?_).mono ?_)
  · have hx0 : (1 : ℝ) < x := hx
    have hy0 : (1 : ℝ) < y := hy
    have e' : x + x⁻¹ = y + y⁻¹ := e
    have hx1 : x ≠ 0 := by positivity
    have hy1 : y ≠ 0 := by positivity
    have h1 : (x - y) * (x * y - 1) = 0 := by
      field_simp at e'
      linear_combination e'
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · nlinarith
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := (zero_lt_one.trans (show (1 : ℝ) < x from hx)).ne'
    have h := mul_inv_cancel₀ hx0
    change eval _ _ = eval _ _
    simp only [Polynomial.map_sum, Polynomial.map_prod, Chebyshev.map_C, eval_finsetSum, eval_prod]
    rw [sum_congr rfl fun σ _ => prod_cycles_eval_chebyshev h σ (q σ) (hq σ) (hσ σ),
      sum_perm_sum_colourings, ← eval_S_add_of_mul_eq_one h, nsmul_eq_mul, nsmul_eq_mul,
      Polynomial.map_mul, Polynomial.map_natCast, Chebyshev.map_S, eval_mul, eval_natCast]

end FurtherNotions
