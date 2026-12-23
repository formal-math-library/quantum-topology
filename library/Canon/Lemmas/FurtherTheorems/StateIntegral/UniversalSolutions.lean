/-
The solutions of the q-difference equations of the figure-eight knot are combinations of two with
Laurent polynomials as values.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEight
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Universal solutions of the equations of the figure-eight knot

As functions of the parameters `l` alone the solutions of the q-difference equations of the
figure-eight knot are those of two equations of first order.  They are the same combinations of two
of their values for all `q`, with Laurent polynomials in `q` as coefficients.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.exists_polynomials`: the universal solutions.
* `FurtherTheorems.StateIntegral.FigureEight.Equations.eq_evalAt`: every solution is a combination of
  them.
-/

noncomputable section

open LaurentPolynomial

namespace FurtherTheorems.StateIntegral.FigureEight

/-- The two equations of first order for functions of the parameters `l`, with `t n` for `q ^ n`. -/
def Equations {R : Type*} [CommRing R] (t : ℤ → R) (y : (Bool → ℤ) → R) : Prop :=
  (∀ a b, y (pair a b) - y (pair (a + 1) b) = -t (a + 1) * y (pair (a + 1) (b + 1))) ∧
    ∀ a b, y (pair a b) - y (pair a (b + 1)) = -t (b + 1) * y (pair (a + 1) (b + 1))

variable {K : Type*} [Field K] {q : K}

/-- There is a solution with given values at two points.  Its other values are in every ring that
contains these and the powers of `q`. -/
theorem exists_equations (hq : q ≠ 0) (a b : K) : ∃ y : (Bool → ℤ) → K, Equations (q ^ ·) y ∧
    y (pair 0 0) = a ∧ y (pair 1 0) = b ∧ ∀ S : Subring K, a ∈ S → b ∈ S → (∀ n : ℤ, q ^ n ∈ S) →
      ∀ l, y l ∈ S := by
  obtain ⟨f, h0, h1, hf⟩ := exists_sequence q a b
  obtain ⟨R, hR, h⟩ := exists_lines hq (f := f) fun m => by
    linear_combination hf m + (f (m + 1) - f m) * zpow_zero q
  have hu (n m : ℤ) : R (n + 1) m = -q ^ (-m) * (R n (m - 1) - R n m) := congrFun (h n).2 m
  have hd (n m : ℤ) : R n m = R (n + 1) m - q ^ (n + 1) * R (n + 1) (m + 1) := by
    rw [(h n).2]
    exact (congrFun (down_up hq (h n).1) m).symm
  refine ⟨fun l => R (l true) (l false), ⟨fun m n => ?_, fun m n => ?_⟩, ?_, ?_,
    fun S ha hb hS => ?_⟩
  · have := hu n (m + 1)
    have h0 := zpow_ne_zero (m + 1) hq
    rw [zpow_neg, add_sub_cancel_right] at this
    simp [this, h0]
  · simp [hd n m]
  · simp [hR, h0]
  · simp [hR, h1]
  · have key (m : ℤ) : f m ∈ S ∧ f (m + 1) ∈ S := by
      refine int_induction (P := fun m => f m ∈ S ∧ f (m + 1) ∈ S) ⟨h0 ▸ ha, h1 ▸ hb⟩
        (fun m ih => ⟨ih.2, ?_⟩) (fun m ih => ⟨?_, ih.1⟩) m
      · have := hf (m + 1)
        rw [add_sub_cancel_right] at this
        rw [show f (m + 1 + 1) = (2 - q ^ (m + 1)) * f (m + 1) - f m by linear_combination this]
        exact S.sub_mem (S.mul_mem (S.sub_mem (ofNat_mem S 2) (hS _)) ih.2) ih.1
      · have := hf (m + 1)
        rw [add_sub_cancel_right] at this
        rw [show f m = (2 - q ^ (m + 1)) * f (m + 1) - f (m + 1 + 1) by linear_combination this]
        exact S.sub_mem (S.mul_mem (S.sub_mem (ofNat_mem S 2) (hS _)) ih.1) ih.2
    refine fun l => int_induction (P := fun n => ∀ m, R n m ∈ S) (fun m => hR ▸ (key m).1)
      (fun n ih m => ?_) (fun n ih m => ?_) (l true) (l false)
    · rw [hu]
      exact S.mul_mem (S.neg_mem (hS _)) (S.sub_mem (ih _) (ih _))
    · rw [hd]
      exact S.sub_mem (ih _) (S.mul_mem (hS _) (ih _))

/-- A solution that vanishes at two points is zero. -/
theorem Equations.eq_zero (hq : q ≠ 0) {y : (Bool → ℤ) → K} (hy : Equations (q ^ ·) y)
    (h0 : y (pair 0 0) = 0) (h1 : y (pair 1 0) = 0) : y = 0 := by
  obtain ⟨e1, e2⟩ := hy
  simp only at e1 e2
  have step (m : ℤ) : y (pair (m + 1 + 1) 0) - (2 - q ^ (m + 1)) * y (pair (m + 1) 0) +
      y (pair m 0) = 0 := by
    have a := e1 m 0
    have b := e1 (m + 1) 0
    have c := e2 (m + 1) 0
    rw [zero_add] at a b c
    rw [zpow_add_one₀ hq (m + 1)] at b
    rw [zpow_one] at c
    linear_combination a - b + q ^ (m + 1) * c
  have line (m : ℤ) : y (pair m 0) = 0 ∧ y (pair (m + 1) 0) = 0 := by
    refine int_induction (P := fun m => y (pair m 0) = 0 ∧ y (pair (m + 1) 0) = 0) ⟨h0, h1⟩
      (fun m ih => ⟨ih.2, ?_⟩) (fun m ih => ⟨?_, ih.1⟩) m
    · simpa only [ih.1, ih.2, mul_zero, sub_zero, add_zero] using step m
    · simpa only [ih.1, ih.2, mul_zero, sub_zero, zero_add] using step m
  funext l
  rw [← pair_eta l]
  refine int_induction (P := fun n => ∀ m, y (pair m n) = 0) (fun m => (line m).1)
    (fun n ih m => ?_) (fun n ih m => ?_) (l true) (l false)
  · have := e1 (m - 1) n
    rw [ih, ih, sub_zero, sub_add_cancel, zero_eq_mul] at this
    exact this.resolve_left (neg_ne_zero.2 (zpow_ne_zero _ hq))
  · have := e2 m n
    rwa [ih, ih, mul_zero, sub_zero] at this

/-- **Universal solutions**: every solution is a combination of two, whose values are Laurent
polynomials in `q`. -/
theorem exists_polynomials : ∃ P : Fin 2 → (Bool → ℤ) → ℂ[T;T⁻¹], (∀ i, Equations T (P i)) ∧
    P 0 (pair 0 0) = 1 ∧ P 0 (pair 1 0) = 0 ∧ P 1 (pair 0 0) = 0 ∧ P 1 (pair 1 0) = 1 := by
  let ψ := algebraMap ℂ[T;T⁻¹] (FractionRing ℂ[T;T⁻¹])
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  have h0 : ψ (T 1) ≠ 0 := fun h => (isUnit_T 1).ne_zero (hψ (h.trans (map_zero ψ).symm))
  have hT (n : ℤ) : ψ (T 1) ^ n = ψ (T n) := by
    refine int_induction (P := fun n => ψ (T 1) ^ n = ψ (T n)) (by simp) (fun n ih => ?_)
      (fun n ih => mul_right_cancel₀ h0 ?_) n
    · rw [zpow_add_one₀ h0, ih, T_add, map_mul]
    · rw [← zpow_add_one₀ h0, ih, T_add, map_mul]
  have h (a b : ℂ[T;T⁻¹]) : ∃ P, Equations T P ∧ P (pair 0 0) = a ∧ P (pair 1 0) = b := by
    obtain ⟨y, hy, h0, h1, h⟩ := exists_equations h0 (ψ a) (ψ b)
    choose P hP using h ψ.range ⟨a, rfl⟩ ⟨b, rfl⟩ fun n => ⟨_, (hT n).symm⟩
    refine ⟨P, ⟨fun m n => hψ ?_, fun m n => hψ ?_⟩, hψ ((hP _).trans h0), hψ ((hP _).trans h1)⟩
    · have := hy.1 m n
      simp only [hT] at this
      rw [map_sub, map_mul, map_neg, hP, hP, hP, this]
    · have := hy.2 m n
      simp only [hT] at this
      rw [map_sub, map_mul, map_neg, hP, hP, hP, this]
  obtain ⟨P, hP, h0, h1⟩ := h 1 0
  obtain ⟨Q, hQ, h0', h1'⟩ := h 0 1
  exact ⟨![P, Q], Fin.forall_fin_two.2 ⟨hP, hQ⟩, h0, h1, h0', h1'⟩

/-- The value at `q` of a Laurent polynomial. -/
def evalAt [Algebra ℂ K] (hq : q ≠ 0) : ℂ[T;T⁻¹] →+* K :=
  eval₂ (algebraMap ℂ K) (Units.mk0 q hq)

theorem evalAt_C [Algebra ℂ K] (hq : q ≠ 0) (c : ℂ) : evalAt hq (C c) = algebraMap ℂ K c :=
  eval₂_C ..

theorem evalAt_T [Algebra ℂ K] (hq : q ≠ 0) (n : ℤ) : evalAt hq (T n) = q ^ n := by
  rw [evalAt, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- **Every solution is a combination of the universal ones**. -/
theorem Equations.eq_evalAt [Algebra ℂ K] (hq : q ≠ 0) {P : Fin 2 → (Bool → ℤ) → ℂ[T;T⁻¹]}
    (hP : ∀ i, Equations T (P i)) (h₀₀ : P 0 (pair 0 0) = 1) (h₀₁ : P 0 (pair 1 0) = 0)
    (h₁₀ : P 1 (pair 0 0) = 0) (h₁₁ : P 1 (pair 1 0) = 1) {y : (Bool → ℤ) → K}
    (hy : Equations (q ^ ·) y) (l : Bool → ℤ) :
    y l = evalAt hq (P 0 l) * y (pair 0 0) + evalAt hq (P 1 l) * y (pair 1 0) := by
  have h (i : Fin 2) : Equations (q ^ ·) fun l => evalAt hq (P i l) := by
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simpa only [map_sub, map_mul, map_neg, evalAt_T] using congrArg (evalAt hq) ((hP i).1 a b)
    · simpa only [map_sub, map_mul, map_neg, evalAt_T] using congrArg (evalAt hq) ((hP i).2 a b)
  refine sub_eq_zero.1 (congrFun (Equations.eq_zero hq (y := fun l => y l -
    (evalAt hq (P 0 l) * y (pair 0 0) + evalAt hq (P 1 l) * y (pair 1 0)))
      ⟨fun a b => ?_, fun a b => ?_⟩ ?_ ?_) l)
  · linear_combination hy.1 a b - y (pair 0 0) * (h 0).1 a b - y (pair 1 0) * (h 1).1 a b
  · linear_combination hy.2 a b - y (pair 0 0) * (h 0).2 a b - y (pair 1 0) * (h 1).2 a b
  · simp [h₀₀, h₁₀]
  · simp [h₀₁, h₁₁]

/-- A Laurent polynomial that vanishes in the punctured disc is zero. -/
theorem eq_zero_of_evalAt {p : ℂ[T;T⁻¹]}
    (h : ∀ (q : ℂ) (hq : q ≠ 0), ‖q‖ < 1 → evalAt hq p = 0) : p = 0 := by
  obtain ⟨n, f, hf⟩ := p.exists_T_pow
  have h1 : f = 0 := by
    refine f.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n + 2 : ℕ) : ℂ)⁻¹) (fun a b h => by simpa using h) fun n => ?_)
    have h0 : ((n + 2 : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (n + 1).succ_ne_zero)
    have h2 := congrArg (evalAt h0) hf
    rw [map_mul, h _ h0, zero_mul, evalAt, eval₂_toLaurent] at h2
    · exact h2
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_succ_succ n)
  rw [h1, map_zero, zero_eq_mul] at hf
  exact hf.resolve_right (isUnit_T _).ne_zero

end FurtherTheorems.StateIntegral.FigureEight
