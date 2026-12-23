/-
Values at a nonzero number of the operators of braids in the vector module of quantum sl₂.
-/
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.TypeACabling.VectorTrace

/-!
# Specialisation of the operators of the vector module

A rational function has the value `y` at `t` when it is a Laurent polynomial with that value.
The twisted traces of the operators of the braid words in the vector module of quantum `sl₂` at
the variable have the values of the same expressions at `t`.

## Main results

* `FurtherTheory.Sl2LevelThree.HasValue`: having a value.
* `FurtherTheory.Sl2LevelThree.hasValue_trace_vectorCrossing`: the twisted traces.
-/

noncomputable section

namespace FurtherTheory.Sl2LevelThree

open QuantumInvariant IsLinkValue

/-- The rational function `x` is a Laurent polynomial with the value `y` at `t`. -/
def HasValue (t : ℂˣ) (x : RatFunc ℂ) (y : ℂ) : Prop :=
  x ∈ laurentRing ℂ ∧ RatFunc.eval (RingHom.id ℂ) (t : ℂ) x = y

/-- The variable of the rational functions as a unit. -/
abbrev varUnit : (RatFunc ℂ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

namespace HasValue

variable {t : ℂˣ} {x x' : RatFunc ℂ} {y y' : ℂ}

/-- Zero has the value zero. -/
theorem zero : HasValue t 0 0 := ⟨Subring.zero_mem _, RatFunc.eval_zero _ _⟩

/-- One has the value one. -/
theorem one : HasValue t 1 1 := ⟨Subring.one_mem _, RatFunc.eval_one _ _⟩

/-- Values add. -/
theorem add (h : HasValue t x y) (h' : HasValue t x' y') : HasValue t (x + x') (y + y') :=
  ⟨Subring.add_mem _ h.1 h'.1,
    (map_add (laurentEval (t : ℂ) t.ne_zero) ⟨x, h.1⟩ ⟨x', h'.1⟩).trans
      (congrArg₂ (· + ·) h.2 h'.2)⟩

/-- Values change sign. -/
theorem neg (h : HasValue t x y) : HasValue t (-x) (-y) :=
  ⟨Subring.neg_mem _ h.1,
    (map_neg (laurentEval (t : ℂ) t.ne_zero) ⟨x, h.1⟩).trans (congrArg (- ·) h.2)⟩

/-- Values subtract. -/
theorem sub (h : HasValue t x y) (h' : HasValue t x' y') : HasValue t (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg

/-- Values multiply. -/
theorem mul (h : HasValue t x y) (h' : HasValue t x' y') : HasValue t (x * x') (y * y') :=
  ⟨Subring.mul_mem _ h.1 h'.1,
    (map_mul (laurentEval (t : ℂ) t.ne_zero) ⟨x, h.1⟩ ⟨x', h'.1⟩).trans
      (congrArg₂ (· * ·) h.2 h'.2)⟩

/-- Values of sums. -/
theorem sum {α : Type*} (s : Finset α) {f : α → RatFunc ℂ} {g : α → ℂ}
    (h : ∀ a ∈ s, HasValue t (f a) (g a)) : HasValue t (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- Values of products. -/
theorem prod {α : Type*} (s : Finset α) {f : α → RatFunc ℂ} {g : α → ℂ}
    (h : ∀ a ∈ s, HasValue t (f a) (g a)) : HasValue t (∏ a ∈ s, f a) (∏ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The variable to a power has the value `t` to that power. -/
theorem zpow (t : ℂˣ) (n : ℤ) :
    HasValue t ((RatFunc.X : RatFunc ℂ) ^ n) ((t : ℂ) ^ n) := by
  have hnat : ∀ k : ℕ, HasValue t ((RatFunc.X : RatFunc ℂ) ^ k) ((t : ℂ) ^ k) := fun k => by
    induction k with
    | zero => simpa using one
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact ih.mul ⟨by simpa using zpow_mem_laurentRing (F := ℂ) 1, RatFunc.eval_X _ _⟩
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hnat k
  · refine ⟨zpow_mem_laurentRing _, ?_⟩
    have hmul := HasValue.mul
      (x := (RatFunc.X : RatFunc ℂ) ^ (-(k : ℤ))) (t := t) ⟨zpow_mem_laurentRing _, rfl⟩ (hnat k)
    have h1 : (RatFunc.X : RatFunc ℂ) ^ (-(k : ℤ)) * RatFunc.X ^ k = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
    rw [h1] at hmul
    refine (eq_inv_of_mul_eq_one_left (hmul.2.symm.trans one.2)).trans ?_
    rw [zpow_neg, zpow_natCast]

/-- A nonnegative power of the variable. -/
theorem pow (t : ℂˣ) (n : ℕ) : HasValue t ((RatFunc.X : RatFunc ℂ) ^ n) ((t : ℂ) ^ n) := by
  simpa using zpow t n

/-- The inverse of a power of the variable. -/
theorem inv_pow (t : ℂˣ) (n : ℕ) :
    HasValue t ((RatFunc.X : RatFunc ℂ) ^ n)⁻¹ ((t : ℂ) ^ n)⁻¹ := by
  simpa using zpow t (-n : ℤ)

end HasValue

/-- Entrywise values of matrices multiply. -/
theorem hasValue_mul {α β γ : Type*} [Fintype β] {t : ℂˣ} {A : Matrix α β (RatFunc ℂ)}
    {A' : Matrix α β ℂ} {B : Matrix β γ (RatFunc ℂ)} {B' : Matrix β γ ℂ}
    (hA : ∀ i j, HasValue t (A i j) (A' i j)) (hB : ∀ i j, HasValue t (B i j) (B' i j)) (i : α)
    (j : γ) : HasValue t ((A * B) i j) ((A' * B') i j) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact HasValue.sum _ fun k _ => (hA i k).mul (hB k j)

/-- The entries of the crossing of the vector module. -/
theorem hasValue_vectorCrossing (t : ℂˣ) (p q : Fin 2 × Fin 2) :
    HasValue t (vectorCrossing (n := 1) varUnit p q)
      (vectorCrossing (n := 1) t p q) := by
  simp only [vectorCrossing, Matrix.of_apply, Units.val_mk0]
  have hinv := HasValue.inv_pow t 1
  rw [pow_one, pow_one] at hinv
  split_ifs
  · exact HasValue.pow t 1
  · exact hinv.mul ((HasValue.pow t 2).sub (HasValue.inv_pow t 2))
  · exact HasValue.zero
  · exact hinv
  · exact HasValue.zero

/-- The inverse of the crossing of the vector module. -/
theorem vectorCrossing_inv {K : Type*} [Field K] (t : Kˣ) :
    (vectorCrossing (n := 1) t)⁻¹ = ((t : K) * t) • vectorCrossing (n := 1) t -
      ((t : K) * ((t : K) ^ 2 - ((t : K) ^ 2)⁻¹)) • 1 := by
  have h := vectorCrossing_skein (n := 1) t
  simp only [hX, hS, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv] at h
  have h2 := congrArg (fun M => (t : K) • M) h
  simp only [smul_sub, smul_smul, mul_inv_cancel₀ t.ne_zero, one_smul] at h2
  rw [← h2, sub_sub_cancel]

/-- The entries of the inverse crossing of the vector module. -/
theorem hasValue_vectorCrossing_inv (t : ℂˣ) (p q : Fin 2 × Fin 2) :
    HasValue t ((vectorCrossing (n := 1) varUnit)⁻¹ p q)
      ((vectorCrossing (n := 1) t)⁻¹ p q) := by
  rw [vectorCrossing_inv, vectorCrossing_inv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Units.val_mk0]
  have hX := HasValue.pow t 1
  rw [pow_one, pow_one] at hX
  refine ((hX.mul hX).mul (hasValue_vectorCrossing t p q)).sub
    ((hX.mul ((HasValue.pow t 2).sub (HasValue.inv_pow t 2))).mul ?_)
  split_ifs
  · exact HasValue.one
  · exact HasValue.zero

/-- The operators of the braid words in the vector module. -/
theorem hasValue_wordOp_vectorCrossing (t : ℂˣ) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (f g : Fin n → Fin 2),
      HasValue t (wordOp (vectorCrossing (n := 1) varUnit) w f g)
        (wordOp (vectorCrossing (n := 1) t) w f g) := by
  intro w
  induction w with
  | nil =>
    intro f g
    simp only [wordOp, Matrix.one_apply]
    split_ifs
    · exact HasValue.one
    · exact HasValue.zero
  | cons l w ih =>
    intro f g
    refine hasValue_mul ih (fun f g => ?_) f g
    simp only [siteOp, Matrix.of_apply]
    split_ifs
    all_goals first
      | exact hasValue_vectorCrossing t _ _
      | exact hasValue_vectorCrossing_inv t _ _
      | exact HasValue.zero

/-- The twisted traces of the braid words in the vector module. -/
theorem hasValue_trace_vectorCrossing (t : ℂˣ) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    {G : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)} {G' : Matrix (Fin 2) (Fin 2) ℂ}
    (hG : ∀ a b, HasValue t (G a b) (G' a b)) :
    HasValue t (powOp G * wordOp (vectorCrossing (n := 1) varUnit) w).trace
      (powOp G' * wordOp (vectorCrossing (n := 1) t) w).trace := by
  refine HasValue.sum _ fun f _ =>
    hasValue_mul (fun f g => ?_) (hasValue_wordOp_vectorCrossing t w) f f
  simp only [powOp, Matrix.of_apply]
  exact HasValue.prod _ fun j _ => hG _ _

end FurtherTheory.Sl2LevelThree
