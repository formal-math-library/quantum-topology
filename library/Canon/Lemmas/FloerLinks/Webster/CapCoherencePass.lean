/-
A black strand that goes under a cap and back.
-/
import Canon.Lemmas.FloerLinks.Webster.CapCoherenceOps
import Mathlib.Algebra.Polynomial.Eval.SMul

/-!
# A strand that goes under a cap and back

Let a vector have a black strand with label `i` on the left of a red end and the strands of a box
in the places `1, …, n` on its right. The strand crosses the red end, the first `q` strands of
the box, then comes back, with dots at the turning point. This file computes the result by
induction on `q`: up to the crossings of the blocks of label `i` that were passed, it is a
polynomial in the dots, given by a linear map `P` that changes by the two steps of
`FloerLinks.Webster.IsPassMap`. This is the computation behind Lemma 7.16 of Webster.

## Main results

* `FloerLinks.Webster.Passes`: the result after `q` strands.
* `FloerLinks.Webster.IsPassSetting.passes_zero`,
  `FloerLinks.Webster.Passes.other`, `FloerLinks.Webster.Passes.block`: the induction.
* `FloerLinks.Webster.Passes.loop_eq_smul`: at the end the loop is a scalar.
-/

namespace FloerLinks.Webster

open KLRAlgebra Polynomial

section Words

variable {A B : Type*} [Ring A] [Ring B] {r : A → B → Prop}

/-- A relation that respects products holds between the longest words in related letters. -/
theorem rel_nilLong (h1 : r 1 1) (hmul : ∀ a b a' b', r a b → r a' b' → r (a * a') (b * b'))
    {T : ℕ → A} {T' : ℕ → B} {m : ℕ} (hT : ∀ a, a + 1 < m → r (T a) (T' a)) :
    r (nilLong T m) (nilLong T' m) := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ]
    refine hmul _ _ _ _ (ih fun a ha => hT a (by omega)) ?_
    suffices ∀ j ≤ m, r (nilCyc T j) (nilCyc T' j) from this m le_rfl
    intro j hj
    induction j with
    | zero => exact h1
    | succ j ihj =>
      rw [nilCyc_succ, nilCyc_succ]
      exact hmul _ _ _ _ (hT j (by omega)) (ihj (by omega))

/-- A relation that respects products holds between the words that drag a strand down. -/
theorem rel_nilCyc (h1 : r 1 1) (hmul : ∀ a b a' b', r a b → r a' b' → r (a * a') (b * b'))
    {T : ℕ → A} {T' : ℕ → B} {m : ℕ} (hT : ∀ a < m, r (T a) (T' a)) :
    r (nilCyc T m) (nilCyc T' m) := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    rw [nilCyc_succ, nilCyc_succ]
    exact hmul _ _ _ _ (hT m (by omega)) (ih fun a ha => hT a (by omega))

/-- A relation that respects products holds between the words that drag a strand up. -/
theorem rel_nilCycUp (h1 : r 1 1) (hmul : ∀ a b a' b', r a b → r a' b' → r (a * a') (b * b'))
    {T : ℕ → A} {T' : ℕ → B} {m : ℕ} (hT : ∀ a < m, r (T a) (T' a)) :
    r (nilCycUp T m) (nilCycUp T' m) := by
  induction m with
  | zero => exact h1
  | succ m ih =>
    rw [nilCycUp_succ, nilCycUp_succ]
    exact hmul _ _ _ _ (ih fun a ha => hT a (by omega)) (hT m (by omega))

/-- The word that drags a strand down over `q + a` places, split after `a` of them. -/
theorem nilCyc_add {M : Type*} [Ring M] (T : ℕ → M) (q a : ℕ) :
    nilCyc T (q + a) = nilCyc (fun r => T (q + r)) a * nilCyc T q := by
  induction a with
  | zero => simp
  | succ a ih => rw [← add_assoc, nilCyc_succ, ih, nilCyc_succ, mul_assoc]

/-- The word that drags a strand up over `q + a` places, split after `q` of them. -/
theorem nilCycUp_add {M : Type*} [Ring M] (T : ℕ → M) (q a : ℕ) :
    nilCycUp T (q + a) = nilCycUp T q * nilCycUp (fun r => T (q + r)) a := by
  induction a with
  | zero => simp [nilCycUp]
  | succ a ih => rw [← add_assoc, nilCycUp_succ, ih, nilCycUp_succ, mul_assoc]

end Words

variable {I : Type*} {k : Type*} [CommRing k] {N₀ N₁ : Type*} [AddCommGroup N₀] [Module k N₀]
  [AddCommGroup N₁] [Module k N₁]

section Polys

/-- The divided difference in two variables of the value at the first one. -/
theorem demazure_eval_left {σ : Type*} [DecidableEq σ] {a b : σ} (hab : a ≠ b)
    {G : (MvPolynomial σ k)[X]}
    (hG : G.map (MvPolynomial.rename (Equiv.swap a b)).toRingHom = G) :
    Soergel.demazure a b (G.eval (MvPolynomial.X a)) =
      (G /ₘ (X - C (MvPolynomial.X b : MvPolynomial σ k))).eval (MvPolynomial.X a) := by
  refine Soergel.demazure_eq_of_mul_eq hab ?_
  rw [rename_eval, hG, Equiv.swap_apply_left]
  have h := congrArg (eval (MvPolynomial.X a : MvPolynomial σ k))
    (modByMonic_add_div G (X - C (MvPolynomial.X b : MvPolynomial σ k)))
  rw [eval_add, modByMonic_X_sub_C_eq_C_eval, eval_C, eval_mul, eval_sub, eval_X, eval_C] at h
  linear_combination h

/-- A power divided by `u - z`. -/
theorem X_pow_divByMonic_X_sub_C {R : Type*} [CommRing R] (z : R) (r : ℕ) :
    (X ^ r : R[X]) /ₘ (X - C z) = ∑ j ∈ Finset.range r, X ^ j * C z ^ (r - 1 - j) := by
  nontriviality R
  refine (div_modByMonic_unique _ (C (z ^ r)) (monic_X_sub_C z) ⟨?_, ?_⟩).1
  · have h := geom_sum₂_mul (X : R[X]) (C z) r
    rw [C_pow]
    linear_combination h
  · exact degree_C_le.trans_lt (by simp [degree_X_sub_C])

/-- The correction of the braid relation is a quotient of `Q` by `u - z`. -/
theorem divDiff_eq_eval_divByMonic {R : Type*} [CommRing R] [Algebra k R]
    (p : MvPolynomial (Fin 2) k) (x y z : R) :
    divDiff p 1 x y z = (evalTwo p 1 X (C y) /ₘ (X - C z)).eval x := by
  have h : evalTwo p 1 X (C y) /ₘ (X - C z) =
      ∑ m ∈ p.support, p.coeff m • ((X ^ m 0 /ₘ (X - C z)) * C y ^ m 1) := by
    nontriviality R
    refine (div_modByMonic_unique _ (∑ m ∈ p.support, p.coeff m • C (z ^ m 0 * y ^ m 1))
      (monic_X_sub_C z) ⟨?_, ?_⟩).1
    · rw [Finset.mul_sum, ← Finset.sum_add_distrib, evalTwo]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_smul_comm, ← smul_add]
      congr 1
      have h0 := modByMonic_add_div (X ^ m 0) (X - C z)
      rw [modByMonic_X_sub_C_eq_C_eval, eval_pow, eval_X] at h0
      rw [C_mul, C_pow (a := y), one_mul]
      linear_combination (C y ^ m 1) * h0
    · refine (degree_sum_le _ _).trans_lt ?_
      rw [degree_X_sub_C, Finset.sup_lt_iff (WithBot.bot_lt_coe 1)]
      exact fun m _ => (degree_smul_le _ _).trans_lt
        (degree_C_le.trans_lt (by exact_mod_cast Nat.one_pos))
  rw [h, divDiff, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_smul, eval_mul, X_pow_divByMonic_X_sub_C, eval_finsetSum, eval_pow, eval_C,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- The polynomial `Q(u, x_b)` in `u`. -/
noncomputable def passPoly (p : MvPolynomial (Fin 2) k) (b : ℕ) : (MvPolynomial ℕ k)[X] :=
  evalTwo p 1 X (C (MvPolynomial.X b))

/-- The value of `Q(u, x_b)`. -/
theorem eval_passPoly (p : MvPolynomial (Fin 2) k) (b : ℕ) (x : MvPolynomial ℕ k) :
    (passPoly p b).eval x = evalTwo p 1 x (MvPolynomial.X b) := by
  rw [passPoly, evalTwo, evalTwo, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_smul]
  simp

/-- The coefficients of `Q(u, x_b)` are polynomials in `x_b`. -/
theorem coeff_passPoly_mem (p : MvPolynomial (Fin 2) k) {b : ℕ} {s : Set ℕ} (hb : b ∈ s)
    (m : ℕ) : (passPoly p b).coeff m ∈ MvPolynomial.supported k s := by
  rw [passPoly, evalTwo, finsetSum_coeff]
  refine Subalgebra.sum_mem _ fun e _ => ?_
  rw [coeff_smul, one_mul, ← C_pow, coeff_mul_C, coeff_X_pow]
  refine Subalgebra.smul_mem _ (Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)) _
  · split_ifs <;> simp
  · rw [MvPolynomial.supported_eq_adjoin_X]
    exact Algebra.subset_adjoin ⟨b, hb, rfl⟩

/-- Renaming fixes `Q(u, x_b)` when it fixes `b`. -/
theorem map_passPoly (p : MvPolynomial (Fin 2) k) {b : ℕ} (e : ℕ → ℕ) (hb : e b = b) :
    (passPoly p b).map (MvPolynomial.rename e).toRingHom = passPoly p b := by
  refine Polynomial.ext fun m => ?_
  rw [coeff_map]
  have h := coeff_passPoly_mem p (s := {b}) (Set.mem_singleton b) m
  show MvPolynomial.rename e ((passPoly p b).coeff m) = _
  rw [MvPolynomial.supported_eq_adjoin_X] at h
  generalize (passPoly p b).coeff m = f at h ⊢
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl, rfl⟩ := hx
    rw [MvPolynomial.rename_X, hb]
  | algebraMap r => exact AlgHom.commutes _ r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- Exchanging the variables of `Q` exchanges the values substituted. -/
theorem evalTwo_rename_swap {R : Type*} [CommRing R] [Algebra k R] (p : MvPolynomial (Fin 2) k)
    (x y : R) : evalTwo (MvPolynomial.rename (Equiv.swap 0 1) p) 1 x y = evalTwo p 1 y x := by
  have h2 : ∀ (p : MvPolynomial (Fin 2) k) (x y : R),
      evalTwo p 1 x y = MvPolynomial.aeval ![x, y] p := fun p x y => by
    rw [evalTwo, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun m _ => by
      simp [Fin.prod_univ_two, Algebra.smul_def]
  rw [h2, h2, MvPolynomial.aeval_rename]
  congr 2
  funext a
  fin_cases a <;> rfl

/-- A quotient by `u - x_b` has its coefficients among the polynomials in a set of variables with
`b` when the dividend has. -/
theorem coeff_divByMonic_mem_supported {F : (MvPolynomial ℕ k)[X]} {s : Set ℕ}
    (hF : ∀ m, F.coeff m ∈ MvPolynomial.supported k s) {b : ℕ} (hb : b ∈ s) (m : ℕ) :
    (F /ₘ (X - C (MvPolynomial.X b))).coeff m ∈ MvPolynomial.supported k s := by
  have hXb : (MvPolynomial.X b : MvPolynomial ℕ k) ∈ MvPolynomial.supported k s := by
    rw [MvPolynomial.supported_eq_adjoin_X]
    exact Algebra.subset_adjoin ⟨b, hb, rfl⟩
  rw [coeff_divByMonic_X_sub_C]
  exact Subalgebra.sum_mem _ fun r _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXb _) (hF _)

end Polys

/-- The labels of the strands when the first one is dragged to the place `q`. -/
def dragLabels (L : ℕ → I) (q p : ℕ) : I :=
  if p < q then L (p + 1) else if p = q then L 0 else L p

/-- Dragging over no strand. -/
@[simp]
theorem dragLabels_zero (L : ℕ → I) : dragLabels L 0 = L := by
  funext p
  rcases p with _ | p <;> simp [dragLabels]

/-- Dragging over one more strand. -/
theorem dragLabels_succ (L : ℕ → I) (q : ℕ) :
    dragLabels L q ∘ Equiv.swap q (q + 1) = dragLabels L (q + 1) := by
  funext p
  simp only [Function.comp_apply, dragLabels, Equiv.swap_apply_def]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

/-- Dragging back over one strand. -/
theorem dragLabels_succ' (L : ℕ → I) (q : ℕ) :
    dragLabels L (q + 1) ∘ Equiv.swap q (q + 1) = dragLabels L q := by
  rw [← dragLabels_succ]
  funext p
  simp

variable (Q : I → I → MvPolynomial (Fin 2) k) (O₀ : StrandOps I k N₀) (O₁ : StrandOps I k N₁)
  (U : N₀ →ₗ[k] N₁) (D : N₁ →ₗ[k] N₀) (μ : I → ℕ) (n : ℕ)

/-- The setting of a strand next to a red end of a cap and `n` strands of the box: vectors with
the strand on the outside (`N₀`) or between the red ends (`N₁`), the crossings `U`, `D` of the
red end, and what is known of them. -/
structure IsPassSetting : Prop where
  klr₀ : O₀.IsKLR Q 1 n
  klr₁ : O₁.IsKLR Q 0 n
  U_mem : ∀ L, ∀ v ∈ O₀.state L, U v ∈ O₁.state L
  U_ev : ∀ f v, U (O₀.ev f v) = O₁.ev f (U v)
  D_ev : ∀ f v, D (O₁.ev f v) = O₀.ev f (D v)
  U_T : ∀ a, 1 ≤ a → a < n → ∀ v, U (O₀.T a v) = O₁.T a (U v)
  D_T : ∀ a, 1 ≤ a → a < n → ∀ v, D (O₁.T a v) = O₀.T a (D v)
  D_U : ∀ L, ∀ v ∈ O₀.state L, D (U v) = O₀.ev (MvPolynomial.X 0 ^ μ (L 0)) v
  D_T_U : 0 < n → ∀ L, L 1 = L 0 → ∀ v ∈ O₀.state L, D (O₁.T 0 (U v)) =
    O₀.ev ((X ^ μ (L 0) /ₘ (X - C (MvPolynomial.X 1))).eval (MvPolynomial.X 0)) v

/-- The strand crosses the red end and `q` strands, then `F` acts, then it comes back. -/
noncomputable def middle (q : ℕ) : Module.End k N₁ →ₗ[k] Module.End k N₀ where
  toFun F := D ∘ₗ nilCycUp O₁.T q ∘ₗ F ∘ₗ nilCyc O₁.T q ∘ₗ U
  map_add' F G := by ext v; simp
  map_smul' c F := by ext v; simp

/-- The value of a loop. -/
theorem middle_apply (q : ℕ) (F : Module.End k N₁) (v : N₀) :
    middle O₁ U D q F v = D (nilCycUp O₁.T q (F (nilCyc O₁.T q (U v)))) :=
  rfl

/-- A loop over more strands. -/
theorem middle_add (q a : ℕ) (F : Module.End k N₁) :
    middle O₁ U D (q + a) F = middle O₁ U D q
      (nilCycUp (fun r => O₁.T (q + r)) a * F * nilCyc (fun r => O₁.T (q + r)) a) := by
  ext v
  simp [middle_apply, nilCyc_add, nilCycUp_add]

/-- A loop over one more strand. -/
theorem middle_succ (q : ℕ) (F : Module.End k N₁) :
    middle O₁ U D (q + 1) F = middle O₁ U D q (O₁.T q * F * O₁.T q) := by
  ext v
  simp [middle_apply, nilCyc_succ, nilCycUp_succ]

variable {Q O₀ O₁ U D μ n}

namespace IsPassSetting

variable (h : IsPassSetting Q O₀ O₁ U D μ n)

include h

/-- The labels after the strand is dragged to the place `q`. -/
theorem nilCyc_mem {q : ℕ} (hq : q ≤ n) {L : ℕ → I} {v : N₀} (hv : v ∈ O₀.state L) :
    nilCyc O₁.T q (U v) ∈ O₁.state (dragLabels L q) := by
  induction q with
  | zero => simpa using h.U_mem L v hv
  | succ q ih =>
    rw [nilCyc_succ, Module.End.mul_apply, ← dragLabels_succ]
    exact h.klr₁.T_mem q (Nat.zero_le _) (by omega) _ _ (ih (by omega))

/-- Loops agree when their middles agree on the labels they meet. -/
theorem middle_congr {q : ℕ} (hq : q ≤ n) {L : ℕ → I} {v : N₀} (hv : v ∈ O₀.state L)
    {F G : Module.End k N₁} (hFG : ∀ u ∈ O₁.state (dragLabels L q), F u = G u) :
    middle O₁ U D q F v = middle O₁ U D q G v := by
  rw [middle_apply, middle_apply, hFG _ (h.nilCyc_mem hq hv)]

/-- Dots of the strands beyond `q` commute with the chains up to `q`. -/
theorem commute_chain_ev {q : ℕ} (hq : q ≤ n) {c : MvPolynomial ℕ k}
    (hc : c ∈ MvPolynomial.supported k (Set.Ioi q)) :
    Commute (nilCyc O₁.T q) (O₁.ev c) ∧ Commute (nilCycUp O₁.T q) (O₁.ev c) := by
  have hT : ∀ a < q, Commute (O₁.T a) (O₁.ev c) := fun a ha =>
    StrandOps.commute_ev_of_supported (fun b hb => h.klr₁.T_dot a b (Nat.zero_le _) (by omega)
      (by have := Set.mem_Ioi.1 hb; omega) (by have := Set.mem_Ioi.1 hb; omega)) hc
  exact ⟨rel_nilCyc (r := fun a _ => Commute a (O₁.ev c)) (T' := fun _ => (0 : k))
      (Commute.one_left _) (fun _ _ _ _ h1 h2 => h1.mul_left h2) hT,
    rel_nilCycUp (r := fun a _ => Commute a (O₁.ev c)) (T' := fun _ => (0 : k))
      (Commute.one_left _) (fun _ _ _ _ h1 h2 => h1.mul_left h2) hT⟩

/-- A crossing beyond `q` commutes with the chains up to `q`. -/
theorem commute_chain_T {q a : ℕ} (hqa : q < a) (ha : a < n) :
    Commute (nilCyc O₁.T q) (O₁.T a) ∧ Commute (nilCycUp O₁.T q) (O₁.T a) := by
  have hT : ∀ b < q, Commute (O₁.T b) (O₁.T a) := fun b hb =>
    h.klr₁.T_comm b a (Nat.zero_le _) (by omega) ha
  exact ⟨rel_nilCyc (r := fun b _ => Commute b (O₁.T a)) (T' := fun _ => (0 : k))
      (Commute.one_left _) (fun _ _ _ _ h1 h2 => h1.mul_left h2) hT,
    rel_nilCycUp (r := fun b _ => Commute b (O₁.T a)) (T' := fun _ => (0 : k))
      (Commute.one_left _) (fun _ _ _ _ h1 h2 => h1.mul_left h2) hT⟩

/-- Dots beyond `q` leave a loop upwards. -/
theorem middle_mul_ev {q : ℕ} (hq : q ≤ n) {c : MvPolynomial ℕ k}
    (hc : c ∈ MvPolynomial.supported k (Set.Ioi q)) (F : Module.End k N₁) :
    middle O₁ U D q (F * O₁.ev c) = middle O₁ U D q F * O₀.ev c := by
  ext v
  simp only [middle_apply, Module.End.mul_apply, h.U_ev]
  rw [← Module.End.mul_apply (nilCyc _ q), (h.commute_chain_ev hq hc).1.eq, Module.End.mul_apply]

/-- Dots beyond `q` leave a loop downwards. -/
theorem middle_ev_mul {q : ℕ} (hq : q ≤ n) {c : MvPolynomial ℕ k}
    (hc : c ∈ MvPolynomial.supported k (Set.Ioi q)) (F : Module.End k N₁) :
    middle O₁ U D q (O₁.ev c * F) = O₀.ev c * middle O₁ U D q F := by
  ext v
  simp only [middle_apply, Module.End.mul_apply]
  rw [← Module.End.mul_apply (nilCycUp _ q), (h.commute_chain_ev hq hc).2.eq,
    Module.End.mul_apply, h.D_ev]

/-- A crossing beyond `q` leaves a loop upwards. -/
theorem middle_mul_T {q a : ℕ} (hqa : q < a) (ha : a < n) (F : Module.End k N₁) :
    middle O₁ U D q (F * O₁.T a) = middle O₁ U D q F * O₀.T a := by
  ext v
  simp only [middle_apply, Module.End.mul_apply, h.U_T a (by omega) ha]
  rw [← Module.End.mul_apply (nilCyc _ q), (h.commute_chain_T hqa ha).1.eq, Module.End.mul_apply]

/-- A crossing beyond `q` leaves a loop downwards. -/
theorem middle_T_mul {q a : ℕ} (hqa : q < a) (ha : a < n) (F : Module.End k N₁) :
    middle O₁ U D q (O₁.T a * F) = O₀.T a * middle O₁ U D q F := by
  ext v
  simp only [middle_apply, Module.End.mul_apply]
  rw [← Module.End.mul_apply (nilCycUp _ q), (h.commute_chain_T hqa ha).2.eq,
    Module.End.mul_apply, h.D_T a (by omega) ha]

/-- The word that drags the strand down moves a crossing of two strands of its label. -/
theorem T_nilCyc {L : ℕ → I} {a : ℕ} (ha : 1 ≤ a) (h1 : L a = L 0) (h2 : L (a + 1) = L 0)
    {m : ℕ} (ham : a < m) (hm : m ≤ n) {u : N₁} (hu : u ∈ O₁.state L) :
    O₁.T (a - 1) (nilCyc O₁.T m u) = nilCyc O₁.T m (O₁.T a u) := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (a + 1) m with h3 | h3
    · rw [nilCyc_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih (by omega) h3,
        ← Module.End.mul_apply, (h.klr₁.T_comm a m (Nat.zero_le _) (by omega) (by omega)).eq,
        Module.End.mul_apply]
    · obtain rfl : m = a + 1 := by omega
      have hx : ∀ j ≤ a, nilCyc O₁.T j u ∈ O₁.state (dragLabels L j) := by
        intro j hj
        induction j with
        | zero => simpa using hu
        | succ j ihj =>
          rw [nilCyc_succ, Module.End.mul_apply, ← dragLabels_succ]
          exact h.klr₁.T_mem j (Nat.zero_le _) (by omega) _ _ (ihj (by omega))
      rw [nilCyc_succ, nilCyc_succ]
      simp only [Module.End.mul_apply]
      rw [h.klr₁.braid a (Nat.zero_le _) (by omega) (dragLabels L a)
          (fun hb => hb.2 (by simp [dragLabels, h1])) _ (hx a le_rfl),
        ← Module.End.mul_apply (nilCyc _ a),
        (h.commute_chain_T (Nat.lt_succ_self a) (by omega)).1.eq, Module.End.mul_apply]

/-- The word that drags the strand up moves a crossing of two strands of its label. -/
theorem T_nilCycUp {L : ℕ → I} {a : ℕ} (ha : 1 ≤ a) (h1 : L a = L 0) (h2 : L (a + 1) = L 0)
    {m : ℕ} (ham : a < m) (hm : m ≤ n) {u : N₁} (hu : u ∈ O₁.state (dragLabels L m)) :
    O₁.T a (nilCycUp O₁.T m u) = nilCycUp O₁.T m (O₁.T (a - 1) u) := by
  obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m generalizing u with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge (a + 1) m with h3 | h3
    · have hu' := h.klr₁.T_mem m (Nat.zero_le _) (by omega) _ u hu
      rw [dragLabels_succ'] at hu'
      rw [nilCycUp_succ, Module.End.mul_apply, Module.End.mul_apply, ih (by omega) hu' h3,
        ← Module.End.mul_apply (O₁.T a),
        (h.klr₁.T_comm a m (Nat.zero_le _) (by omega) (by omega)).eq, Module.End.mul_apply]
    · obtain rfl : m = a + 1 := by omega
      rw [nilCycUp_succ, nilCycUp_succ]
      simp only [Module.End.mul_apply]
      rw [← Module.End.mul_apply (O₁.T (a + 1)),
        ← (h.commute_chain_T (Nat.lt_succ_self a) (by omega)).2.eq, Module.End.mul_apply,
        h.klr₁.braid a (Nat.zero_le _) (by omega) (dragLabels L (a + 1 + 1))
          (fun hb => hb.2 (by simp [dragLabels, h1, h2])) _ hu]

end IsPassSetting

/-- After `q` strands of the box with labels `pre` a loop with dots at the turning point is, up to
the crossings `W` of the passed blocks of its label, given by `P`; with a crossing there instead,
by the divided difference of `P 1`. -/
structure Passes (O₀ : StrandOps I k N₀) (O₁ : StrandOps I k N₁) (U : N₀ →ₗ[k] N₁)
    (D : N₁ →ₗ[k] N₀) (n : ℕ) (pre : ℕ → I) (q : ℕ) (W : Module.End k N₀)
    (P : (MvPolynomial ℕ k)[X] →ₗ[MvPolynomial ℕ k] (MvPolynomial ℕ k)[X]) : Prop where
  mem_adjoin : W ∈ Algebra.adjoin k
    (O₀.T '' {a | 1 ≤ a ∧ a < q ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0})
  map_swap : ∀ a, q < a → ∀ F, (P F).map (MvPolynomial.rename (Equiv.swap a (a + 1))).toRingHom =
    P (F.map (MvPolynomial.rename (Equiv.swap a (a + 1))).toRingHom)
  dot : ∀ L : ℕ → I, (∀ r ≤ q, L r = pre r) → ∀ v ∈ O₀.state L, ∀ j : ℕ,
    W (middle O₁ U D q (O₁.ev (MvPolynomial.X q ^ j)) v) =
      W (O₀.ev ((P (X ^ j)).eval (MvPolynomial.X 0)) v)
  cross : q < n → ∀ L : ℕ → I, (∀ r ≤ q, L r = pre r) → L (q + 1) = pre 0 → ∀ v ∈ O₀.state L,
    W (middle O₁ U D q (O₁.T q) v) =
      W (O₀.ev ((P 1 /ₘ (X - C (MvPolynomial.X (q + 1)))).eval (MvPolynomial.X 0)) v)

/-- Before any strand of the box, `P` multiplies by `u ^ μ_i`. -/
theorem IsPassSetting.passes_zero (h : IsPassSetting Q O₀ O₁ U D μ n) (pre : ℕ → I) :
    Passes O₀ O₁ U D n pre 0 1 (LinearMap.mulLeft _ (X ^ μ (pre 0))) where
  mem_adjoin := Subalgebra.one_mem _
  map_swap a _ F := by simp
  dot L hL v hv j := by
    simp only [Module.End.one_apply, middle_apply, nilCyc_zero]
    rw [show nilCycUp O₁.T 0 = 1 from rfl, Module.End.one_apply, h.D_ev, h.D_U L v hv,
      hL 0 le_rfl, ← Module.End.mul_apply, ← map_mul]
    simp [mul_comm]
  cross hq L hL hL1 v hv := by
    simp only [Module.End.one_apply, middle_apply, nilCyc_zero]
    rw [show nilCycUp O₁.T 0 = 1 from rfl, Module.End.one_apply,
      h.D_T_U hq L (hL1.trans (hL 0 le_rfl).symm) v hv, hL 0 le_rfl]
    simp

namespace Passes

variable {pre : ℕ → I} {q : ℕ} {W : Module.End k N₀}
  {P : (MvPolynomial ℕ k)[X] →ₗ[MvPolynomial ℕ k] (MvPolynomial ℕ k)[X]}

/-- The crossings of the passed blocks commute with the crossings beyond. -/
theorem commute_T (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    {a : ℕ} (hqa : q < a) (ha : a < n) : Commute W (O₀.T a) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP.mem_adjoin
  · rintro _ ⟨b, ⟨hb1, hbq, -⟩, rfl⟩
    exact h.klr₀.T_comm b a hb1 (by omega) ha
  · exact fun r => Algebra.commutes r _
  · exact fun x y _ _ hx hy => hx.add_left hy
  · exact fun x y _ _ hx hy => hx.mul_left hy

/-- The crossings of the passed blocks commute with the dots beyond. -/
theorem commute_ev (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    (hq : q ≤ n) {c : MvPolynomial ℕ k} (hc : c ∈ MvPolynomial.supported k (Set.Ioi q)) :
    Commute W (O₀.ev c) := by
  refine StrandOps.commute_ev_of_supported (fun b hb => ?_) hc
  rw [Set.mem_Ioi] at hb
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP.mem_adjoin
  · rintro _ ⟨a, ⟨ha1, haq, -⟩, rfl⟩
    exact h.klr₀.T_dot a b ha1 (by omega) (by omega) (by omega)
  · exact fun r => Algebra.commutes r _
  · exact fun x y _ _ hx hy => hx.add_left hy
  · exact fun x y _ _ hx hy => hx.mul_left hy

/-- A loop with a polynomial in the dot at the turning point. -/
theorem dot_eval (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    (hq : q ≤ n) {L : ℕ → I} (hL : ∀ r ≤ q, L r = pre r) {v : N₀} (hv : v ∈ O₀.state L)
    {F : (MvPolynomial ℕ k)[X]}
    (hF : ∀ m, F.coeff m ∈ MvPolynomial.supported k (Set.Ioi q)) :
    W (middle O₁ U D q (O₁.ev (F.eval (MvPolynomial.X q))) v) =
      W (O₀.ev ((P F).eval (MvPolynomial.X 0)) v) := by
  conv_rhs => rw [F.as_sum_range_C_mul_X_pow]
  rw [eval_eq_sum_range]
  simp only [← smul_eq_C_mul, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, map_mul O₁.ev, h.middle_mul_ev hq (hF m), Module.End.mul_apply,
    hP.dot L hL _ (h.klr₀.ev_mem _ L v hv) m, ← Module.End.mul_apply (O₀.ev _), ← map_mul,
    mul_comm (F.coeff m)]

/-- A loop with a polynomial in the dot and a crossing at the turning point. -/
theorem cross_eval (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    {e : ℤ} {c : MvPolynomial ℕ k} (hpm : IsPassMap e c P)
    (hq : q < n) {L : ℕ → I} (hL : ∀ r ≤ q, L r = pre r) (hL1 : L (q + 1) = pre 0) {v : N₀}
    (hv : v ∈ O₀.state L) {F : (MvPolynomial ℕ k)[X]}
    (hF : ∀ m, F.coeff m ∈ MvPolynomial.supported k (Set.Ioi q)) :
    W (middle O₁ U D q (O₁.ev (F.eval (MvPolynomial.X q)) * O₁.T q) v) =
      W (O₀.ev ((P F /ₘ (X - C (MvPolynomial.X (q + 1)))).eval (MvPolynomial.X 0)) v) := by
  have hm := monic_X_sub_C (MvPolynomial.X (q + 1) : MvPolynomial ℕ k)
  conv_rhs =>
    rw [F.as_sum_range_C_mul_X_pow]
  rw [eval_eq_sum_range, ← divMonicHom_apply hm]
  simp only [← smul_eq_C_mul, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul,
    Finset.sum_mul, LinearMap.sum_apply, divMonicHom_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hX : ∀ j : ℕ,
      (MvPolynomial.X (q + 1) : MvPolynomial ℕ k) ^ j ∈ MvPolynomial.supported k (Set.Ioi q) :=
    fun j => by
      refine Subalgebra.pow_mem _ ?_ j
      rw [MvPolynomial.supported_eq_adjoin_X]
      exact Algebra.subset_adjoin ⟨q + 1, Set.mem_Ioi.2 (by omega), rfl⟩
  have key : W (middle O₁ U D q (O₁.ev (MvPolynomial.X q ^ m) * O₁.T q) v) =
      W (O₀.ev ((P (X ^ m) /ₘ (X - C (MvPolynomial.X (q + 1)))).eval (MvPolynomial.X 0)) v) := by
    have hlab : dragLabels L q q = dragLabels L q (q + 1) := by
      simp [dragLabels, hL 0 (Nat.zero_le q), hL1]
    have hmem : ∀ m', (X ^ m /ₘ (X - C (MvPolynomial.X (q + 1))) :
        (MvPolynomial ℕ k)[X]).coeff m' ∈ MvPolynomial.supported k (Set.Ioi q) := fun m' => by
      rw [X_pow_divByMonic_X_sub_C, finsetSum_coeff]
      refine Subalgebra.sum_mem _ fun r _ => ?_
      rw [← C_pow, coeff_mul_C, coeff_X_pow]
      exact Subalgebra.mul_mem _ (by split_ifs <;> simp) (hX _)
    rw [h.middle_congr hq.le hv (G := O₁.T q * O₁.ev (MvPolynomial.X (q + 1) ^ m) +
      O₁.ev ((X ^ m /ₘ (X - C (MvPolynomial.X (q + 1)))).eval (MvPolynomial.X q)))
      fun u hu => ?_]
    · rw [map_add, h.middle_mul_ev hq.le (hX m), LinearMap.add_apply, Module.End.mul_apply,
        map_add, hP.cross hq L hL hL1 _ (h.klr₀.ev_mem _ L v hv),
        hP.dot_eval h hq.le hL hv hmem, hpm.divByMonic_map _ (X ^ m), eval_add, eval_smul, eval_pow,
        eval_X, smul_eq_mul, map_add O₀.ev, LinearMap.add_apply, map_add,
        ← Module.End.mul_apply (O₀.ev _), ← map_mul]
      rw [mul_comm (MvPolynomial.X (q + 1) ^ m)]
      abel
    · simp only [Module.End.mul_apply, LinearMap.add_apply]
      rw [h.klr₁.ev_T_of_eq (Nat.zero_le q) hq hlab _ hu]
      congr 2
      · congr 2
        simp
      · have h3 := demazure_eval_left (σ := ℕ) (k := k) (a := q) (b := q + 1) (by omega)
          (G := X ^ m) (by simp)
        rw [← h3]
        simp
  rw [map_mul O₁.ev (F.coeff m), mul_assoc, h.middle_ev_mul hq.le (hF m), Module.End.mul_apply,
    ← Module.End.mul_apply W, (hP.commute_ev h hq.le (hF m)).eq, Module.End.mul_apply, key,
    map_mul O₀.ev, Module.End.mul_apply]
  exact (LinearMap.congr_fun (hP.commute_ev h hq.le (hF m)).eq _).symm

/-- A strand of another label: `P` is composed with the multiplication by `Q(u, x_(q + 1))`. -/
theorem other (hP : Passes O₀ O₁ U D n pre q W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    (hQ : ∀ i j, Q j i = MvPolynomial.rename (Equiv.swap 0 1) (Q i j))
    {e : ℤ} {c : MvPolynomial ℕ k} (hpm : IsPassMap e c P) (hq : q < n)
    (hne : pre 0 ≠ pre (q + 1)) :
    Passes O₀ O₁ U D n pre (q + 1) W
      (P ∘ₗ LinearMap.mulRight _ (passPoly (Q (pre 0) (pre (q + 1))) (q + 1))) := by
  have hcoef : ∀ m, (passPoly (Q (pre 0) (pre (q + 1))) (q + 1)).coeff m ∈
      MvPolynomial.supported k (Set.Ioi q) :=
    coeff_passPoly_mem _ (Set.mem_Ioi.2 (Nat.lt_succ_self q))
  have hsub : {a | 1 ≤ a ∧ a < q ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0} ⊆
      {a | 1 ≤ a ∧ a < q + 1 ∧ pre a = pre 0 ∧ pre (a + 1) = pre 0} :=
    fun a ha => ⟨ha.1, Nat.lt_succ_of_lt ha.2.1, ha.2.2⟩
  refine ⟨Algebra.adjoin_mono (Set.image_mono hsub) hP.mem_adjoin, fun a ha F => ?_, fun L hL v hv j => ?_, fun hq1 L hL hL1 v hv => ?_⟩
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [hP.map_swap a (by omega), Polynomial.map_mul,
      map_passPoly _ _ (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))]
  · have h0 : dragLabels L q q = pre 0 := by simp [dragLabels, hL 0 (Nat.zero_le _)]
    have h1 : dragLabels L q (q + 1) = pre (q + 1) := by simp [dragLabels, hL (q + 1) le_rfl]
    rw [middle_succ, h.middle_congr hq.le hv (G := O₁.ev
        ((X ^ j * passPoly (Q (pre 0) (pre (q + 1))) (q + 1)).eval (MvPolynomial.X q)))
        fun u hu => ?_,
      hP.dot_eval h hq.le (fun r hr => hL r (by omega)) hv fun m => ?_]
    · rfl
    · rw [coeff_X_pow_mul']
      split_ifs
      · exact hcoef _
      · exact Subalgebra.zero_mem _
    · have hne' : dragLabels L q q ≠ dragLabels L q (q + 1) := by rw [h0, h1]; exact hne
      simp only [Module.End.mul_apply]
      rw [h.klr₁.ev_T_of_ne (Nat.zero_le q) hq hne' _ hu,
        h.klr₁.T_sq_ne q (Nat.zero_le _) hq _ hne' _ (h.klr₁.ev_mem _ _ u hu), h0, h1,
        ← Module.End.mul_apply (O₁.ev _), ← map_mul, eval_mul, eval_pow, eval_X, eval_passPoly,
        mul_comm]
      congr 3
      simp
  · have hagree : ∀ r ≤ q, L r = pre r := fun r hr => hL r (by omega)
    have h0 : dragLabels L q q = pre 0 := by simp [dragLabels, hagree 0 (Nat.zero_le _)]
    have h1 : dragLabels L q (q + 1) = pre (q + 1) := by simp [dragLabels, hL (q + 1) le_rfl]
    have h2 : dragLabels L q (q + 1 + 1) = pre 0 := by
      simp [dragLabels, hL1, show ¬ q + 1 + 1 < q by omega, show q + 1 + 1 ≠ q by omega]
    set L' : ℕ → I := L ∘ Equiv.swap (q + 1) (q + 1 + 1) with hL'
    have hL'v : O₀.T (q + 1) v ∈ O₀.state L' := h.klr₀.T_mem (q + 1) (by omega) hq1 L v hv
    have hL'q : ∀ r ≤ q, L' r = pre r := fun r hr => by
      rw [hL', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact hagree r hr
    have hLne : L (q + 1) ≠ L (q + 1 + 1) := by
      rw [hL (q + 1) le_rfl, hL1]; exact hne.symm
    have hswapP : (P 1).map
        (MvPolynomial.rename (Equiv.swap (q + 1) (q + 1 + 1))).toRingHom = P 1 := by
      rw [hP.map_swap (q + 1) (Nat.lt_succ_self q), Polynomial.map_one]
    have hkey : MvPolynomial.rename (Equiv.swap (q + 1) (q + 1 + 1))
        ((P 1 /ₘ (X - C (MvPolynomial.X (q + 1)))).eval (MvPolynomial.X 0)) =
          (P 1 /ₘ (X - C (MvPolynomial.X (q + 1 + 1)))).eval (MvPolynomial.X 0) := by
      rw [rename_eval, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        map_divByMonic _ (monic_X_sub_C _), hswapP, Polynomial.map_sub, map_X, map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X, Equiv.swap_apply_left]
    have hkeyQ : evalTwo (Q (pre (q + 1)) (pre 0)) 1 (MvPolynomial.X (q + 1))
        (MvPolynomial.X (q + 1 + 1) : MvPolynomial ℕ k) =
          (passPoly (Q (pre 0) (pre (q + 1))) (q + 1)).eval (MvPolynomial.X (q + 1 + 1)) := by
      rw [eval_passPoly, hQ (pre 0) (pre (q + 1))]
      exact evalTwo_rename_swap _ _ _
    rw [middle_succ, h.middle_congr hq.le hv (G := O₁.T (q + 1) * O₁.T q * O₁.T (q + 1) +
        O₁.ev ((passPoly (Q (pre 0) (pre (q + 1))) (q + 1) /ₘ
          (X - C (MvPolynomial.X (q + 1 + 1)))).eval (MvPolynomial.X q))) fun u hu => ?_]
    · rw [map_add, LinearMap.add_apply, mul_assoc, h.middle_T_mul (Nat.lt_succ_self q) hq1,
        h.middle_mul_T (Nat.lt_succ_self q) hq1, Module.End.mul_apply, Module.End.mul_apply,
        map_add, hP.dot_eval h hq.le hagree hv fun m => ?_,
        ← Module.End.mul_apply W (O₀.T _), (hP.commute_T h (Nat.lt_succ_self q) hq1).eq,
        Module.End.mul_apply,
        hP.cross hq L' hL'q (by simp [hL', hL1]) _ hL'v,
        ← Module.End.mul_apply (O₀.T _) W, ← (hP.commute_T h (Nat.lt_succ_self q) hq1).eq,
        Module.End.mul_apply, h.klr₀.ev_T_of_ne (by omega) hq1 hLne _ hv,
        h.klr₀.T_sq_ne (q + 1) (by omega) hq1 _ hLne _ (h.klr₀.ev_mem _ L v hv),
        hL (q + 1) le_rfl, hL1]
      · rw [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul, hkey, hkeyQ,
          hpm.divByMonic_map (MvPolynomial.X (q + 1 + 1)) (passPoly _ _), eval_add, eval_smul,
          smul_eq_mul, map_add O₀.ev, LinearMap.add_apply, map_add, map_mul O₀.ev,
          Module.End.mul_apply, add_comm]
      · exact coeff_divByMonic_mem_supported hcoef (Set.mem_Ioi.2 (by omega)) m
    · simp only [Module.End.mul_apply, LinearMap.add_apply]
      rw [h.klr₁.braid_corr q (Nat.zero_le _) (by omega) _ (h0.trans h2.symm)
        (by rw [h0, h1]; exact hne) u hu, h0, h1, divDiff_eq_eval_divByMonic]
      rfl

/-- At the end of the box the crossings of the blocks commute with a loop with dots. -/
theorem comm_loop (hP : Passes O₀ O₁ U D n pre n W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    {L : ℕ → I} (hL : ∀ r ≤ n, L r = pre r) (p : ℕ) :
    ∀ v ∈ O₀.state L, W v ∈ O₀.state L ∧
      W (middle O₁ U D n (O₁.ev (MvPolynomial.X n ^ p)) v) =
        middle O₁ U D n (O₁.ev (MvPolynomial.X n ^ p)) (W v) := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hP.mem_adjoin
  · rintro _ ⟨a, ⟨ha1, han, h1, h2⟩, rfl⟩ v hv
    rw [← hL a han.le, ← hL 0 (Nat.zero_le n)] at h1
    rw [← hL (a + 1) han, ← hL 0 (Nat.zero_le n)] at h2
    refine ⟨h.klr₀.T_mem_of_eq ha1 han (h1.trans h2.symm) hv, ?_⟩
    have hu := h.klr₁.ev_mem (MvPolynomial.X n ^ p) _ _ (h.nilCyc_mem le_rfl hv)
    simp only [middle_apply]
    rw [← h.D_T a ha1 han, h.T_nilCycUp ha1 h1 h2 han le_rfl hu,
      ← Module.End.mul_apply (O₁.T (a - 1)) (O₁.ev _), map_pow,
      ((h.klr₁.T_dot (a - 1) n (Nat.zero_le _) (by omega) (by omega) (by omega)).pow_right p).eq,
      Module.End.mul_apply, h.T_nilCyc ha1 h1 h2 han le_rfl (h.U_mem L v hv),
      h.U_T a ha1 han]
  · intro r v hv
    simp only [Module.algebraMap_end_apply, map_smul]
    exact ⟨Submodule.smul_mem _ _ hv, trivial⟩
  · intro x y _ _ hx hy v hv
    simp only [LinearMap.add_apply, map_add]
    exact ⟨Submodule.add_mem _ (hx v hv).1 (hy v hv).1, by rw [(hx v hv).2, (hy v hv).2]⟩
  · intro x y _ _ hx hy v hv
    simp only [Module.End.mul_apply]
    exact ⟨(hx _ (hy v hv).1).1, by rw [(hy v hv).2, (hx _ (hy v hv).1).2]⟩

/-- At the end of the box, on the image of the crossings of the blocks, the loop is the scalar. -/
theorem loop_eq_smul (hP : Passes O₀ O₁ U D n pre n W P) (h : IsPassSetting Q O₀ O₁ U D μ n)
    {e : ℤ} {c : k} (hpm : IsPassMap e (MvPolynomial.C c) P) {p : ℕ} (hp : (p : ℤ) + e = 0)
    {L : ℕ → I} (hL : ∀ r ≤ n, L r = pre r) {v : N₀} (hv : v ∈ O₀.state L) :
    middle O₁ U D n (O₁.ev (MvPolynomial.X n ^ p)) (W v) = c • W v := by
  rw [← (hP.comm_loop h hL p v hv).2, hP.dot L hL v hv p, hpm.map_X_pow_eq_C hp, eval_C,
    ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]

end Passes

end FloerLinks.Webster
