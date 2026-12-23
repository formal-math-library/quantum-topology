/-
The value of the network of a formula: a monomial times the number of satisfying assignments.
-/
import Canon.Lemmas.JonesDichotomy.CodeOps
import Mathlib.Data.List.GetD
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The value of the counting network of a formula

The network `JonesDichotomy.cnfNet` of a formula in conjunctive normal form with `V` variables is
a list of code operators on the words of bits of its blocks.  This file computes the entry of its
matrix at the zero word: it is the monomial `JonesDichotomy.netScalar` times the number of
satisfying assignments of the formula.

The proof follows the column of the zero word through the network.  The operators of the
variables turn it into a multiple of the sum of the words of all assignments.  On the word of one
assignment, the operators of an occurrence of a literal load the block of the occurrence with the
negated literal, up to `δ⁻⁶` or `-δ⁻¹⁸`; closing the blocks of the variables costs `δ⁻²` each;
the operators of a clause with `m` literals multiply by `-Δ₂ κ ^ m δ ^ (-(4 + 6 m))` if one of its
literals holds and by zero otherwise, and empty its blocks.  At the end every block is `false`,
and the sum over the assignments counts those that satisfy the formula.

## Main statements

* `JonesDichotomy.netMatrix_cnfNet_apply`: the column of the zero word of the network of a
  formula; it vanishes off the zero word.
* `JonesDichotomy.netMatrix_cnfNet`: the entry at the zero word of the network of a formula.
-/

namespace JonesDichotomy

open Matrix

variable {K : Type*} [Field K]

/-- The basis vector of the word of `B` blocks read off a function on all natural numbers. -/
private def code (K : Type*) [Field K] (B : ℕ) (f : ℕ → Bool) : (Fin B → Bool) → K :=
  Pi.single (fun j : Fin B => f j) 1

/-- A matrix of one block, on the basis vector of a word: the two values of the block. -/
private theorem placeOne_mulVec_code {B b : ℕ} (hb : b < B) (M : Bool → Bool → K) (f : ℕ → Bool) :
    (placeOne B b M).mulVec (code K B f) =
      M false (f b) • code K B (Function.update f b false) +
        M true (f b) • code K B (Function.update f b true) := by
  funext s'
  rw [code, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, placeOne, dif_pos hb, Pi.add_apply, Pi.smul_apply, code,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hc : ∀ j : Fin B, (j : ℕ) ≠ b → s' j = f j
  · rw [if_pos hc]
    cases hx : s' ⟨b, hb⟩
    · rw [if_pos, if_neg, add_zero]
      · intro h
        have := congrFun h ⟨b, hb⟩
        simp [hx] at this
      · funext j
        by_cases hj : (j : ℕ) = b
        · have : j = ⟨b, hb⟩ := Fin.ext hj
          subst this
          simp [hx]
        · simp [Function.update_of_ne hj, hc j hj]
    · rw [if_neg, if_pos, zero_add]
      · funext j
        by_cases hj : (j : ℕ) = b
        · have : j = ⟨b, hb⟩ := Fin.ext hj
          subst this
          simp [hx]
        · simp [Function.update_of_ne hj, hc j hj]
      · intro h
        have := congrFun h ⟨b, hb⟩
        simp [hx] at this
  · rw [if_neg hc, if_neg, if_neg, add_zero]
    · intro h
      apply hc
      intro j hj
      rw [h]
      simp [Function.update_of_ne hj]
    · intro h
      apply hc
      intro j hj
      rw [h]
      simp [Function.update_of_ne hj]

/-- A weight of two blocks multiplies the basis vector of a word. -/
private theorem placeDiag_mulVec_code {B a b : ℕ} (ha : a < B) (hb : b < B) (G : Bool → Bool → K)
    (f : ℕ → Bool) :
    (placeDiag B a b G).mulVec (code K B f) = G (f a) (f b) • code K B f := by
  rw [code, placeDiag, Matrix.diagonal_mulVec_single, dif_pos ⟨ha, hb⟩, mul_one]
  funext s'
  simp [Pi.single_apply]

/-- The matrix of the empty list of code operators. -/
private theorem netMatrix_nil (δ : K) (B : ℕ) : netMatrix δ B [] = 1 := by
  simp [netMatrix]

/-- The first operator of a list acts first. -/
private theorem netMatrix_cons (δ : K) (B : ℕ) (op : CodeOp) (ops : List CodeOp) :
    netMatrix δ B (op :: ops) = netMatrix δ B ops * opMatrix δ B op := by
  simp [netMatrix, List.reverse_cons, List.map_append, List.prod_append]

/-- The matrix of two lists of code operators, one after the other. -/
private theorem netMatrix_append (δ : K) (B : ℕ) (l₁ l₂ : List CodeOp) :
    netMatrix δ B (l₁ ++ l₂) = netMatrix δ B l₂ * netMatrix δ B l₁ := by
  simp [netMatrix, List.reverse_append, List.map_append, List.prod_append]

/-- The first operator of a list acts first, on vectors. -/
private theorem netMatrix_cons_mulVec (δ : K) (B : ℕ) (op : CodeOp) (ops : List CodeOp)
    (x : (Fin B → Bool) → K) :
    (netMatrix δ B (op :: ops)).mulVec x =
      (netMatrix δ B ops).mulVec ((opMatrix δ B op).mulVec x) := by
  rw [netMatrix_cons, Matrix.mulVec_mulVec]

/-- The matrix of two lists of code operators, one after the other, on vectors. -/
private theorem netMatrix_append_mulVec (δ : K) (B : ℕ) (l₁ l₂ : List CodeOp)
    (x : (Fin B → Bool) → K) :
    (netMatrix δ B (l₁ ++ l₂)).mulVec x =
      (netMatrix δ B l₂).mulVec ((netMatrix δ B l₁).mulVec x) := by
  rw [netMatrix_append, Matrix.mulVec_mulVec]

/-- The code operator of kind `0` is `p₂`. -/
private theorem opMatrix_zero (δ : K) (B b c : ℕ) :
    opMatrix δ B (0, b, c) = placeOne B b (mP δ) := rfl

/-- The code operator of kind `1` is `q₂`. -/
private theorem opMatrix_one (δ : K) (B b c : ℕ) :
    opMatrix δ B (1, b, c) = placeOne B b (mQ δ) := rfl

/-- The code operator of kind `2` is `p₁`. -/
private theorem opMatrix_two (δ : K) (B b c : ℕ) :
    opMatrix δ B (2, b, c) = placeOne B b m0 := rfl

/-- The code operator of kind `3` is the weight `Δ₂` on `false`. -/
private theorem opMatrix_three (δ : K) (B b c : ℕ) :
    opMatrix δ B (3, b, c) = placeOne B b (mLam (δ ^ 2 - 1)) := rfl

/-- The code operator of kind `4` is the weight `κ` on `false`. -/
private theorem opMatrix_four (δ : K) (B b c : ℕ) :
    opMatrix δ B (4, b, c) = placeOne B b (mLam (1 - (δ ^ 2 - 1)⁻¹)) := rfl

/-- The code operator of kind `5` is `q₂ - Δ₂⁻¹ p₂`. -/
private theorem opMatrix_five (δ : K) (B b c : ℕ) :
    opMatrix δ B (5, b, c) = placeOne B b (mNeg δ) := rfl

/-- The code operator of kind `6` is the equality of two blocks. -/
private theorem opMatrix_six (δ : K) (B b c : ℕ) :
    opMatrix δ B (6, b, c) = placeDiag B b c (gE δ) := rfl

/-- The code operator of kind `7` is the disjunction of two blocks. -/
private theorem opMatrix_seven (δ : K) (B b c : ℕ) :
    opMatrix δ B (7, b, c) = placeDiag B b c (gO δ) := rfl

/-- The copy: `p₂` on a block in the state `false`, then the equality with a block `a`. -/
private theorem netMatrix_copy_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B a c : ℕ}
    (ha : a < B) (hc : c < B) (hac : a ≠ c) (f : ℕ → Bool) (hf : f c = false) :
    (netMatrix δ B [(0, c, 0), (6, a, c)]).mulVec (code K B f) =
      δ⁻¹ ^ 6 • code K B (Function.update f c (f a)) := by
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec]
  rw [opMatrix_zero, placeOne_mulVec_code hc, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, opMatrix_six, placeDiag_mulVec_code ha hc, placeDiag_mulVec_code ha hc]
  simp only [Function.update_self, Function.update_of_ne hac, hf]
  cases hfa : f a <;> simp only [mP, gE, smul_smul, if_true, Bool.false_eq_true, if_false,
    smul_zero, add_zero, zero_add, zero_smul, reduceCtorEq] <;> congr 1 <;> field_simp

/-- Closing a block: `p₂`, then `p₁`. -/
private theorem netMatrix_discard_mulVec_code {δ : K} {B b : ℕ} (hb : b < B) (f : ℕ → Bool) :
    (netMatrix δ B [(0, b, 0), (2, b, 0)]).mulVec (code K B f) =
      δ⁻¹ ^ 2 • code K B (Function.update f b false) := by
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec]
  rw [opMatrix_zero, placeOne_mulVec_code hb, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, opMatrix_two, placeOne_mulVec_code hb, placeOne_mulVec_code hb]
  simp only [Function.update_self, Function.update_idem, m0, mP, and_self, if_true,
    Bool.false_eq_true, if_false, and_false, false_and, zero_smul, add_zero, smul_zero,
    one_smul, Bool.true_eq_false]
  congr 1
  field_simp

/-- The core of the negation: on a block `c` with a copy `F`, the operator `q₂ - Δ₂⁻¹ p₂`, the
disjunction with the copy, and the weight `Δ₂`. -/
private theorem netMatrix_negCore_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B c F : ℕ}
    (hc : c < B) (hF : F < B) (hcF : c ≠ F) (g : ℕ → Bool) (hg : g F = g c) :
    (netMatrix δ B [(5, c, 0), (7, F, c), (3, c, 0)]).mulVec (code K B g) =
      -δ⁻¹ ^ 4 • code K B (Function.update g c (!g c)) := by
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec]
  rw [opMatrix_five, placeOne_mulVec_code hc, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, opMatrix_seven, placeDiag_mulVec_code hF hc,
    placeDiag_mulVec_code hF hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, opMatrix_three, placeOne_mulVec_code hc,
    placeOne_mulVec_code hc]
  simp only [Function.update_self, Function.update_of_ne hcF.symm, Function.update_idem, hg]
  cases hgc : g c
  · simp only [mNeg, mQ, mP, gO, mLam, Bool.false_eq_true, if_false, if_true, Bool.or_self,
      Bool.or_true, Bool.and_true, Bool.and_self, Bool.true_eq_false, zero_smul, smul_zero,
      add_zero, zero_add, smul_smul, Bool.not_false, one_smul, zero_mul]
    congr 1
    field_simp
    ring
  · simp only [mNeg, mQ, mP, gO, mLam, Bool.false_eq_true, if_false, if_true, Bool.or_self,
      Bool.and_self, Bool.true_eq_false, zero_smul, add_zero, zero_add, smul_smul,
      Bool.not_true, one_smul, Bool.or_false, Bool.and_false]
    have h0 : (1 - (δ ^ 2 - 1) / δ ^ 2 - (δ ^ 2 - 1)⁻¹ * ((δ ^ 2 - 1) / δ ^ 2)) = 0 := by
      field_simp
      ring
    rw [h0, zero_mul, zero_smul, add_zero]
    congr 1
    field_simp
    ring

/-- The operators of an occurrence of a literal load its block with the negated literal. -/
private theorem netMatrix_occOps_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B V o : ℕ}
    {l : ℕ × Bool} (hl : l.1 < V) (hB : V + 2 * o + 1 < B) (f : ℕ → Bool)
    (hf0 : f (V + 2 * o) = false) (hf1 : f (V + 2 * o + 1) = false) :
    (netMatrix δ B (occOps V o l)).mulVec (code K B f) =
      (if l.2 then -δ⁻¹ ^ 18 else δ⁻¹ ^ 6) •
        code K B (Function.update f (V + 2 * o) (f l.1 != l.2)) := by
  have hc : V + 2 * o < B := by omega
  have hac : l.1 ≠ V + 2 * o := by omega
  have hcF : V + 2 * o ≠ V + 2 * o + 1 := by omega
  rw [occOps, netMatrix_append_mulVec,
    netMatrix_copy_mulVec_code hδ hΔ (by omega) hc hac f hf0, Matrix.mulVec_smul]
  rcases l with ⟨x, _ | _⟩
  · simp only [Bool.false_eq_true, if_false, netMatrix_nil, Matrix.one_mulVec, Bool.bne_false]
  · simp only [if_true]
    rw [show [((0 : Fin 8), V + 2 * o + 1, 0), (6, V + 2 * o, V + 2 * o + 1),
        (5, V + 2 * o, 0), (7, V + 2 * o + 1, V + 2 * o), (3, V + 2 * o, 0),
        (0, V + 2 * o + 1, 0), (2, V + 2 * o + 1, 0)] =
        [((0 : Fin 8), V + 2 * o + 1, 0), (6, V + 2 * o, V + 2 * o + 1)] ++
          ([(5, V + 2 * o, 0), (7, V + 2 * o + 1, V + 2 * o), (3, V + 2 * o, 0)] ++
            [(0, V + 2 * o + 1, 0), (2, V + 2 * o + 1, 0)]) from rfl,
      netMatrix_append_mulVec, netMatrix_append_mulVec,
      netMatrix_copy_mulVec_code hδ hΔ hc hB hcF _
        (by rw [Function.update_of_ne hcF.symm]; exact hf1),
      Matrix.mulVec_smul,
      netMatrix_negCore_mulVec_code hδ hΔ hc hB hcF _
        (by rw [Function.update_self, Function.update_of_ne hcF, Function.update_self]),
      Matrix.mulVec_smul, Matrix.mulVec_smul, netMatrix_discard_mulVec_code hB, smul_smul,
      smul_smul, smul_smul]
    congr 1
    · field_simp
    · congr 1
      funext j
      by_cases hj : j = V + 2 * o + 1
      · subst hj
        simp [hf1]
      · by_cases hj' : j = V + 2 * o
        · subst hj'
          simp
        · simp [Function.update_of_ne hj, Function.update_of_ne hj']

/-- Closing a list of blocks. -/
private theorem netMatrix_discardOps_mulVec_code {δ : K} {B : ℕ} (bs : List ℕ)
    (hbs : ∀ b ∈ bs, b < B) (f : ℕ → Bool) :
    (netMatrix δ B (discardOps bs)).mulVec (code K B f) =
      δ⁻¹ ^ (2 * bs.length) • code K B (fun j => if j ∈ bs then false else f j) := by
  induction bs generalizing f with
  | nil => simp [discardOps, netMatrix_nil]
  | cons b bs ih =>
    have hb : b < B := hbs b List.mem_cons_self
    rw [show discardOps (b :: bs) = [((0 : Fin 8), b, 0), (2, b, 0)] ++ discardOps bs from by
      simp [discardOps], netMatrix_append_mulVec, netMatrix_discard_mulVec_code hb,
      Matrix.mulVec_smul, ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')), smul_smul]
    congr 1
    · rw [List.length_cons, ← pow_add]
      congr 1
      ring
    · congr 1
      funext j
      by_cases hj : j = b
      · subst hj
        simp
      · simp [hj]

/-- The disjunction of a hidden block with a rail and the two weights `κ`. -/
private theorem netMatrix_rail_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B h r : ℕ}
    (hh : h < B) (hr : r < B) (hrh : r ≠ h) (g : ℕ → Bool) :
    (netMatrix δ B [(7, h, r), (4, h, 0), (4, r, 0)]).mulVec (code K B g) =
      (if g h = true ∨ g r = true then (1 - (δ ^ 2 - 1)⁻¹) * δ⁻¹ ^ 4 else 0) • code K B g := by
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec]
  rw [opMatrix_seven, opMatrix_four, opMatrix_four]
  simp only [placeDiag_mulVec_code hh hr, Matrix.mulVec_smul, placeOne_mulVec_code hh,
    Matrix.mulVec_add, placeOne_mulVec_code hr]
  simp only [Function.update_of_ne hrh]
  have e2 : ∀ x y, x = g h → y = g r →
      Function.update (Function.update g h x) r y = g := by
    rintro x y rfl rfl
    rw [Function.update_eq_self, Function.update_eq_self]
  cases hgh : g h <;> cases hgr : g r <;>
    simp only [gO, mLam, Bool.false_eq_true, if_false, if_true, Bool.or_self, Bool.or_true,
      Bool.and_true, Bool.and_self, Bool.true_eq_false, zero_smul, add_zero, zero_add,
      smul_smul, one_smul, Bool.or_false, Bool.and_false, zero_mul, or_self, or_true, true_or,
      one_mul]
  all_goals rw [e2 _ _ hgh.symm hgr.symm]
  all_goals congr 1
  all_goals field_simp

/-- The disjunctions of a hidden block with its rails. -/
private theorem netMatrix_rails_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B h : ℕ}
    (hh : h < B) (rails : List ℕ) (hr : ∀ r ∈ rails, r < B ∧ r ≠ h) (g : ℕ → Bool) :
    (netMatrix δ B (rails.flatMap fun r => [(7, h, r), (4, h, 0), (4, r, 0)])).mulVec
        (code K B g) =
      (if g h = true ∨ ∀ r ∈ rails, g r = true then
        ((1 - (δ ^ 2 - 1)⁻¹) * δ⁻¹ ^ 4) ^ rails.length else 0) • code K B g := by
  induction rails with
  | nil => simp [netMatrix_nil]
  | cons r rs ih =>
    have hr' := hr r List.mem_cons_self
    rw [List.flatMap_cons, netMatrix_append_mulVec,
      netMatrix_rail_mulVec_code hδ hΔ hh hr'.1 hr'.2, Matrix.mulVec_smul,
      ih (fun b' hb' => hr b' (List.mem_cons_of_mem _ hb')), smul_smul]
    congr 1
    generalize (1 - (δ ^ 2 - 1)⁻¹) * δ⁻¹ ^ 4 = a
    by_cases h1 : g h = true
    · simp only [h1, true_or, if_true, List.length_cons, pow_succ]
      ring
    · by_cases h2 : g r = true
      · by_cases h3 : ∀ r ∈ rs, g r = true
        · simp [h1, h2, pow_succ, mul_comm]
        · simp [h1, h2, h3]
      · simp [h1, h2]

/-- **The clause.** On a word whose hidden block is `false`, the operators of a clause multiply
by `-Δ₂ κ ^ m δ ^ (-(4 + 6 m))` if some rail is `false` and by zero otherwise, and set the
rails `false`. -/
private theorem netMatrix_clauseOps_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B h : ℕ}
    (hh : h < B) (rails : List ℕ) (hr : ∀ r ∈ rails, r < B ∧ r ≠ h) (f : ℕ → Bool)
    (hf : f h = false) :
    (netMatrix δ B (clauseOps h rails)).mulVec (code K B f) =
      (if ∀ r ∈ rails, f r = true then 0 else
        -((δ ^ 2 - 1) * (1 - (δ ^ 2 - 1)⁻¹) ^ rails.length * δ⁻¹ ^ (4 + 6 * rails.length))) •
        code K B (fun j => if j ∈ rails then false else f j) := by
  have hbs : ∀ b ∈ h :: rails, b < B := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hh
    · exact (hr b hb).1
  have e1 : (fun j => if j ∈ h :: rails then false else f j) =
      fun j => if j ∈ rails then false else f j := by
    funext j
    by_cases hj : j = h
    · subst hj
      simp [hf]
    · simp [hj]
  have e2 : (fun j => if j ∈ h :: rails then false else Function.update f h true j) =
      fun j => if j ∈ rails then false else f j := by
    funext j
    by_cases hj : j = h
    · subst hj
      simp [hf]
    · simp [hj]
  rw [clauseOps, netMatrix_append_mulVec, netMatrix_append_mulVec]
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec]
  rw [opMatrix_one]
  simp only [placeOne_mulVec_code hh, Matrix.mulVec_add, Matrix.mulVec_smul,
    netMatrix_rails_mulVec_code hδ hΔ hh rails hr,
    netMatrix_discardOps_mulVec_code _ hbs, Function.update_self, hf]
  rw [show Function.update f h false = f from by rw [← hf, Function.update_eq_self], e1, e2]
  simp only [Bool.false_eq_true, false_or, true_or, if_true, smul_smul, ← add_smul]
  congr 1
  have hm : mQ δ false false = 1 - δ⁻¹ ^ 2 := by simp [mQ, mP]
  have hm' : mQ δ true false = -((δ ^ 2 - 1) * δ⁻¹ ^ 2) := by
    simp [mQ, mP, div_eq_mul_inv]
  rw [hm, hm']
  have hd : δ⁻¹ ^ 2 * δ ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hδ, one_pow]
  generalize (1 - (δ ^ 2 - 1)⁻¹) = κ
  by_cases hall : ∀ r ∈ rails, f r = true
  · rw [if_pos hall, if_pos hall]
    linear_combination (-((κ * δ⁻¹ ^ 4) ^ rails.length) *
      δ⁻¹ ^ (2 * (h :: rails).length)) * hd
  · rw [if_neg hall, if_neg hall, List.length_cons]
    ring

/-- The word of an assignment of `V` variables, `false` on the other blocks, as a function on
all natural numbers. -/
private def word {V : ℕ} (σ : Fin V → Bool) : ℕ → Bool :=
  fun j => if h : j < V then σ ⟨j, h⟩ else false

/-- The assignment with one more variable. -/
private theorem word_snoc {V : ℕ} (σ : Fin V → Bool) (b : Bool) :
    word (Fin.snoc σ b : Fin (V + 1) → Bool) = Function.update (word σ) V b := by
  funext j
  by_cases hj : j = V
  · subst hj
    simp [word, Fin.snoc]
  · rw [Function.update_of_ne hj]
    by_cases hj' : j < V
    · have : j < V + 1 := by omega
      simp [word, Fin.snoc, hj', this]
    · have : ¬ j < V + 1 := by omega
      simp [word, hj', this]

/-- A sum over the assignments of `V + 1` variables, by the value of the last variable. -/
private theorem sum_word_succ {M : Type*} [AddCommMonoid M] (F : (ℕ → Bool) → M) (V : ℕ) :
    ∑ τ : Fin (V + 1) → Bool, F (word τ) =
      ∑ σ : Fin V → Bool, (F (word σ) + F (Function.update (word σ) V true)) := by
  rw [← (Fin.snocEquiv fun _ : Fin (V + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk]
  rw [word_snoc, word_snoc, add_comm]
  congr 2
  funext j
  by_cases hj : j = V
  · subst hj
    simp [word]
  · rw [Function.update_of_ne hj]

/-- The operators of one variable: `p₂`, then the weight `Δ₂`. -/
private theorem netMatrix_root_mulVec_code {δ : K} (hδ : δ ≠ 0) {B v : ℕ} (hv : v < B)
    (f : ℕ → Bool) (hf : f v = false) :
    (netMatrix δ B [(0, v, 0), (3, v, 0)]).mulVec (code K B f) =
      ((δ ^ 2 - 1) * δ⁻¹ ^ 2) • (code K B f + code K B (Function.update f v true)) := by
  simp only [netMatrix_cons_mulVec, netMatrix_nil, Matrix.one_mulVec, opMatrix_zero,
    opMatrix_three, placeOne_mulVec_code hv, Matrix.mulVec_add, Matrix.mulVec_smul,
    Function.update_self, Function.update_idem, hf]
  rw [show Function.update f v false = f from by rw [← hf, Function.update_eq_self]]
  simp only [mP, mLam, Bool.false_eq_true, if_false, if_true, zero_smul, add_zero, zero_add,
    smul_smul, smul_add, Bool.true_eq_false]
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

/-- The operators of the variables spread the zero word over all assignments. -/
private theorem netMatrix_rootOps_mulVec_code {δ : K} (hδ : δ ≠ 0) {B V : ℕ} (hV : V ≤ B) :
    (netMatrix δ B (rootOps V)).mulVec (code K B fun _ => false) =
      ((δ ^ 2 - 1) * δ⁻¹ ^ 2) ^ V • ∑ σ : Fin V → Bool, code K B (word σ) := by
  induction V with
  | zero =>
    simp only [rootOps, List.range_zero, List.flatMap_nil, netMatrix_nil, Matrix.one_mulVec,
      pow_zero, one_smul, Finset.univ_unique, Finset.sum_singleton]
    congr 1
  | succ V ih =>
    rw [show rootOps (V + 1) = rootOps V ++ [((0 : Fin 8), V, 0), (3, V, 0)] from by
      simp [rootOps, List.range_succ], netMatrix_append_mulVec, ih (by omega),
      Matrix.mulVec_smul, Matrix.mulVec_sum, sum_word_succ,
      pow_succ ((δ ^ 2 - 1) * δ⁻¹ ^ 2) V, mul_smul]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [netMatrix_root_mulVec_code hδ (by omega) _ (by simp [word])]

/-- The word after the occurrences of the literals `ls`: the block `V + 2 o` of the occurrence
`o` holds the negated literal. -/
private def loaded (V : ℕ) (ls : List (ℕ × Bool)) (f : ℕ → Bool) : ℕ → Bool := fun j =>
  if V ≤ j ∧ (j - V) % 2 = 0 ∧ (j - V) / 2 < ls.length then
    (f (ls.getD ((j - V) / 2) (0, false)).1 != (ls.getD ((j - V) / 2) (0, false)).2)
  else f j

/-- One more occurrence loads one more block. -/
private theorem loaded_append_singleton (V : ℕ) (ls : List (ℕ × Bool)) (l : ℕ × Bool)
    (f : ℕ → Bool) :
    loaded V (ls ++ [l]) f =
      Function.update (loaded V ls f) (V + 2 * ls.length) (f l.1 != l.2) := by
  funext j
  by_cases hj : j = V + 2 * ls.length
  · subst hj
    have h1 : V + 2 * ls.length - V = 2 * ls.length := by omega
    simp [loaded, h1]
  · rw [Function.update_of_ne hj]
    unfold loaded
    by_cases hc : V ≤ j ∧ (j - V) % 2 = 0 ∧ (j - V) / 2 < ls.length
    · have hc' : V ≤ j ∧ (j - V) % 2 = 0 ∧ (j - V) / 2 < (ls ++ [l]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [if_pos hc, if_pos hc', List.getD_append _ _ _ _ hc.2.2]
    · have hc' : ¬ (V ≤ j ∧ (j - V) % 2 = 0 ∧ (j - V) / 2 < (ls ++ [l]).length) := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [if_neg hc, if_neg hc']

/-- The operators of the occurrences load the blocks of the occurrences. -/
private theorem netMatrix_occs_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B V : ℕ}
    (ls : List (ℕ × Bool)) (hls : ∀ l ∈ ls, l.1 < V) (hB : V + 2 * ls.length ≤ B)
    (f : ℕ → Bool) (hf : ∀ j, V ≤ j → f j = false) :
    (netMatrix δ B (ls.zipIdx.flatMap fun p => occOps V p.2 p.1)).mulVec (code K B f) =
      (ls.map fun l => if l.2 then -δ⁻¹ ^ 18 else δ⁻¹ ^ 6).prod • code K B (loaded V ls f) := by
  induction ls using List.reverseRecOn with
  | nil =>
    simp only [List.zipIdx_nil, List.flatMap_nil, netMatrix_nil, Matrix.one_mulVec,
      List.map_nil, List.prod_nil, one_smul]
    congr 1
    funext j
    simp [loaded]
  | append_singleton ls l ih =>
    rw [List.length_append, List.length_singleton] at hB
    have hl : l.1 < V := hls l (by simp)
    have h0 : loaded V ls f (V + 2 * ls.length) = false := by
      have h1 : V + 2 * ls.length - V = 2 * ls.length := by omega
      simp [loaded, h1, hf (V + 2 * ls.length) (by omega)]
    have h1 : loaded V ls f (V + 2 * ls.length + 1) = false := by
      have h1 : (V + 2 * ls.length + 1 - V) % 2 = 1 := by omega
      simp [loaded, h1, hf (V + 2 * ls.length + 1) (by omega)]
    have h2 : loaded V ls f l.1 = f l.1 := by
      have h1 : ¬ V ≤ l.1 := by omega
      simp [loaded, h1]
    rw [List.zipIdx_append, List.flatMap_append, netMatrix_append_mulVec,
      ih (fun l' hl' => hls l' (by simp [hl'])) (by omega), Matrix.mulVec_smul]
    simp only [List.zipIdx_singleton, List.flatMap_singleton, zero_add]
    rw [netMatrix_occOps_mulVec_code hδ hΔ hl (by omega) _ h0 h1, smul_smul, h2,
      loaded_append_singleton, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton]

/-- A property of the members of a list, by their places. -/
private theorem forall_getD_iff {α : Type*} (c : List α) (d : α) (P : α → Prop) :
    (∀ j < c.length, P (c.getD j d)) ↔ ∀ l ∈ c, P l := by
  constructor
  · intro h l hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have := h j hj
    rwa [List.getD_eq_getElem _ _ hj] at this
  · intro h j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)

/-- The blocks of `n` successive occurrences from the occurrence `o` on. -/
private theorem mem_rails_iff (V o n j : ℕ) :
    j ∈ (List.range n).map (fun t => V + 2 * (o + t)) ↔
      V + 2 * o ≤ j ∧ j < V + 2 * (o + n) ∧ (j - V) % 2 = 0 := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    omega
  · intro h
    exact ⟨(j - V) / 2 - o, by omega, by omega⟩

/-- The operators of the clauses, on a word whose rails hold the negated literals for an
assignment `τ` and whose hidden blocks are `false`. -/
private theorem netMatrix_clauses_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) {B V H : ℕ}
    (τ : ℕ → Bool) (Ψ : CNF) (o i : ℕ) (hH : V + 2 * (o + Ψ.flatten.length) ≤ H)
    (hB : H + i + Ψ.length ≤ B) (g : ℕ → Bool) (hg : ∀ k, i ≤ k → g (H + k) = false)
    (hrail : ∀ k < Ψ.flatten.length, g (V + 2 * (o + k)) =
      (τ (Ψ.flatten.getD k (0, false)).1 != (Ψ.flatten.getD k (0, false)).2)) :
    (netMatrix δ B (((clauseRails V o Ψ).zipIdx i).flatMap fun p =>
        clauseOps (H + p.2) p.1)).mulVec (code K B g) =
      (Ψ.map fun c => if ∀ l ∈ c, (τ l.1 != l.2) = true then (0 : K) else
          -((δ ^ 2 - 1) * (1 - (δ ^ 2 - 1)⁻¹) ^ c.length * δ⁻¹ ^ (4 + 6 * c.length))).prod •
        code K B (fun j => if V + 2 * o ≤ j ∧ j < V + 2 * (o + Ψ.flatten.length) ∧
          (j - V) % 2 = 0 then false else g j) := by
  induction Ψ generalizing o i g with
  | nil =>
    have hnil : clauseRails V o ([] : CNF) = [] := rfl
    simp only [hnil, List.zipIdx_nil, List.flatMap_nil, netMatrix_nil,
      Matrix.one_mulVec, List.map_nil, List.prod_nil, one_smul, List.flatten_nil,
      List.length_nil, add_zero]
    congr 1
    funext j
    rw [if_neg]
    omega
  | cons c Ψ ih =>
    rw [List.flatten_cons, List.length_append] at hH
    rw [List.length_cons] at hB
    have hrails : ∀ r ∈ (List.range c.length).map (fun j => V + 2 * (o + j)),
        r < B ∧ r ≠ H + i := by
      intro r hr
      rw [mem_rails_iff] at hr
      constructor <;> omega
    have hcond : (∀ r ∈ (List.range c.length).map (fun j => V + 2 * (o + j)), g r = true) ↔
        ∀ l ∈ c, (τ l.1 != l.2) = true := by
      rw [← forall_getD_iff c (0, false) fun l => (τ l.1 != l.2) = true]
      simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      rw [hrail j (by rw [List.flatten_cons, List.length_append]; omega), List.flatten_cons,
        List.getD_append _ _ _ _ hj]
    have hcons : clauseRails V o (c :: Ψ) =
        (List.range c.length).map (fun j => V + 2 * (o + j)) ::
          clauseRails V (o + c.length) Ψ := rfl
    rw [hcons, List.zipIdx_cons, List.flatMap_cons, netMatrix_append_mulVec,
      netMatrix_clauseOps_mulVec_code hδ hΔ (by omega) _ hrails g (hg i le_rfl),
      Matrix.mulVec_smul,
      ih (o + c.length) (i + 1) (by omega) (by omega) _ ?_ ?_, smul_smul, List.map_cons,
      List.prod_cons]
    · congr 1
      · congr 1
        simp only [hcond, List.length_map, List.length_range]
      · congr 1
        funext j
        simp only [mem_rails_iff, List.flatten_cons, List.length_append]
        split_ifs <;> first | rfl | (exfalso; omega)
    · intro k hk
      simp only [mem_rails_iff]
      rw [hg k (by omega)]
      simp
    · intro k hk
      have hnot : ¬ (V + 2 * (o + c.length + k) ∈
          (List.range c.length).map (fun j => V + 2 * (o + j))) := by
        rw [mem_rails_iff]
        omega
      rw [if_neg hnot, show V + 2 * (o + c.length + k) = V + 2 * (o + (c.length + k)) from by
        ring, hrail (c.length + k) (by rw [List.flatten_cons, List.length_append]; omega),
        List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- A product of factors some of which are replaced by zero. -/
private theorem prod_map_ite_zero {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (w : α → K) :
    (l.map fun c => if P c then (0 : K) else w c).prod =
      if ∃ c ∈ l, P c then 0 else (l.map w).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases ha : P a
    · simp [ha]
    · by_cases hl : ∃ c ∈ l, P c
      · simp [ha, hl]
      · simp [ha, hl]

/-- A product of factors that take two values. -/
private theorem prod_map_ite_pow {α : Type*} (l : List α) (p : α → Bool) (a b : K) :
    (l.map fun x => if p x then a else b).prod =
      a ^ (l.filter p).length * b ^ (l.filter fun x => !p x).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases hp : p x
    · simp [hp, pow_succ]
      ring
    · simp [hp, pow_succ]
      ring

/-- The product of the monomials of the clauses of a formula. -/
private theorem prod_map_clauseWeight (δ : K) (Φ : CNF) :
    (Φ.map fun c => -((δ ^ 2 - 1) * (1 - (δ ^ 2 - 1)⁻¹) ^ c.length *
        δ⁻¹ ^ (4 + 6 * c.length))).prod =
      (-1) ^ Φ.length * (δ ^ 2 - 1) ^ Φ.length * (1 - (δ ^ 2 - 1)⁻¹) ^ Φ.flatten.length *
        δ⁻¹ ^ (4 * Φ.length + 6 * Φ.flatten.length) := by
  induction Φ with
  | nil => simp
  | cons c Φ ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatten_cons, List.length_append,
      List.length_cons]
    ring

/-- The operators after those of the variables, on the word of an assignment. -/
private theorem netMatrix_tail_mulVec_code {δ : K} (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ)
    (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) (σ : Fin V → Bool) :
    (netMatrix δ (V + 2 * Φ.flatten.length + Φ.length)
        ((clauseRails V 0 Φ).zipIdx.flatMap fun p =>
          clauseOps (V + 2 * Φ.flatten.length + p.2) p.1)).mulVec
      ((netMatrix δ (V + 2 * Φ.flatten.length + Φ.length) (discardOps (List.range V))).mulVec
        ((netMatrix δ (V + 2 * Φ.flatten.length + Φ.length)
          (Φ.flatten.zipIdx.flatMap fun p => occOps V p.2 p.1)).mulVec
            (code K (V + 2 * Φ.flatten.length + Φ.length) (word σ)))) =
      ((Φ.flatten.map fun l => if l.2 then -δ⁻¹ ^ 18 else δ⁻¹ ^ 6).prod * δ⁻¹ ^ (2 * V) *
        (Φ.map fun c => if ∀ l ∈ c, (word σ l.1 != l.2) = true then (0 : K) else
          -((δ ^ 2 - 1) * (1 - (δ ^ 2 - 1)⁻¹) ^ c.length * δ⁻¹ ^ (4 + 6 * c.length))).prod) •
        code K (V + 2 * Φ.flatten.length + Φ.length) (fun _ => false) := by
  have hext : ∀ j, V ≤ j → word σ j = false := by
    intro j hj
    have : ¬ j < V := by omega
    simp [word, this]
  rw [netMatrix_occs_mulVec_code hδ hΔ Φ.flatten
      (fun l hl => by
        obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
        exact hΦ c hc l hlc) (by omega) (word σ) hext,
    Matrix.mulVec_smul,
    netMatrix_discardOps_mulVec_code (List.range V)
      (fun b hb => by rw [List.mem_range] at hb; omega),
    Matrix.mulVec_smul, Matrix.mulVec_smul,
    netMatrix_clauses_mulVec_code hδ hΔ (word σ) Φ 0 0 (by omega) (by omega) _ ?_ ?_,
    smul_smul, smul_smul, List.length_range]
  · congr 2
    funext j
    simp only [List.mem_range, loaded]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · exfalso
      omega
    · exact hext j (by omega)
  · intro k _
    have h1 : ¬ (V + 2 * Φ.flatten.length + k < V) := by omega
    have h2 : ¬ ((V + 2 * Φ.flatten.length + k - V) / 2 < Φ.flatten.length) := by omega
    simp only [List.mem_range, loaded, h1, h2, if_false, and_false]
    exact hext _ (by omega)
  · intro k hk
    have h1 : ¬ (V + 2 * (0 + k) < V) := by omega
    have h2 : (V + 2 * (0 + k) - V) / 2 = k := by omega
    have h3 : (V + 2 * (0 + k) - V) % 2 = 0 := by omega
    have h4 : V ≤ V + 2 * (0 + k) := by omega
    simp only [List.mem_range, loaded, h1, h2, h3, h4, hk, if_false, and_self, if_true]

/-- The network of a formula on the zero word: the zero word again, times the monomial of the
network and the number of satisfying assignments. -/
private theorem netMatrix_cnfNet_mulVec_code (δ : K) (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ)
    (Φ : CNF) (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    (netMatrix δ (cnfNet V Φ).1 (cnfNet V Φ).2).mulVec (code K (cnfNet V Φ).1 fun _ => false) =
      (netScalar δ V Φ * (numSat V Φ : K)) • code K (cnfNet V Φ).1 fun _ => false := by
  change (netMatrix δ (V + 2 * Φ.flatten.length + Φ.length)
    (rootOps V ++ (Φ.flatten.zipIdx.flatMap fun p => occOps V p.2 p.1) ++
      discardOps (List.range V) ++
      (clauseRails V 0 Φ).zipIdx.flatMap fun p =>
        clauseOps (V + 2 * Φ.flatten.length + p.2) p.1)).mulVec
    (code K (V + 2 * Φ.flatten.length + Φ.length) fun _ => false) =
      (netScalar δ V Φ * (numSat V Φ : K)) •
        code K (V + 2 * Φ.flatten.length + Φ.length) fun _ => false
  rw [netMatrix_append_mulVec, netMatrix_append_mulVec, netMatrix_append_mulVec,
    netMatrix_rootOps_mulVec_code hδ (by omega), Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
  simp only [netMatrix_tail_mulVec_code hδ hΔ V Φ hΦ]
  funext s'
  rw [Pi.smul_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  have hsat : ∀ σ : Fin V → Bool, (∃ c ∈ Φ, ∀ l ∈ c, (word σ l.1 != l.2) = true) ↔
      ¬ ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, σ ⟨l.1, h⟩ = l.2 := by
    intro σ
    push Not
    refine exists_congr fun c => and_congr_right fun hc => forall_congr' fun l =>
      forall_congr' fun hl => ?_
    have hlV := hΦ c hc l hl
    simp only [word, dif_pos hlV, bne_iff_ne, ne_eq]
    exact ⟨fun h _ => h, fun h => h hlV⟩
  simp only [prod_map_ite_zero, hsat]
  have hsum : ∀ W : K, (∑ σ : Fin V → Bool,
      if ¬ ∀ c ∈ Φ, ∃ l ∈ c, ∃ h : l.1 < V, σ ⟨l.1, h⟩ = l.2 then (0 : K) else W) =
        W * (numSat V Φ : K) := by
    intro W
    rw [numSat, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp_all
  rw [← Finset.mul_sum, hsum, prod_map_ite_pow, prod_map_clauseWeight, netScalar]
  have hL := List.length_eq_length_filter_add (l := Φ.flatten) (fun l => l.2)
  rw [hL]
  generalize (Φ.flatten.filter fun l => l.2).length = P
  generalize (Φ.flatten.filter fun l => !l.2).length = N
  generalize Φ.length = C
  generalize δ ^ 2 - 1 = D
  rw [neg_pow (δ⁻¹ ^ 18) P]
  ring

/-- The column of the zero word of the network of a formula: its entry at the zero word is the
monomial of the network times the number of satisfying assignments, and its other entries
vanish. -/
theorem netMatrix_cnfNet_apply (δ : K) (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ) (Φ : CNF)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) (s' : Fin (cnfNet V Φ).1 → Bool) :
    netMatrix δ (cnfNet V Φ).1 (cnfNet V Φ).2 s' (fun _ => false) =
      if s' = fun _ => false then netScalar δ V Φ * (numSat V Φ : K) else 0 := by
  have h := congrFun (netMatrix_cnfNet_mulVec_code δ hδ hΔ V Φ hΦ) s'
  rw [code, Matrix.mulVec_single_one] at h
  exact h.trans (by simp [Pi.single_apply])

/-- **L2.** The entry at the zero word of the network of a formula is its monomial times the
number of satisfying assignments. -/
theorem netMatrix_cnfNet (δ : K) (hδ : δ ≠ 0) (hΔ : δ ^ 2 - 1 ≠ 0) (V : ℕ) (Φ : CNF)
    (hΦ : ∀ c ∈ Φ, ∀ l ∈ c, l.1 < V) :
    netMatrix δ (cnfNet V Φ).1 (cnfNet V Φ).2 (fun _ => false) (fun _ => false) =
      netScalar δ V Φ * (numSat V Φ : K) := by
  rw [netMatrix_cnfNet_apply δ hδ hΔ V Φ hΦ, if_pos rfl]

end JonesDichotomy
