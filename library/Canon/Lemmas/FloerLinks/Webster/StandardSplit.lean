/-
Distributing the black strands of a word among the blocks behind its red strands.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sums over the splittings of a word into blocks

A word has red strands `none` and black strands `some i`. A splitting sends each black strand
into one of the blocks behind the red strands on its left, moving strands to the left only; its
degree adds, for a strand of label `i` that ends in block `b`, `d i` times the weights of the
blocks between `b` and the place where it stood. States are lists of blocks, newest first.

The two operators that add a black strand at the end and that delete one from the blocks satisfy
the relation of `F i` and `E j` on a tensor product. It follows that the deletion, summed over
the splittings of a word, is the signed sum over the deletions from the word.

## Main statements

* `FloerLinks.Webster.addBlack_removeBlack`: the commutation of the two operators.
* `FloerLinks.Webster.splitSum_removeBlack`: deleting after splitting is splitting after
  deleting.
* `FloerLinks.Webster.splitSum_append_none_append`: a word tested on an empty last block.
-/

namespace FloerLinks.Webster

open LaurentPolynomial (T)

variable {I : Type*} (d : I → ℤ) (a : I → I → ℤ) (L : ℕ → I → ℤ)

/-- The value at `j` of the weight `μ` less the roots of the labels of a block. -/
def blockWeight (μ : I → ℤ) (B : List I) (j : I) : ℤ :=
  μ j - (B.map (a j)).sum

/-- The value at `j` of the sum of the weights of all blocks. -/
def splitWeight (j : I) : List (List I) → ℤ
  | [] => 0
  | B :: r => blockWeight a (L r.length) B j + splitWeight j r

/-- Adding a black strand `i` at the right end: it goes to the end of one of the blocks, and
passing the newer blocks costs their weights. -/
noncomputable def addBlackAux (i : I) :
    (List (List I) → LaurentPolynomial ℤ) → List (List I) → LaurentPolynomial ℤ
  | _, [] => 0
  | F, B :: r => F ((B ++ [i]) :: r) +
      T (d i * blockWeight a (L r.length) B i) * addBlackAux i (fun X => F (B :: X)) r

variable [DecidableEq I]

/-- Deleting a strand `j` of one block with the coefficient of the one-block recursion. -/
noncomputable def removeFromBlock (μ : I → ℤ) (j : I) (B : List I)
    (G : List I → LaurentPolynomial ℤ) : LaurentPolynomial ℤ :=
  ∑ p ∈ Finset.range B.length,
    if B[p]? = some j then
      (T (-(d j * ((B.drop (p + 1)).map (a j)).sum)) -
        T (d j * (2 * μ j - 2 * ((B.take p).map (a j)).sum - ((B.drop (p + 1)).map (a j)).sum))) *
        G (B.eraseIdx p)
    else 0

/-- Deleting a black strand `j` from some block, behind the weights of the newer blocks. -/
noncomputable def removeBlackAux (j : I) :
    (List (List I) → LaurentPolynomial ℤ) → List (List I) → LaurentPolynomial ℤ
  | _, [] => 0
  | F, B :: r => removeFromBlock d a (L r.length) j B (fun Y => F (Y :: r)) +
      T (d j * blockWeight a (L r.length) B j) * removeBlackAux j (fun X => F (B :: X)) r

variable {d a L}

omit [DecidableEq I] in
lemma addBlackAux_congr (i : I) : ∀ (r : List (List I))
    {F G : List (List I) → LaurentPolynomial ℤ}, (∀ X, X.length = r.length → F X = G X) →
      addBlackAux d a L i F r = addBlackAux d a L i G r
  | [], _, _, _ => rfl
  | B :: r, F, G, h => by
    rw [addBlackAux, addBlackAux, h _ (by simp),
      addBlackAux_congr i r fun X hX => h (B :: X) (by simp [hX])]

omit [DecidableEq I] in
lemma addBlackAux_add (i : I) : ∀ (r : List (List I))
    (F G : List (List I) → LaurentPolynomial ℤ),
      addBlackAux d a L i (F + G) r = addBlackAux d a L i F r + addBlackAux d a L i G r
  | [], _, _ => by simp [addBlackAux]
  | B :: r, F, G => by
    simp only [addBlackAux, Pi.add_apply]
    rw [show (fun X => F (B :: X) + G (B :: X)) =
      (fun X => F (B :: X)) + fun X => G (B :: X) from rfl, addBlackAux_add i r]
    ring

omit [DecidableEq I] in
lemma addBlackAux_smul (i : I) : ∀ (r : List (List I)) (c : LaurentPolynomial ℤ)
    (F : List (List I) → LaurentPolynomial ℤ),
      addBlackAux d a L i (c • F) r = c * addBlackAux d a L i F r
  | [], _, _ => by simp [addBlackAux]
  | B :: r, c, F => by
    simp only [addBlackAux, Pi.smul_apply, smul_eq_mul]
    rw [show (fun X => c * F (B :: X)) = c • fun X => F (B :: X) from rfl, addBlackAux_smul i r]
    ring

lemma removeFromBlock_add (μ : I → ℤ) (j : I) (B : List I)
    (F G : List I → LaurentPolynomial ℤ) :
    removeFromBlock d a μ j B (F + G) =
      removeFromBlock d a μ j B F + removeFromBlock d a μ j B G := by
  rw [removeFromBlock, removeFromBlock, removeFromBlock, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp [mul_add]

lemma removeFromBlock_smul (μ : I → ℤ) (j : I) (B : List I) (c : LaurentPolynomial ℤ)
    (F : List I → LaurentPolynomial ℤ) :
    removeFromBlock d a μ j B (c • F) = c * removeFromBlock d a μ j B F := by
  rw [removeFromBlock, removeFromBlock, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp

lemma removeBlackAux_congr (j : I) : ∀ (r : List (List I))
    {F G : List (List I) → LaurentPolynomial ℤ}, (∀ X, X.length = r.length → F X = G X) →
      removeBlackAux d a L j F r = removeBlackAux d a L j G r
  | [], _, _, _ => rfl
  | B :: r, F, G, h => by
    rw [removeBlackAux, removeBlackAux,
      removeBlackAux_congr j r fun X hX => h (B :: X) (by simp [hX])]
    congr 1
    exact congrArg _ (funext fun Y => h (Y :: r) (by simp))

lemma removeBlackAux_add (j : I) : ∀ (r : List (List I))
    (F G : List (List I) → LaurentPolynomial ℤ),
      removeBlackAux d a L j (F + G) r =
        removeBlackAux d a L j F r + removeBlackAux d a L j G r
  | [], _, _ => by simp [removeBlackAux]
  | B :: r, F, G => by
    simp only [removeBlackAux, Pi.add_apply]
    rw [show (fun X => F (B :: X) + G (B :: X)) =
        (fun X => F (B :: X)) + fun X => G (B :: X) from rfl, removeBlackAux_add j r,
      show (fun Y => F (Y :: r) + G (Y :: r)) =
        (fun Y => F (Y :: r)) + fun Y => G (Y :: r) from rfl, removeFromBlock_add]
    ring

lemma removeBlackAux_smul (j : I) : ∀ (r : List (List I)) (c : LaurentPolynomial ℤ)
    (F : List (List I) → LaurentPolynomial ℤ),
      removeBlackAux d a L j (c • F) r = c * removeBlackAux d a L j F r
  | [], _, _ => by simp [removeBlackAux]
  | B :: r, c, F => by
    simp only [removeBlackAux, Pi.smul_apply, smul_eq_mul]
    rw [show (fun X => c * F (B :: X)) = c • fun X => F (B :: X) from rfl,
      removeBlackAux_smul j r, show (fun Y => c * F (Y :: r)) = c • fun Y => F (Y :: r) from rfl,
      removeFromBlock_smul]
    ring

variable (d a L)

omit [DecidableEq I] in
/-- Adding a black strand `i` at the right end, as a linear operator on test functions. -/
noncomputable def addBlack (i : I) : (List (List I) → LaurentPolynomial ℤ)
    →ₗ[LaurentPolynomial ℤ] List (List I) → LaurentPolynomial ℤ where
  toFun F := addBlackAux d a L i F
  map_add' F G := funext fun r => addBlackAux_add i r F G
  map_smul' c F := funext fun r => addBlackAux_smul i r c F

/-- Deleting a black strand `j` from the blocks, as a linear operator on test functions. -/
noncomputable def removeBlack (j : I) : (List (List I) → LaurentPolynomial ℤ)
    →ₗ[LaurentPolynomial ℤ] List (List I) → LaurentPolynomial ℤ where
  toFun F := removeBlackAux d a L j F
  map_add' F G := funext fun r => removeBlackAux_add j r F G
  map_smul' c F := funext fun r => removeBlackAux_smul j r c F

omit [DecidableEq I] in
@[simp] lemma addBlack_nil (i : I) (F : List (List I) → LaurentPolynomial ℤ) :
    addBlack d a L i F [] = 0 := rfl

omit [DecidableEq I] in
lemma addBlack_cons (i : I) (F : List (List I) → LaurentPolynomial ℤ) (B : List I)
    (r : List (List I)) : addBlack d a L i F (B :: r) = F ((B ++ [i]) :: r) +
      T (d i * blockWeight a (L r.length) B i) * addBlack d a L i (fun X => F (B :: X)) r := rfl

@[simp] lemma removeBlack_nil (j : I) (F : List (List I) → LaurentPolynomial ℤ) :
    removeBlack d a L j F [] = 0 := rfl

lemma removeBlack_cons (j : I) (F : List (List I) → LaurentPolynomial ℤ) (B : List I)
    (r : List (List I)) : removeBlack d a L j F (B :: r) =
      removeFromBlock d a (L r.length) j B (fun Y => F (Y :: r)) +
        T (d j * blockWeight a (L r.length) B j) *
          removeBlack d a L j (fun X => F (B :: X)) r := rfl

variable {d a L}

private lemma T_mul_sub (c x y : ℤ) :
    (T c : LaurentPolynomial ℤ) * (T x - T y) = T (c + x) - T (c + y) := by
  rw [mul_sub, LaurentPolynomial.T_add, LaurentPolynomial.T_add]

/-- Deleting from a block with one strand more. -/
lemma removeFromBlock_append (μ : I → ℤ) (j i : I) (B : List I)
    (G : List I → LaurentPolynomial ℤ) :
    removeFromBlock d a μ j (B ++ [i]) G =
      T (-(d j * a j i)) * removeFromBlock d a μ j B (fun Y => G (Y ++ [i])) +
        if i = j then (1 - T (2 * (d j * blockWeight a μ B j))) * G B else 0 := by
  rw [removeFromBlock, removeFromBlock, List.length_append, List.length_singleton,
    Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : p < B.length := Finset.mem_range.1 hp
    rw [List.getElem?_append_left hp']
    split_ifs
    · rw [List.take_append_of_le_length hp'.le, List.drop_append_of_le_length (show p + 1 ≤ B.length from hp'),
        List.eraseIdx_append_of_lt_length hp', List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ← mul_assoc, T_mul_sub]
      congr 2 <;> ring_nf
    · simp
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero]
    simp only [Option.some.injEq]
    split_ifs
    · rw [List.take_left, List.drop_eq_nil_of_le (by simp),
        List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero,
        List.append_nil, List.map_nil, List.sum_nil, mul_zero, neg_zero,
        LaurentPolynomial.T_zero, blockWeight]
      congr 2
      ring_nf
    · rfl

omit [DecidableEq I] in
/-- The weight of a block after deleting one strand. -/
lemma blockWeight_eraseIdx (μ : I → ℤ) (i : I) {B : List I} {p : ℕ} {j : I}
    (hp : B[p]? = some j) :
    blockWeight a μ (B.eraseIdx p) i = blockWeight a μ B i + a i j := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hp
  have hB : B = B.take p ++ j :: B.drop (p + 1) := by
    rw [← he, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ, blockWeight, blockWeight]
  conv_rhs => rw [hB]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  ring

omit [DecidableEq I] in
/-- Adding a strand commutes with finite linear combinations of test functions. -/
lemma addBlack_sum_mul {ι : Type*} (s : Finset ι) (i : I) (c : ι → LaurentPolynomial ℤ)
    (G : ι → List (List I) → LaurentPolynomial ℤ) (r : List (List I)) :
    addBlack d a L i (fun X => ∑ p ∈ s, c p * G p X) r =
      ∑ p ∈ s, c p * addBlack d a L i (G p) r := by
  rw [show (fun X => ∑ p ∈ s, c p * G p X) = ∑ p ∈ s, c p • G p from
    funext fun X => by simp [Finset.sum_apply], map_sum, Finset.sum_apply]
  simp

/-- The operators of adding `i` and deleting `j` commute up to the weight. -/
theorem addBlack_removeBlack (hsymm : ∀ i j, d i * a i j = d j * a j i) (i j : I) :
    ∀ (r : List (List I)) (F : List (List I) → LaurentPolynomial ℤ),
      addBlack d a L i (removeBlack d a L j F) r =
        T (-(d j * a j i)) * removeBlack d a L j (addBlack d a L i F) r +
          if i = j then (1 - T (2 * (d j * splitWeight a L j r))) * F r else 0
  | [], F => by simp [splitWeight]
  | B :: r, F => by
    have h0 : addBlack d a L i (fun X => removeBlack d a L j F (B :: X)) r =
        removeFromBlock d a (L r.length) j B
            (fun Y => addBlack d a L i (fun X => F (Y :: X)) r) +
          T (d j * blockWeight a (L r.length) B j) *
            addBlack d a L i (removeBlack d a L j fun X => F (B :: X)) r := by
      show addBlackAux d a L i _ r = _
      rw [addBlackAux_congr i r (G := (fun X =>
          removeFromBlock d a (L r.length) j B (fun Y => F (Y :: X))) +
          (T (d j * blockWeight a (L r.length) B j) : LaurentPolynomial ℤ) •
            removeBlack d a L j fun X => F (B :: X))
        (fun X hX => by simp only [removeBlack_cons, hX, Pi.add_apply, Pi.smul_apply, smul_eq_mul]), addBlackAux_add, addBlackAux_smul]
      congr 1
      show addBlack d a L i _ r = _
      rw [removeFromBlock]
      have hlin : (fun X => removeFromBlock d a (L r.length) j B (fun Y => F (Y :: X))) =
          fun X => ∑ p ∈ Finset.range B.length, (if B[p]? = some j then
            (T (-(d j * ((B.drop (p + 1)).map (a j)).sum)) -
              T (d j * (2 * L r.length j - 2 * ((B.take p).map (a j)).sum -
                ((B.drop (p + 1)).map (a j)).sum))) else 0) * F (B.eraseIdx p :: X) :=
        funext fun X => Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hlin, addBlack_sum_mul]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have h1 : removeFromBlock d a (L r.length) j B
          (fun Y => addBlack d a L i F (Y :: r)) =
        removeFromBlock d a (L r.length) j B (fun Y => F ((Y ++ [i]) :: r)) +
          T (d i * blockWeight a (L r.length) B i + d j * a j i) *
            removeFromBlock d a (L r.length) j B
              (fun Y => addBlack d a L i (fun X => F (Y :: X)) r) := by
      rw [removeFromBlock, removeFromBlock, removeFromBlock, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hp
      · rw [addBlack_cons, blockWeight_eraseIdx _ i hp, mul_add, ← hsymm i j]
        ring_nf
      · simp
    have h2 : removeBlack d a L j (fun X => addBlack d a L i F (B :: X)) r =
        removeBlack d a L j (fun X => F ((B ++ [i]) :: X)) r +
          T (d i * blockWeight a (L r.length) B i) *
            removeBlack d a L j (addBlack d a L i fun X => F (B :: X)) r := by
      show removeBlackAux d a L j _ r = _
      rw [removeBlackAux_congr j r (G := (fun X => F ((B ++ [i]) :: X)) +
          (T (d i * blockWeight a (L r.length) B i) : LaurentPolynomial ℤ) •
            addBlack d a L i fun X => F (B :: X))
        (fun X hX => by simp only [addBlack_cons, hX, Pi.add_apply, Pi.smul_apply, smul_eq_mul]), removeBlackAux_add, removeBlackAux_smul]
      rfl
    have hw : blockWeight a (L r.length) (B ++ [i]) j =
        blockWeight a (L r.length) B j - a j i := by
      simp only [blockWeight, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      ring
    rw [addBlack_cons, removeBlack_cons, h0, removeFromBlock_append, hw,
      addBlack_removeBlack hsymm i j r, removeBlack_cons d a L j (addBlack d a L i F), h1, h2]
    simp only [splitWeight, mul_add, sub_eq_add_neg, LaurentPolynomial.T_add, mul_neg]
    have hT : (T (-(d j * a j i)) : LaurentPolynomial ℤ) * T (d j * a j i) = 1 := by
      rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
    split_ifs with hij
    · subst hij
      simp only [LaurentPolynomial.T_add, mul_add, add_mul, two_mul]
      linear_combination (-(T (d i * blockWeight a (L r.length) B i) *
        removeFromBlock d a (L r.length) i B
          (fun Y => addBlack d a L i (fun X => F (Y :: X)) r))) * hT
    · linear_combination (-(T (d i * blockWeight a (L r.length) B i) *
        removeFromBlock d a (L r.length) j B
          (fun Y => addBlack d a L i (fun X => F (Y :: X)) r))) * hT

/-- One step of a splitting sum: a red strand starts an empty block, a black one is added. -/
noncomputable def splitStep (d : I → ℤ) (a : I → I → ℤ) (L : ℕ → I → ℤ) :
    Option I → ((List (List I) → LaurentPolynomial ℤ)
      →ₗ[LaurentPolynomial ℤ] List (List I) → LaurentPolynomial ℤ)
  | none => LinearMap.funLeft _ _ (fun r => [] :: r)
  | some i => addBlack d a L i

variable (d a L)

/-- The sum of the values of a test function over the splittings of a word, each with `q` to the
power of its degree. -/
noncomputable def splitSum (l : List (Option I)) :
    (List (List I) → LaurentPolynomial ℤ) →ₗ[LaurentPolynomial ℤ] LaurentPolynomial ℤ :=
  (LinearMap.proj []).comp (l.foldr (fun s f => (splitStep d a L s).comp f) LinearMap.id)

/-- The value at `j` of the weight right of a word. -/
def wordWeight (l : List (Option I)) (j : I) : ℤ :=
  (∑ m ∈ Finset.range (l.countP Option.isNone), L m j) - (l.map fun s => s.elim 0 (a j)).sum

variable {d a L}

omit [DecidableEq I] in
lemma splitSum_nil (F : List (List I) → LaurentPolynomial ℤ) : splitSum d a L [] F = F [] := rfl

omit [DecidableEq I] in
lemma splitSum_append_singleton (l : List (Option I)) (s : Option I)
    (F : List (List I) → LaurentPolynomial ℤ) :
    splitSum d a L (l ++ [s]) F = splitSum d a L l (splitStep d a L s F) := by
  have key : ∀ l' : List (Option I),
      (l' ++ [s]).foldr (fun s f => (splitStep d a L s).comp f) LinearMap.id =
        (l'.foldr (fun s f => (splitStep d a L s).comp f) LinearMap.id).comp
          (splitStep d a L s) := fun l' => by
    induction l' with
    | nil => rfl
    | cons t l' ih => simp [ih, LinearMap.comp_assoc]
  simp [splitSum, key]

omit [DecidableEq I] in
/-- Only the states reached by the splittings of a word count in its sum. -/
lemma splitSum_congr (l : List (Option I)) :
    ∀ {F G : List (List I) → LaurentPolynomial ℤ},
      (∀ r : List (List I), r.length = l.countP Option.isNone →
        (∀ j, splitWeight a L j r = wordWeight a L l j) → F r = G r) →
      splitSum d a L l F = splitSum d a L l G := by
  induction l using List.reverseRecOn with
  | nil => intro F G h; exact h [] rfl fun j => by simp [splitWeight, wordWeight]
  | append_singleton l s ih =>
    intro F G h
    rw [splitSum_append_singleton, splitSum_append_singleton]
    refine ih fun r hr hW => ?_
    cases s with
    | none =>
      refine h _ (by simp [hr]) fun j => ?_
      simp only [splitWeight, hW, hr, blockWeight, wordWeight, List.countP_append,
        List.countP_singleton, Option.isNone_none, if_true, Finset.sum_range_succ,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_nil,
        List.sum_nil, Option.elim_none]
      ring
    | some i =>
      have hW' : ∀ j, splitWeight a L j r - a j i = wordWeight a L (l ++ [some i]) j := fun j => by
        simp [hW, wordWeight]
        ring
      have hlen : r.length = (l ++ [some i]).countP Option.isNone := by simp [hr]
      clear hr hW ih
      suffices key : ∀ (r : List (List I)) (F G : List (List I) → LaurentPolynomial ℤ),
          (∀ X : List (List I), X.length = r.length →
            (∀ j, splitWeight a L j X = splitWeight a L j r - a j i) → F X = G X) →
          addBlack d a L i F r = addBlack d a L i G r from
        key r F G fun X hX hXW => h X (hX.trans hlen) fun j => (hXW j).trans (hW' j)
      intro r
      induction r with
      | nil => simp
      | cons B r ihr =>
        intro F G hFG
        rw [addBlack_cons, addBlack_cons, hFG _ (by simp) fun j => by
            simp [splitWeight, blockWeight]; ring,
          ihr _ _ fun X hX hXW => hFG (B :: X) (by simp [hX]) fun j => by
            simp only [splitWeight, hXW, hX]; ring]

/-- Deleting a strand `j` after splitting a word is the sum of the splittings of the word less
that strand, each deletion with the coefficient of the recursion at a last strand. -/
theorem splitSum_removeBlack (hsymm : ∀ i j, d i * a i j = d j * a j i) (j : I)
    (l : List (Option I)) : ∀ F : List (List I) → LaurentPolynomial ℤ,
    splitSum d a L l (removeBlack d a L j F) =
      ∑ p ∈ Finset.range l.length, if l[p]? = some (some j) then
        (T (d j * (wordWeight a L (l.eraseIdx p) j - wordWeight a L (l.take p) j)) -
          T (d j * (wordWeight a L (l.eraseIdx p) j + wordWeight a L (l.take p) j))) *
          splitSum d a L (l.eraseIdx p) F
      else 0 := by
  induction l using List.reverseRecOn with
  | nil => intro F; simp [splitSum_nil]
  | append_singleton l s ih =>
    intro F
    rw [splitSum_append_singleton, List.length_append, List.length_singleton,
      Finset.sum_range_succ, List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero]
    cases s with
    | none =>
      rw [if_neg (by simp), add_zero, splitSum_congr l
        (G := (T (d j * L (l.countP Option.isNone) j) : LaurentPolynomial ℤ) •
          removeBlack d a L j (splitStep d a L none F)) ?_, map_smul, ih, smul_eq_mul,
        Finset.mul_sum]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp' : p < l.length := Finset.mem_range.1 hp
        rw [List.getElem?_append_left hp']
        split_ifs with hlp
        · have hc : (l.eraseIdx p).countP Option.isNone = l.countP Option.isNone := by
            obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hlp
            conv_rhs => rw [← List.take_append_drop p l, List.drop_eq_getElem_cons h1, h2]
            rw [List.eraseIdx_eq_take_drop_succ]
            simp
          rw [List.eraseIdx_append_of_lt_length hp', List.take_append_of_le_length hp'.le,
            splitSum_append_singleton, ← mul_assoc, T_mul_sub]
          congr 2 <;>
          · congr 1
            simp only [wordWeight, List.countP_append, List.countP_singleton, Option.isNone_none,
              if_true, Finset.sum_range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton, Option.elim_none, hc]
            ring
        · simp
      · intro r hr _
        simp [splitStep, LinearMap.funLeft_apply, removeBlack_cons, removeFromBlock,
          blockWeight, hr]
        exact Or.inl rfl
    | some i =>
      rw [splitSum_congr l (G := (T (-(d j * a j i)) : LaurentPolynomial ℤ) •
          removeBlack d a L j (addBlack d a L i F) +
          (if i = j then (1 - T (2 * (d j * wordWeight a L l j))) else 0 : LaurentPolynomial ℤ) • F) ?_, map_add,
        map_smul, map_smul, ih, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
      · congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hp' : p < l.length := Finset.mem_range.1 hp
          rw [List.getElem?_append_left hp']
          split_ifs
          · rw [List.eraseIdx_append_of_lt_length hp', List.take_append_of_le_length hp'.le,
              splitSum_append_singleton, ← mul_assoc, T_mul_sub]
            congr 2 <;>
            · congr 1
              simp only [wordWeight, List.countP_append, List.countP_singleton,
                Option.isNone_some, List.map_append, List.sum_append, List.map_singleton,
                List.sum_singleton, Option.elim_some]
              simp
              ring
          · simp
        · simp only [Option.some.injEq]
          split_ifs
          · rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_cons_zero,
              List.append_nil, List.take_left, sub_self, mul_zero, LaurentPolynomial.T_zero]
            congr 3
            ring
          · simp
      · intro r _ hW
        show addBlack d a L i (removeBlack d a L j F) r = _
        rw [addBlack_removeBlack hsymm, hW]
        split_ifs <;> simp

omit [DecidableEq I] in
/-- A word tested on functions that vanish unless the last block is empty: the black strands
right of the last red strand all move left of it. -/
theorem splitSum_append_none_append (l : List (Option I)) (bs : List I) :
    ∀ F : List (List I) → LaurentPolynomial ℤ, (∀ B r, B ≠ [] → F (B :: r) = 0) →
      splitSum d a L (l ++ none :: bs.map some) F =
        T (bs.map fun b => d b * L (l.countP Option.isNone) b).sum *
          splitSum d a L (l ++ bs.map some) (splitStep d a L none F) := by
  induction bs using List.reverseRecOn with
  | nil => intro F _; simp [splitSum_append_singleton]
  | append_singleton bs b ih =>
    intro F hF
    have e1 : l ++ none :: (bs ++ [b]).map some = (l ++ none :: bs.map some) ++ [some b] := by simp
    have e2 : l ++ (bs ++ [b]).map some = (l ++ bs.map some) ++ [some b] := by simp
    rw [e1, e2, splitSum_append_singleton, splitSum_append_singleton, ih]
    swap
    · intro B r hB
      show addBlack d a L b F (B :: r) = 0
      rw [addBlack_cons, hF _ _ (by simp), zero_add,
        show (fun X => F (B :: X)) = (0 : List (List I) → LaurentPolynomial ℤ) from
          funext fun X => hF B X hB, map_zero, Pi.zero_apply, mul_zero]
    rw [splitSum_congr (l ++ bs.map some) (G := (T (d b * L (l.countP Option.isNone) b) : LaurentPolynomial ℤ) •
      splitStep d a L (some b) (splitStep d a L none F)), map_smul, smul_eq_mul, ← mul_assoc,
      ← LaurentPolynomial.T_add, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    intro r hr _
    show addBlack d a L b F ([] :: r) = _
    rw [addBlack_cons, hF _ _ (by simp), zero_add]
    simp [hr, blockWeight, splitStep, Function.comp_def]
    exact Or.inl rfl

end FloerLinks.Webster
