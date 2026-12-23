/-
Rescaling the letters of a combination of words.
-/
import Canon.Lemmas.QuantumGroup.Reducibility.CasimirLocal
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Canon.Lemmas.QuantumGroup.Reducibility.WordsReverse

/-!
# Rescaling letters

Multiplying each letter `j` by a scalar `c j` multiplies the words of weight `ν` by the product of
`c` over `ν`; so it preserves the radical of the form, and a family of letters that kills the
radical does so after rescaling.

## Main declarations

* `GarsideBaxter.Transfer.scaleWord`, `eval_smul_letters`, `scaleWord_mem_radical`.
* `GarsideBaxter.Transfer.evalRev_mem_span`.
-/

open QuantumGroup Finsupp

namespace GarsideBaxter.Transfer

variable {J k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The rescaling of the letters by `c`, on combinations of words. -/
noncomputable def scaleWord (c : J → k) : (List J →₀ k) →ₗ[k] (List J →₀ k) :=
  Finsupp.linearCombination k fun w => (w.map c).prod • single w 1

/-- The rescaling of a word. -/
@[simp]
theorem scaleWord_single (c : J → k) (w : List J) (a : k) :
    scaleWord c (single w a) = single w ((w.map c).prod * a) := by
  simp [scaleWord, mul_comm]

/-- Rescalings compose. -/
theorem scaleWord_scaleWord {c c' : J → k} (h : ∀ j, c' j * c j = 1) (x : List J →₀ k) :
    scaleWord c' (scaleWord c x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w a =>
    rw [scaleWord_single, scaleWord_single, ← mul_assoc, ← List.prod_map_mul]
    simp [h]

/-- Evaluation at rescaled letters. -/
theorem eval_smul_letters (c : J → k) (a : J → A) (x : List J →₀ k) :
    Words.eval (fun j => c j • a j) x = Words.eval a (scaleWord c x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w b =>
    rw [scaleWord_single, Words.eval_single, Words.eval_single, mul_comm, mul_smul]
    congr 1
    induction w with
    | nil => simp
    | cons j w ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_comm (c j)]

/-- An element of weight `ν` evaluates into the span of the products along words of weight `ν`. -/
theorem evalRev_mem_span (a : J → A) {ν : Multiset J} {x : List J →₀ k}
    (hx : x ∈ Words.wt k ν) :
    Words.evalRev a x ∈
      Submodule.span k {y | ∃ l : List J, (l : Multiset J) = ν ∧ y = (l.map a).prod} := by
  refine Submodule.mem_comap.1 (Words.wt_le_comap (Words.evalRev a)
    (Submodule.span k {y | ∃ l : List J, (l : Multiset J) = ν ∧ y = (l.map a).prod}) ν
    (fun w hw => ?_) hx)
  rw [Words.evalRev_single, one_smul]
  exact Submodule.subset_span ⟨w.reverse, by simp [hw], rfl⟩

variable [DecidableEq J] {q : kˣ} {D : CartanDatum J}

omit [DecidableEq J] in
/-- The rescaling is scalar on a weight space. -/
theorem scaleWord_of_mem_wt (c : J → k) {ν : Multiset J} {x : List J →₀ k}
    (hx : x ∈ Words.wt k ν) : scaleWord c x = (ν.map c).prod • x := by
  refine sub_eq_zero.1 ?_
  have h : Words.wt k ν ≤ LinearMap.ker (scaleWord c - (ν.map c).prod • LinearMap.id) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain rfl : (w : Multiset J) = ν := hw
    simp
  simpa using h hx

/-- The rescaling preserves the radical of the form. -/
theorem scaleWord_mem_radical (c : J → k) {x : List J →₀ k} (hx : x ∈ Words.radical q D) :
    scaleWord c x ∈ Words.radical q D := by
  refine (Words.mem_radical q D).2 fun y => ?_
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | single w b =>
    have hy : single w b ∈ Words.wt k (w : Multiset J) := Words.single_mem_wt w b
    have key : ∀ z : List J →₀ k, Words.form q D (scaleWord c z) (single w b) =
        ((w : Multiset J).map c).prod * Words.form q D z (single w b) := by
      intro z
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp [hz, hz', mul_add]
      | single v a =>
        by_cases hv : (v : Multiset J) = (w : Multiset J)
        · rw [scaleWord_of_mem_wt c (Words.single_mem_wt v a), hv, map_smul]
          rfl
        · have hz := Words.single_mem_wt (k := k) v a
          rw [scaleWord_of_mem_wt c hz, map_smul, LinearMap.smul_apply,
            Words.form_eq_zero_of_wt_ne q D hz hy hv, smul_zero, mul_zero]
    rw [key, (Words.mem_radical q D).1 hx, mul_zero]

end GarsideBaxter.Transfer
