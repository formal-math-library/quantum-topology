/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.BVBFV.OddLines
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# Polynomial functions on lines are the graded symmetric algebra

On a graded space whose parts are finitely many lines the functions of finite order are the algebra
with one generator for each coordinate and the relations `x y = (-1) ^ (|x| |y|) y x`.

The inverse is given by the Taylor formula: the function `f` is the sum over the words `i₁ ⋯ iₘ` of
`f [e i₁, …, e iₘ] / m!` times the product of the coordinates of the word.

## Main results

* `FurtherNotions.GradedSymmetric.function_injective`
* `FurtherNotions.GradedSymmetric.mem_range_function_iff`
-/

open BVBFV FurtherNotions.EvenLines FurtherNotions.OddLines
open scoped Nat

universe u

noncomputable section

namespace FurtherNotions.GradedSymmetric

/-! ### The algebra -/

/-- A product of two generators and the product in the other order with its sign. -/
def Exchange {ι : Type u} (d : ι → ℤ) (a b : FreeAlgebra ℝ ι) : Prop :=
  ∃ i k, a = FreeAlgebra.ι ℝ i * FreeAlgebra.ι ℝ k ∧
    b = koszulSign ℝ (d i) (d k) • (FreeAlgebra.ι ℝ k * FreeAlgebra.ι ℝ i)

/-- A generator of the graded symmetric algebra. -/
def var {ι : Type u} (d : ι → ℤ) (i : ι) : RingQuot (Exchange d) :=
  RingQuot.mkAlgHom ℝ (Exchange d) (FreeAlgebra.ι ℝ i)

/-- Two generators are exchanged with the sign of their degrees. -/
theorem var_mul_var {ι : Type u} (d : ι → ℤ) (i k : ι) :
    var d i * var d k = koszulSign ℝ (d i) (d k) • (var d k * var d i) := by
  rw [var, var, ← map_mul, ← map_mul, ← map_smul]
  exact RingQuot.mkAlgHom_rel ℝ ⟨i, k, rfl, rfl⟩

/-- A property that holds for constants and generators, and is kept by sums and products, holds for
all elements. -/
theorem induction_var {ι : Type u} {d : ι → ℤ} {p : RingQuot (Exchange d) → Prop}
    (h : ∀ r : ℝ, p (algebraMap ℝ _ r)) (hv : ∀ i, p (var d i)) (hm : ∀ a b, p a → p b → p (a * b))
    (ha : ∀ a b, p a → p b → p (a + b)) (a : RingQuot (Exchange d)) : p a := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective ℝ (Exchange d) a
  induction t using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact h r
  | grade1 i => exact hv i
  | mul a b iha ihb => rw [map_mul]; exact hm _ _ iha ihb
  | add a b iha ihb => rw [map_add]; exact ha _ _ iha ihb

/-! ### The function of an element -/

variable {W : GradedSpace.{u}} (c : ∀ i, W.space i ≃ₗ[ℝ] ℝ) [DecidableEq W.Index]

/-- A coordinate. -/
def coordinate (i : W.Index) : List W.Point → ℝ :=
  linear c (Pi.single i 1)

/-- The derivative of a coordinate is constant. -/
theorem insertion_coordinate (i : W.Index) (x : W.Point) :
    insertion x (coordinate c i) = (if x.1 = i then c x.1 x.2 else 0) • one := by
  rw [coordinate, insertion_linear, Pi.single_apply]
  split_ifs <;> simp

/-- A twist multiplies a coordinate by the sign of their degrees. -/
theorem twist_coordinate (i : W.Index) (a : ℤ) :
    twist a (coordinate c i) = koszulSign ℝ a (W.degree i) • coordinate c i := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, l⟩⟩
  · simp [twist, coordinate, linear]
  · by_cases h : x.1 = i
    · simp [twist, coordinate, linear, GradedSpace.listDegree, h]
    · simp [twist, coordinate, linear, h]
  · simp [twist, coordinate, linear]

/-- The Leibniz rule for a product with a coordinate. -/
theorem insertion_mul_coordinate (i : W.Index) (g : List W.Point → ℝ) (x : W.Point) :
    insertion x (mul (coordinate c i) g) = (if x.1 = i then c x.1 x.2 else 0) • g +
      koszulSign ℝ (W.degree x.1) (W.degree i) • mul (coordinate c i) (insertion x g) := by
  funext l
  rw [insertion, mul_cons, insertion_coordinate, twist_coordinate, BVBFV.smul_mul',
    BVBFV.smul_mul', one_mul']
  rfl

/-- The algebra acts on functions, a generator by the product with its coordinate. -/
def action : RingQuot (Exchange W.degree) →ₐ[ℝ] Module.End ℝ (List W.Point → ℝ) :=
  RingQuot.liftAlgHom ℝ
    ⟨FreeAlgebra.lift ℝ fun i =>
      { toFun := mul (coordinate c i)
        map_add' := mul_add' _
        map_smul' := fun a => mul_smul' a _ },
    by
      rintro _ _ ⟨i, k, rfl, rfl⟩
      rw [map_mul, map_smul, map_mul]
      refine LinearMap.ext fun g => ?_
      simp only [FreeAlgebra.lift_ι_apply]
      show mul (coordinate c i) (mul (coordinate c k) g) =
        koszulSign ℝ (W.degree i) (W.degree k) • mul (coordinate c k) (mul (coordinate c i) g)
      rw [← mul_assoc', mul_comm_of_twist (twist_coordinate c i), twist_coordinate,
        BVBFV.smul_mul', BVBFV.smul_mul', mul_assoc']⟩

/-- The function of an element of the algebra. -/
def function : RingQuot (Exchange W.degree) →ₗ[ℝ] (List W.Point → ℝ) :=
  LinearMap.applyₗ one ∘ₗ (action c).toLinearMap

/-- A generator acts on functions by the product with its coordinate. -/
theorem action_var (i : W.Index) (g : List W.Point → ℝ) :
    action c (var W.degree i) g = mul (coordinate c i) g := by
  rw [action, var, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- The function of a constant is constant. -/
theorem function_algebraMap (r : ℝ) : function c (algebraMap ℝ _ r) = r • one := by
  show action c _ one = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- The function of a generator is its coordinate. -/
theorem function_var (i : W.Index) : function c (var W.degree i) = coordinate c i :=
  (action_var c i one).trans (mul_one' _)

/-- An element of the algebra acts by the product with its function. -/
theorem action_apply (a : RingQuot (Exchange W.degree)) (g : List W.Point → ℝ) :
    action c a g = mul (function c a) g := by
  induction a using induction_var generalizing g with
  | h r => rw [function_algebraMap, BVBFV.smul_mul', one_mul', AlgHom.commutes,
      Module.algebraMap_end_apply]
  | hv i => rw [function_var, action_var]
  | hm a b ha hb =>
    show action c _ g = mul (action c _ one) g
    rw [map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha, hb, ha, mul_one', mul_assoc']
  | ha a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb, add_mul']

/-- **The product of functions is that of the algebra.** -/
theorem function_mul (a b : RingQuot (Exchange W.degree)) :
    function c (a * b) = mul (function c a) (function c b) := by
  show action c (a * b) one = _
  rw [map_mul, Module.End.mul_apply, action_apply]
  rfl

/-- The function of an element of the algebra is a formal function. -/
theorem function_mem (a : RingQuot (Exchange W.degree)) :
    function c a ∈ formalFunctionals W ℝ := by
  induction a using induction_var with
  | h r => rw [function_algebraMap]; exact Submodule.smul_mem _ _ one_mem
  | hv i => rw [function_var]; exact linear_mem c _
  | hm a b ha hb => rw [function_mul]; exact mul_mem ha hb
  | ha a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

/-! ### The Taylor formula -/

variable [Fintype W.Index]

/-- The sum over the words of length `m` of the value of a function times the word. -/
def words : ℕ → (List W.Point → ℝ) → RingQuot (Exchange W.degree)
  | 0, f => algebraMap ℝ _ (f [])
  | m + 1, f => ∑ i, var W.degree i * words m (insertion (unit c i) f)

omit [DecidableEq W.Index] in
/-- The words of length `m + 1`, sorted by their first letter. -/
theorem words_succ (m : ℕ) (f : List W.Point → ℝ) :
    words c (m + 1) f = ∑ i, var W.degree i * words c m (insertion (unit c i) f) := rfl

omit [DecidableEq W.Index] in
/-- The sum over the words is additive in the function. -/
theorem words_add (m : ℕ) (f g : List W.Point → ℝ) :
    words c m (f + g) = words c m f + words c m g := by
  induction m generalizing f g with
  | zero => exact map_add _ _ _
  | succ m ih =>
    rw [words_succ, words_succ, words_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← _root_.mul_add, ← ih]; rfl

omit [DecidableEq W.Index] in
/-- The sum over the words commutes with scalars. -/
theorem words_smul (m : ℕ) (r : ℝ) (f : List W.Point → ℝ) :
    words c m (r • f) = r • words c m f := by
  induction m generalizing f with
  | zero => exact (map_mul _ _ _).trans (Algebra.smul_def _ _).symm
  | succ m ih =>
    rw [words_succ, words_succ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul_comm, ← ih]; rfl

omit [DecidableEq W.Index] in
/-- The sum over the words is zero for the function zero. -/
theorem words_zero (m : ℕ) : words c m (0 : List W.Point → ℝ) = 0 := by
  simpa using words_smul c m 0 0

omit [Fintype W.Index] in
/-- The derivative of a product with a coordinate, by the graded product rule. -/
theorem insertion_unit_mul_coordinate (i k : W.Index) (g : List W.Point → ℝ) :
    insertion (unit c k) (mul (coordinate c i) g) = (if k = i then (1 : ℝ) else 0) • g +
      koszulSign ℝ (W.degree k) (W.degree i) • mul (coordinate c i) (insertion (unit c k) g) := by
  rw [insertion_mul_coordinate, show c (unit c k).1 (unit c k).2 = 1 from (c k).apply_symm_apply 1]
  rfl

/-- The sum over the words of length `m + 1` for the product of a coordinate with a function. -/
theorem words_mul_coordinate (m : ℕ) (i : W.Index) (g : List W.Point → ℝ) :
    words c (m + 1) (mul (coordinate c i) g) = (m + 1 : ℝ) • (var W.degree i * words c m g) := by
  induction m generalizing g with
  | zero =>
    have h (k : W.Index) : var W.degree k *
        words c 0 (insertion (unit c k) (mul (coordinate c i) g)) =
        if k = i then var W.degree i * words c 0 g else 0 := by
      rw [insertion_unit_mul_coordinate, words_add, words_smul, words_smul]
      have h1 : words c 0 (mul (coordinate c i) (insertion (unit c k) g)) = 0 := by
        simp [words, coordinate, linear]
      rw [h1, smul_zero, add_zero]
      split_ifs with hk
      · rw [hk, one_smul]
      · rw [zero_smul, MulZeroClass.mul_zero]
    rw [words_succ, Finset.sum_congr rfl fun k _ => h k, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i), Nat.cast_zero, zero_add, one_smul]
  | succ m ih =>
    have h (k : W.Index) : var W.degree k *
        words c (m + 1) (insertion (unit c k) (mul (coordinate c i) g)) =
        (if k = i then var W.degree i * words c (m + 1) g else 0) +
          (m + 1 : ℝ) •
            (var W.degree i * (var W.degree k * words c m (insertion (unit c k) g))) := by
      rw [insertion_unit_mul_coordinate, words_add, words_smul, words_smul, ih, _root_.mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · split_ifs with hk
        · rw [hk, one_smul]
        · rw [zero_smul, MulZeroClass.mul_zero]
      · rw [mul_smul_comm, mul_smul_comm, smul_comm, ← _root_.mul_assoc, ← _root_.mul_assoc,
          var_mul_var _ i k, smul_mul_assoc, koszulSign_comm]
    rw [words_succ, Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, ← Finset.smul_sum,
      ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), ← words_succ]
    push_cast
    rw [add_smul (m + 1 : ℝ), one_smul, add_comm]

/-- The element of the algebra with the same values on the lists of length at most `M`. -/
def taylor (M : ℕ) (f : List W.Point → ℝ) : RingQuot (Exchange W.degree) :=
  ∑ m ∈ Finset.range (M + 1), ((m ! : ℝ)⁻¹) • words c m f

/-- The Taylor element of the product with a coordinate is the generator times the Taylor element of
one order less. -/
theorem taylor_mul_coordinate (M : ℕ) (i : W.Index) (g : List W.Point → ℝ) :
    taylor c (M + 1) (mul (coordinate c i) g) = var W.degree i * taylor c M g := by
  rw [taylor, Finset.sum_range_succ', taylor, Finset.mul_sum]
  have h0 : words c 0 (mul (coordinate c i) g) = 0 := by
    simp [words, coordinate, linear]
  rw [h0, smul_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [words_mul_coordinate, smul_smul, mul_smul_comm, Nat.factorial_succ]
  refine congrArg (· • _) ?_
  push_cast
  have := Nat.factorial_ne_zero m
  field_simp

omit [DecidableEq W.Index] in
/-- The Taylor element is additive in the function. -/
theorem taylor_add (M : ℕ) (f g : List W.Point → ℝ) :
    taylor c M (f + g) = taylor c M f + taylor c M g := by
  simp only [taylor, words_add, smul_add, Finset.sum_add_distrib]

omit [DecidableEq W.Index] in
/-- The Taylor element commutes with scalars. -/
theorem taylor_smul (M : ℕ) (r : ℝ) (f : List W.Point → ℝ) :
    taylor c M (r • f) = r • taylor c M f := by
  simp only [taylor, words_smul, smul_comm _ r, ← Finset.smul_sum]

omit [DecidableEq W.Index] in
/-- The Taylor element of the constant function `1` is `1`. -/
theorem taylor_one (M : ℕ) : taylor c M (one : List W.Point → ℝ) = 1 := by
  rw [taylor, Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => ?_]
  · simp [words, one]
  · have h (i : W.Index) : insertion (unit c i) (one : List W.Point → ℝ) = 0 := by
      funext l; simp [insertion, one]
    simp [words, h, words_zero]

/-- An element is recovered from its function. -/
theorem exists_taylor_function (a : RingQuot (Exchange W.degree)) :
    ∃ M, ∀ N ≥ M, taylor c N (function c a) = a := by
  suffices H : ∀ b, (∃ M, ∀ N ≥ M, taylor c N (function c b) = b) →
      ∃ M, ∀ N ≥ M, taylor c N (function c (a * b)) = a * b by
    have h := H 1 ⟨0, fun N _ => by
      rw [← map_one (algebraMap ℝ _), function_algebraMap, one_smul, taylor_one, map_one]⟩
    simpa using h
  induction a using induction_var with
  | h r =>
    rintro b ⟨M, hM⟩
    refine ⟨M, fun N hN => ?_⟩
    rw [← Algebra.smul_def, map_smul, taylor_smul, hM N hN]
  | hv i =>
    rintro b ⟨M, hM⟩
    refine ⟨M + 1, fun N hN => ?_⟩
    obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    rw [function_mul, function_var, taylor_mul_coordinate, hM N (by omega)]
  | hm a a' ha ha' =>
    intro b hb
    simp only [_root_.mul_assoc]
    exact ha _ (ha' b hb)
  | ha a a' ha ha' =>
    intro b hb
    obtain ⟨M, hM⟩ := ha b hb
    obtain ⟨M', hM'⟩ := ha' b hb
    refine ⟨max M M', fun N hN => ?_⟩
    rw [_root_.add_mul, map_add, taylor_add, hM N (le_of_max_le_left hN),
      hM' N (le_of_max_le_right hN)]

/-- **The relations are all**: an element whose function is zero is zero. -/
theorem function_injective : Function.Injective (function c) := by
  intro a b h
  obtain ⟨M, hM⟩ := exists_taylor_function c a
  obtain ⟨M', hM'⟩ := exists_taylor_function c b
  rw [← hM _ (le_max_left M M'), h, hM' _ (le_max_right M M')]

/-- **Euler's identity** for the coordinates of the lines. -/
theorem sum_mul_coordinate {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    (l : List W.Point) :
    ∑ i, mul (coordinate c i) (insertion (unit c i) f) l = l.length * f l := by
  induction l generalizing f with
  | nil => simp [coordinate, linear]
  | cons x l ih =>
    have h (i : W.Index) : mul (coordinate c i) (insertion (unit c i) f) (x :: l) =
        (if x.1 = i then c x.1 x.2 * f (unit c i :: l) else 0) +
          mul (coordinate c i) (insertion (unit c i) (insertion x f)) l := by
      have h1 : insertion x (insertion (unit c i) f) =
          koszulSign ℝ (W.degree x.1) (W.degree i) • insertion (unit c i) (insertion x f) :=
        funext fun m => (hf.2.2 [] m (unit c i) x).trans (by rw [koszulSign_comm]; rfl)
      refine (congrFun (insertion_mul_coordinate c i _ x) l).trans ?_
      rw [h1, mul_smul', smul_smul, koszulSign_mul_self, one_smul]
      split_ifs <;> simp [insertion]
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ih (insertion_mem hf x),
      Finset.sum_ite_eq Finset.univ x.1, if_pos (Finset.mem_univ _)]
    have h2 : c x.1 x.2 * f (unit c x.1 :: l) = f (x :: l) := by
      have h := hf.2.1 [] l x.1 (c x.1 x.2) ((c x.1).symm 1)
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply] at h
      exact h.symm
    rw [h2, List.length_cons, insertion]
    push_cast
    ring

/-- The function of the sum over the words of length `m` is `m !` times the given function on words
of length `m`, and zero on all others. -/
theorem function_words {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ) (m : ℕ)
    (l : List W.Point) :
    function c (words c m f) l = if l.length = m then m ! * f l else 0 := by
  induction m generalizing f l with
  | zero =>
    rw [words, function_algebraMap]
    rcases l with _ | ⟨x, l⟩ <;> simp [one]
  | succ m ih =>
    rw [words, map_sum, Finset.sum_apply]
    have h (i : W.Index) : function c (words c m (insertion (unit c i) f)) =
        (m ! : ℝ) • insertion (unit c i) fun l => if l.length = m + 1 then f l else 0 := by
      funext l
      rw [ih (insertion_mem hf _)]
      simp [insertion]
    have hg : (fun l => if l.length = m + 1 then f l else 0) ∈ formalFunctionals W ℝ := by
      refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩ <;>
        simp only [List.length_append, List.length_cons] <;> split_ifs
      · exact hf.1 _ _ _ _ _
      · simp
      · exact hf.2.1 _ _ _ _ _
      · simp
      · exact hf.2.2 _ _ _ _
      · simp
    simp only [function_mul, function_var, h, mul_smul', Pi.smul_apply, ← Finset.smul_sum]
    rw [sum_mul_coordinate c hg l]
    split_ifs with hl
    · rw [hl, Nat.factorial_succ]
      push_cast
      simp only [smul_eq_mul]
      ring
    · simp

/-- **The functions of the algebra are the formal functions of finite order.** -/
theorem mem_range_function_iff (f : List W.Point → ℝ) :
    f ∈ LinearMap.range (function c) ↔
      f ∈ formalFunctionals W ℝ ∧ ∃ M, ∀ l : List W.Point, M < l.length → f l = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨function_mem c a, ?_⟩
    obtain ⟨M, hM⟩ := exists_taylor_function c a
    refine ⟨M, fun l hl => ?_⟩
    rw [← hM M le_rfl, taylor, map_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [map_smul, Pi.smul_apply, function_words c (function_mem c a), if_neg, smul_zero]
    rw [Finset.mem_range] at hm
    omega
  · rintro ⟨hf, M, hM⟩
    refine ⟨taylor c M f, funext fun l => ?_⟩
    rw [taylor, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, function_words c hf]
    simp only [smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hl
    · have := Nat.factorial_ne_zero l.length
      field_simp
    · rw [Finset.mem_range] at hl
      exact (hM l (by omega)).symm

end FurtherNotions.GradedSymmetric
