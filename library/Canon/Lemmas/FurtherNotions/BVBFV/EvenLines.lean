/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Formal functions on even lines are power series

On a graded space whose parts are lines of even degree a formal function is a power series in the
coordinates: its value at basis vectors `e i`, each taken `n i` times, is `∏ i, (n i)!` times the
coefficient of `∏ i, X i ^ n i`.  The product becomes the product of power series, and the
exponential that of power series.

## Main results

* `FurtherNotions.EvenLines.exists_linearEquiv`
-/

open BVBFV Finsupp
open scoped Nat

universe u

noncomputable section

namespace FurtherNotions.EvenLines

variable {W : GradedSpace.{u}} (c : ∀ i, W.space i ≃ₗ[ℝ] ℝ) (hW : ∀ i, Even (W.degree i))

/-- The basis vector of a line. -/
def unit (i : W.Index) : W.Point :=
  ⟨i, (c i).symm 1⟩

/-- A word with given numbers of basis vectors. -/
def word (n : W.Index →₀ ℕ) : List W.Point :=
  n.toMultiset.toList.map (unit c)

/-- How often each line occurs in a word. -/
def exponent (l : List W.Point) : W.Index →₀ ℕ :=
  (l.map fun x => single x.1 1).sum

/-- The product of the coordinates of a word. -/
def factor (l : List W.Point) : ℝ :=
  (l.map fun x => c x.1 x.2).prod

/-- The factorial of a multi-index. -/
def multifactorial {σ : Type u} (n : σ →₀ ℕ) : ℝ :=
  n.prod fun _ k => (k ! : ℝ)

/-- The factorial of a multi-index is not zero. -/
theorem multifactorial_ne_zero {σ : Type u} (n : σ →₀ ℕ) : multifactorial n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

/-- Raising one entry of a multi-index multiplies its factorial by the new entry. -/
theorem multifactorial_add_single {σ : Type u} (n : σ →₀ ℕ) (i : σ) :
    multifactorial (n + single i 1) = multifactorial n * (n i + 1) := by
  classical
  have h : ∀ m : σ →₀ ℕ, m.support ⊆ insert i n.support →
      multifactorial m = (m i)! * ∏ j ∈ (insert i n.support).erase i, ((m j)! : ℝ) := fun m hm => by
    rw [multifactorial, Finsupp.prod_of_support_subset _ hm _ (by simp)]
    exact (Finset.mul_prod_erase _ (fun j => ((m j)! : ℝ)) (Finset.mem_insert_self _ _)).symm
  rw [h _ (Finsupp.support_add.trans (Finset.union_subset (Finset.subset_insert _ _)
    (Finsupp.support_single_subset.trans (by simp)))), h n (Finset.subset_insert _ _)]
  rw [Finset.prod_congr rfl fun j hj => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), add_zero]]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

/-- Counted by its exponent, a word has the lines of its letters. -/
theorem toMultiset_exponent (l : List W.Point) :
    Finsupp.toMultiset (exponent l) = (l.map Sigma.fst : Multiset W.Index) := by
  induction l with
  | nil => simp [exponent]
  | cons x l ih =>
    rw [exponent, List.map_cons, List.sum_cons, map_add, toMultiset_single, one_smul,
      ← exponent, ih]
    rfl

/-- Up to order, the word with the exponent of `l` consists of the basis vectors of the lines in
`l`. -/
theorem word_exponent_perm (l : List W.Point) :
    (word c (exponent l)).Perm (l.map fun x => unit c x.1) := by
  rw [word, toMultiset_exponent, ← Function.comp_def (unit c) Sigma.fst, ← List.map_map]
  exact (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)).map _

/-- The word with given numbers of basis vectors has these numbers as exponent. -/
theorem exponent_word (n : W.Index →₀ ℕ) : exponent (word c n) = n := by
  classical
  refine Multiset.toFinsupp.symm.injective ?_
  refine (toMultiset_exponent _).trans ?_
  rw [word, List.map_map, show Sigma.fst ∘ unit c = id from rfl, List.map_id,
    Multiset.coe_toList]
  rfl

/-- The product of the coordinates of a word of basis vectors is `1`. -/
theorem factor_word (n : W.Index →₀ ℕ) : factor c (word c n) = 1 := by
  rw [factor, word, List.map_map]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact (c i).apply_symm_apply 1

include hW in
/-- A formal function on even lines does not depend on the order of the letters. -/
theorem apply_eq_of_perm {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    {l l' : List W.Point} (h : l.Perm l') : f l = f l' := by
  induction h generalizing f with
  | nil => rfl
  | cons x _ ih => exact ih (insertion_mem hf x)
  | swap x y l =>
    refine (hf.2.2 [] l y x).trans ?_
    rw [koszulSign_of_even _ (hW _), one_mul]
    rfl
  | trans _ _ ih ih' => exact (ih hf).trans (ih' hf)

/-- A formal function on lines is determined by its values at basis vectors. -/
theorem apply_eq_factor_mul {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    (l : List W.Point) : f l = factor c l * f (l.map fun x => unit c x.1) := by
  induction l generalizing f with
  | nil => simp [factor]
  | cons x l ih =>
    have h := hf.2.1 [] l x.1 (c x.1 x.2) ((c x.1).symm 1)
    rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply] at h
    refine h.trans ?_
    rw [smul_eq_mul, factor, List.map_cons, List.prod_cons, mul_assoc]
    exact congrArg _ (ih (insertion_mem hf (unit c x.1)))

include hW in
/-- On even lines the value of a formal function at a word is the product of the coordinates times
the value at the basis vectors. -/
theorem apply_eq {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ) (l : List W.Point) :
    f l = factor c l * f (word c (exponent l)) := by
  rw [apply_eq_factor_mul c hf, apply_eq_of_perm hW hf (word_exponent_perm c l)]

/-- The power series of a formal function. -/
def series : (List W.Point → ℝ) →ₗ[ℝ] MvPowerSeries W.Index ℝ where
  toFun f n := (multifactorial n)⁻¹ * f (word c n)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

/-- The coefficients of the power series of a function. -/
theorem coeff_series (f : List W.Point → ℝ) (n : W.Index →₀ ℕ) :
    MvPowerSeries.coeff n (series c f) = (multifactorial n)⁻¹ * f (word c n) := rfl

/-- The constant term of the power series is the value of the function at the empty word. -/
theorem constantCoeff_series (f : List W.Point → ℝ) :
    MvPowerSeries.constantCoeff (series c f) = f [] := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_series]
  simp [multifactorial, word]

include hW in
/-- A partial derivative of the power series is that of the derivative. -/
theorem pderiv_series {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ) (i : W.Index) :
    MvPowerSeries.pderiv ℝ i (series c f) = series c (insertion (unit c i) f) := by
  ext n
  rw [MvPowerSeries.coeff_pderiv, coeff_series, coeff_series, multifactorial_add_single]
  have h : f (word c (n + single i 1)) = f (unit c i :: word c n) := by
    refine apply_eq_of_perm hW hf ?_
    have h := word_exponent_perm c (unit c i :: word c n)
    rw [show exponent (unit c i :: word c n) = n + single i 1 by
      rw [exponent, List.map_cons, List.sum_cons, ← exponent, exponent_word, add_comm]; rfl] at h
    refine h.trans (List.Perm.of_eq ?_)
    rw [List.map_cons, word, List.map_map]
    rfl
  rw [h]
  have h0 := multifactorial_ne_zero n
  have h1 : (n i + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  rfl

/-- A twist by an even degree does nothing. -/
theorem twist_of_even {a : ℤ} (ha : Even a) (f : List W.Point → ℝ) : twist a f = f := by
  funext l
  rw [twist, koszulSign_comm, koszulSign_of_even _ ha, one_mul]

include hW in
/-- **The product is that of power series.** -/
theorem series_mul {f g : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ)
    (hg : g ∈ formalFunctionals W ℝ) : series c (mul f g) = series c f * series c g := by
  suffices H : ∀ (k : ℕ) (f g : List W.Point → ℝ), f ∈ formalFunctionals W ℝ →
      g ∈ formalFunctionals W ℝ → ∀ n : W.Index →₀ ℕ, n.degree = k →
      MvPowerSeries.coeff n (series c (mul f g)) =
        MvPowerSeries.coeff n (series c f * series c g) from
    MvPowerSeries.ext fun n => H _ f g hf hg n rfl
  intro k
  induction k with
  | zero =>
    intro f g _ _ n hn
    obtain rfl := (Finsupp.degree_eq_zero_iff n).1 hn
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    simp only [constantCoeff_series, mul_nil]
  | succ k ih =>
    intro f g hf hg n hn
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra h
      push Not at h
      rw [show n = 0 from Finsupp.ext h] at hn
      simp at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + single i 1 :=
      ⟨n - single i 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2
        (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
    have hm : m.degree = k := by simpa using hn
    have hu := insertion_mem hf (unit c i)
    have hv := insertion_mem hg (unit c i)
    have h1 : MvPowerSeries.coeff m (MvPowerSeries.pderiv ℝ i (series c (mul f g))) =
        MvPowerSeries.coeff m (MvPowerSeries.pderiv ℝ i (series c f * series c g)) := by
      rw [pderiv_series c hW (mul_mem hf hg), Derivation.leibniz, pderiv_series c hW hf,
        pderiv_series c hW hg, show insertion (unit c i) (mul f g) =
          mul (insertion (unit c i) f) g + mul f (insertion (unit c i) g) from
          funext fun l => (mul_cons f g (unit c i) l).trans (by rw [twist_of_even (hW _)]; rfl),
        map_add, map_add, ih _ _ hu hg m hm, ih _ _ hf hv m hm, map_add, smul_eq_mul, smul_eq_mul,
        mul_comm (series c g), add_comm]
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv] at h1
    exact mul_right_cancel₀ (by positivity) h1

include hW in
/-- On even lines the series of a power is the power of the series. -/
theorem series_pow {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ) (m : ℕ) :
    series c (pow f m) = series c f ^ m := by
  induction m with
  | zero =>
    refine MvPowerSeries.ext fun n => ?_
    classical
    rw [pow_zero, MvPowerSeries.coeff_one, coeff_series]
    split_ifs with hn
    · subst hn
      simp [multifactorial, word, pow, one]
    · refine mul_eq_zero_of_right _ (if_neg fun h0 => hn ?_)
      rw [← exponent_word c n, List.length_eq_zero_iff.1 h0]
      rfl
  | succ m ih => rw [pow_succ', ← ih]; exact series_mul c hW hf (pow_mem hf m)

include hW in
/-- **The exponential is that of power series.** -/
theorem series_exp {f : List W.Point → ℝ} (hf : f ∈ formalFunctionals W ℝ) (h0 : f [] = 0) :
    series c (exp f) = (PowerSeries.exp ℝ).subst (series c f) := by
  have hc : MvPowerSeries.constantCoeff (series c f) = 0 := (constantCoeff_series c f).trans h0
  refine MvPowerSeries.ext fun n => ?_
  have hf0 : (fun k => if k.length = 0 then 0 else f k) = f := funext fun k => by
    split_ifs with hk
    · rw [List.length_eq_zero_iff.1 hk, h0]
    · rfl
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hc),
    finsum_eq_sum_of_support_subset (s := Finset.range ((word c n).length + 1)), coeff_series, exp,
    Finset.mul_sum, hf0]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_exp, ← series_pow c hW hf, coeff_series]
    simp
    ring
  · intro m hm
    by_contra hlt
    refine hm ?_
    beta_reduce
    rw [← series_pow c hW hf, coeff_series, pow_apply_of_lt h0 m _ (by simpa using hlt), mul_zero,
      smul_zero]

/-- The exponent of a word with a letter `x` counts the line of `x` once more than the word without
it. -/
theorem exponent_append_cons (pre post : List W.Point) (x : W.Point) :
    exponent (pre ++ x :: post) = single x.1 1 + exponent (pre ++ post) := by
  simp only [exponent, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  exact add_left_comm _ _ _

/-- The product of the coordinates of a word with a letter `x` is the coordinate of `x` times the
product without it. -/
theorem factor_append_cons (pre post : List W.Point) (x : W.Point) :
    factor c (pre ++ x :: post) = c x.1 x.2 * factor c (pre ++ post) := by
  simp only [factor, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  exact mul_left_comm _ _ _

include hW in
/-- **Formal functions on even lines are power series in the coordinates.** -/
theorem exists_linearEquiv :
    ∃ Φ : formalFunctionals W ℝ ≃ₗ[ℝ] MvPowerSeries W.Index ℝ, ∀ f, Φ f = series c f.1 := by
  refine ⟨LinearEquiv.ofBijective (series c ∘ₗ (formalFunctionals W ℝ).subtype) ⟨?_, fun F => ?_⟩,
    fun f => rfl⟩
  · refine fun f g h => Subtype.ext (funext fun l => ?_)
    rw [apply_eq c hW f.2, apply_eq c hW g.2]
    have h1 := congrArg (MvPowerSeries.coeff (exponent l)) h
    exact congrArg _ (mul_left_cancel₀ (inv_ne_zero (multifactorial_ne_zero _)) h1)
  · set f : List W.Point → ℝ := fun l =>
      factor c l * (multifactorial (exponent l) * MvPowerSeries.coeff (exponent l) F) with hf
    have hmem : f ∈ formalFunctionals W ℝ := by
      refine ⟨fun pre post i v v' => ?_, fun pre post i a v => ?_, fun pre post x y => ?_⟩
      · simp only [hf, exponent_append_cons, factor_append_cons, map_add]
        ring
      · simp only [hf, exponent_append_cons, factor_append_cons, map_smul, smul_eq_mul]
        ring
      · rw [koszulSign_of_even _ (hW _), one_mul]
        simp only [hf, exponent_append_cons, factor_append_cons, add_left_comm (single x.1 1),
          mul_left_comm (c x.1 x.2)]
    refine ⟨⟨f, hmem⟩, MvPowerSeries.ext fun n => ?_⟩
    refine (coeff_series c f n).trans ?_
    rw [hf]
    beta_reduce
    rw [factor_word, exponent_word, one_mul, inv_mul_cancel_left₀ (multifactorial_ne_zero n)]

end FurtherNotions.EvenLines
