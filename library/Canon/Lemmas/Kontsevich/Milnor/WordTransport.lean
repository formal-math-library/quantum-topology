/-
Transports of word coefficients along a real parameter.
-/
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZ
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Transports of word coefficients

Along a curve, the holonomy of a connection with values in noncommutative power series solves
the linear equation `G' = G * ϑ`, where `ϑ` is the connection evaluated on the velocity of the
curve.  In coefficients (`Kontsevich.Milnor.wordMul`) this is a triangular system of scalar
equations, which this file studies for its own sake: a *transport* of `ϑ` on `[a, b]` is a family
of series `G s`, continuous in every coefficient, equal to `1` at `a`, whose coefficients have
the derivative `wordMul (G s) (ϑ s)` off a countable set of parameters.

## Main results

* `IsWordTransport.sub_eq_sum`: if `ϑ = ∑ l, r l * φ l` and `ϑ' = ∑ l, r' l * φ l` for scalar
  functions `φ l` with primitives `Λ l` and series `r l`, `r' l` with the same coefficients on
  the words of length at most `n`, the two transports have the same coefficients on these words,
  and on a word `w` of length `n + 1` they differ by `∑ l, (r l w - r' l w) * (Λ l s - Λ l a)`.
* `IsWordTransport.wordSum_eq_pow`: if the coefficients of `ϑ s` of each length other than `1`
  add up to zero, and those of length `1` add up to the derivative of a function `C`, the
  coefficients of length `d` of the transport add up to `(C s - C a) ^ d / d!`.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ}

/-- The coefficients of the series `1`. -/
def wordOne (w : List (Fin m)) : ℂ :=
  if w = [] then 1 else 0

/-- The words of length `d`, as a finite set. -/
def wordsOfLength (m d : ℕ) : Finset (List (Fin m)) :=
  (List.finite_length_eq (Fin m) d).toFinset

/-- A word lies in the finite set of the words of length `d` exactly when its length is `d`. -/
@[simp]
theorem mem_wordsOfLength {d : ℕ} {w : List (Fin m)} : w ∈ wordsOfLength m d ↔ w.length = d := by
  simp [wordsOfLength]

/-- The sum of the coefficients of a series on the words of length `d`: the coefficient of
degree `d` of its image under the substitution of one variable for all the variables. -/
def wordSum (d : ℕ) (x : List (Fin m) → ℂ) : ℂ :=
  ∑ w ∈ wordsOfLength m d, x w

/-- The sums of the coefficients are multiplicative: the sum in degree `d` of a product collects
the products of the sums in the degrees `i` and `j` with `i + j = d`. -/
theorem wordSum_wordMul (d : ℕ) (x y : List (Fin m) → ℂ) :
    wordSum d (wordMul x y) = ∑ p ∈ Finset.antidiagonal d, wordSum p.1 x * wordSum p.2 y := by
  have h1 : wordSum d (wordMul x y) =
      ∑ i ∈ Finset.range (d + 1), ∑ w ∈ wordsOfLength m d, x (w.take i) * y (w.drop i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [wordMul, mem_wordsOfLength.mp hw]
  rw [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => wordSum i x * wordSum j y]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [wordSum, wordSum, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun w => (w.take i, w.drop i)) (fun p => p.1 ++ p.2) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hw' := mem_wordsOfLength.mp hw
    rw [Finset.mem_product, mem_wordsOfLength, mem_wordsOfLength, List.length_take,
      List.length_drop, hw']
    exact ⟨min_eq_left hi', rfl⟩
  · intro p hp
    simp only [Finset.mem_product, mem_wordsOfLength] at hp
    simp only [mem_wordsOfLength, List.length_append, hp.1, hp.2]
    omega
  · intro w _
    exact List.take_append_drop i w
  · intro p hp
    simp only [Finset.mem_product, mem_wordsOfLength] at hp
    rw [List.take_left' hp.1, List.drop_left' hp.1]
  · intro w _
    rfl

/-- The only word of length `0` is the empty word. -/
theorem wordSum_zero (x : List (Fin m) → ℂ) : wordSum 0 x = x [] := by
  have h : wordsOfLength m 0 = {[]} := by
    ext w
    simp
  rw [wordSum, h, Finset.sum_singleton]

/-- The series `1` has no coefficient in positive degrees. -/
theorem wordSum_wordOne {d : ℕ} (hd : d ≠ 0) : wordSum d (wordOne (m := m)) = 0 := by
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [wordOne, if_neg]
  rintro rfl
  exact hd (mem_wordsOfLength.mp hw).symm

/-- A function which is continuous on `[a, b]` and has derivative zero off a countable set is
constant on `[a, b]`. -/
theorem eq_left_of_hasDerivAt_zero_off_countable {f : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (hS : S.Countable) (hc : ContinuousOn f (Icc a b)) (hd : ∀ s ∈ Ioo a b \ S, HasDerivAt f 0 s)
    {s : ℝ} (hs : s ∈ Icc a b) : f s = f a := by
  have h := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f (fun _ => 0) hs.1 hS
    (hc.mono (Icc_subset_Icc_right hs.2))
    (fun x hx => hd x ⟨⟨hx.1.1, hx.1.2.trans_le hs.2⟩, hx.2⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h
  exact (sub_eq_zero.mp h.symm)

/-- The family `G` of series, given by coefficients, is a transport of the family `ϑ` on the
interval `[a, b]`, off the set `S` of parameters: `G a` is the series `1`, every coefficient of
`G` is continuous on `[a, b]`, and at the parameters of `(a, b)` outside `S` the coefficients of
`G` have the derivative `G * ϑ`. -/
structure IsWordTransport (ϑ G : ℝ → List (Fin m) → ℂ) (a b : ℝ) (S : Set ℝ) : Prop where
  /-- The transport starts at the series `1`. -/
  init : G a = wordOne
  /-- The coefficients are continuous. -/
  continuousOn : ∀ w, ContinuousOn (fun s => G s w) (Icc a b)
  /-- The differential equation. -/
  hasDerivAt : ∀ s ∈ Ioo a b \ S, ∀ w,
    HasDerivAt (fun s => G s w) (wordMul (G s) (ϑ s) w) s

namespace IsWordTransport

variable {ϑ ϑ' G G' : ℝ → List (Fin m) → ℂ} {a b : ℝ} {S : Set ℝ}

/-- A transport off a set of parameters is a transport off every larger set. -/
theorem mono (hG : IsWordTransport ϑ G a b S) {S' : Set ℝ} (h : S ⊆ S') :
    IsWordTransport ϑ G a b S' :=
  ⟨hG.init, hG.continuousOn, fun s hs w => hG.hasDerivAt s ⟨hs.1, fun hS => hs.2 (h hS)⟩ w⟩

/-- The constant term of a transport is `1`, if `ϑ` has no constant term. -/
theorem nil (hG : IsWordTransport ϑ G a b S) (hS : S.Countable)
    (hϑ : ∀ s ∈ Ioo a b \ S, ϑ s [] = 0) {s : ℝ} (hs : s ∈ Icc a b) : G s [] = 1 := by
  have h := eq_left_of_hasDerivAt_zero_off_countable hS (hG.continuousOn []) (fun s hs => by
    have h := hG.hasDerivAt s hs []
    simpa [wordMul, hϑ s hs] using h) hs
  rw [h, hG.init, wordOne, if_pos rfl]

/-- **Comparison of two transports.** Let `ϑ = ∑ l, r l * φ l` and `ϑ' = ∑ l, r' l * φ l`, for
scalar functions `φ l` with primitives `Λ l` and series `r l`, `r' l` without constant term
which have the same coefficients on the words of length at most `n`.  Then the transports of
`ϑ` and `ϑ'` have the same coefficients on the words of length at most `n`, and on a word `w` of
length `n + 1` their coefficients differ by `∑ l, (r l w - r' l w) * (Λ l s - Λ l a)`. -/
theorem sub_eq_sum {L : Type*} [Fintype L] {r r' : L → List (Fin m) → ℂ} {Λ φ : L → ℝ → ℂ}
    {n : ℕ} (hS : S.Countable)
    (hG : IsWordTransport (fun s w => ∑ l, r l w * φ l s) G a b S)
    (hG' : IsWordTransport (fun s w => ∑ l, r' l w * φ l s) G' a b S)
    (hΛc : ∀ l, ContinuousOn (Λ l) (Icc a b))
    (hΛ : ∀ l, ∀ s ∈ Ioo a b \ S, HasDerivAt (Λ l) (φ l s) s)
    (hr0 : ∀ l, r l [] = 0) (hr : ∀ l w, w.length ≤ n → r l w = r' l w)
    {s : ℝ} (hs : s ∈ Icc a b) :
    (∀ w, w.length ≤ n → G s w = G' s w) ∧
      ∀ w, w.length = n + 1 → G s w - G' s w = ∑ l, (r l w - r' l w) * (Λ l s - Λ l a) := by
  have hr0' : ∀ l, r' l [] = 0 := fun l => by rw [← hr l [] (Nat.zero_le n), hr0]
  have hnil : ∀ s ∈ Icc a b, G s [] = 1 := fun s hs =>
    hG.nil hS (fun s _ => by simp [hr0]) hs
  have hnil' : ∀ s ∈ Icc a b, G' s [] = 1 := fun s hs =>
    hG'.nil hS (fun s _ => by simp [hr0']) hs
  -- the terms of the two derivatives that agree
  have hterm : ∀ s, ∀ u v : List (Fin m), v.length ≤ n → (v ≠ [] → G s u = G' s u) →
      G s u * ∑ l, r l v * φ l s - G' s u * ∑ l, r' l v * φ l s = 0 := by
    intro s u v hv hu
    have e : ∑ l, r l v * φ l s = ∑ l, r' l v * φ l s :=
      Finset.sum_congr rfl fun l _ => by rw [hr l v hv]
    rcases eq_or_ne v [] with rfl | hne
    · simp [hr0, hr0']
    · rw [e, hu hne, sub_self]
  -- the coefficients of the words of length at most `n`
  have hlow : ∀ N, ∀ w : List (Fin m), w.length = N → N ≤ n → ∀ s ∈ Icc a b, G s w = G' s w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w hw hN s hs
      have hc : ContinuousOn (fun s => G s w - G' s w) (Icc a b) :=
        (hG.continuousOn w).sub (hG'.continuousOn w)
      have hd : ∀ s ∈ Ioo a b \ S, HasDerivAt (fun s => G s w - G' s w) 0 s := by
        intro s hs
        have h := (hG.hasDerivAt s hs w).sub (hG'.hasDerivAt s hs w)
        have e : wordMul (G s) (fun w => ∑ l, r l w * φ l s) w -
            wordMul (G' s) (fun w => ∑ l, r' l w * φ l s) w = 0 := by
          rw [wordMul, wordMul, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i hi => ?_
          refine hterm s _ _ (by rw [List.length_drop]; omega) fun hne => ?_
          have hi' : i < w.length := by
            by_contra hcon
            exact hne (List.drop_eq_nil_iff.mpr (by omega))
          exact ih i (by omega) (w.take i) (by rw [List.length_take]; omega) (by omega) s
            (Ioo_subset_Icc_self hs.1)
        rwa [e] at h
      have h := eq_left_of_hasDerivAt_zero_off_countable hS hc hd hs
      rw [hG.init, hG'.init, sub_self] at h
      exact sub_eq_zero.mp h
  refine ⟨fun w hw => hlow _ w rfl hw s hs, fun w hw => ?_⟩
  -- the coefficients of the words of length `n + 1`
  have hc : ContinuousOn
      (fun s => G s w - G' s w - ∑ l, (r l w - r' l w) * (Λ l s - Λ l a)) (Icc a b) :=
    ((hG.continuousOn w).sub (hG'.continuousOn w)).sub
      (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul
        ((hΛc l).sub continuousOn_const))
  have hd : ∀ s ∈ Ioo a b \ S, HasDerivAt
      (fun s => G s w - G' s w - ∑ l, (r l w - r' l w) * (Λ l s - Λ l a)) 0 s := by
    intro s hs
    have h := ((hG.hasDerivAt s hs w).sub (hG'.hasDerivAt s hs w)).sub
      (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
        ((hΛ l s hs).sub_const (Λ l a)).const_mul (r l w - r' l w))
    have e : wordMul (G s) (fun w => ∑ l, r l w * φ l s) w -
        wordMul (G' s) (fun w => ∑ l, r' l w * φ l s) w -
          ∑ l, (r l w - r' l w) * φ l s = 0 := by
      rw [wordMul, wordMul, ← Finset.sum_sub_distrib, hw, Finset.sum_range_succ',
        Finset.sum_eq_zero, zero_add, List.take_zero, List.drop_zero,
        hnil s (Ioo_subset_Icc_self hs.1), hnil' s (Ioo_subset_Icc_self hs.1), one_mul, one_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      · exact Finset.sum_eq_zero fun l _ => by ring
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        refine hterm s _ _ (by rw [List.length_drop]; omega) fun hne => ?_
        have hi'' : i + 1 < w.length := by
          by_contra hcon
          exact hne (List.drop_eq_nil_iff.mpr (by omega))
        exact hlow (i + 1) (w.take (i + 1)) (by rw [List.length_take]; omega) (by omega) s
          (Ioo_subset_Icc_self hs.1)
    rwa [e] at h
  have h := eq_left_of_hasDerivAt_zero_off_countable hS hc hd hs
  simp only [hG.init, hG'.init, sub_self, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp h

/-- The constant family `1` is the transport of the family `0`. -/
theorem wordOne_zero (a b : ℝ) (S : Set ℝ) :
    IsWordTransport (fun _ _ => 0) (fun _ => wordOne (m := m)) a b S where
  init := rfl
  continuousOn _ := continuousOn_const
  hasDerivAt s _ w := by
    have e : wordMul (wordOne (m := m)) (fun _ => 0) w = 0 := by simp [wordMul]
    rw [e]
    exact hasDerivAt_const s _

/-- **Abelianisation of a transport.** Suppose that, off the set `S`, the coefficients of `ϑ s`
on the words of each length other than `1` add up to zero and those on the words of length `1`
add up to the derivative of a function `C`.  Then the coefficients of the transport of `ϑ` on
the words of length `d` add up to `(C s - C a) ^ d / d!`: under the substitution of one variable
for all the variables the transport becomes the exponential of `C s - C a` times the
variable. -/
theorem wordSum_eq_pow (hG : IsWordTransport ϑ G a b S) (hS : S.Countable) {C : ℝ → ℂ}
    (hCc : ContinuousOn C (Icc a b))
    (hC : ∀ s ∈ Ioo a b \ S, HasDerivAt C (wordSum 1 (ϑ s)) s)
    (hϑ : ∀ s ∈ Ioo a b \ S, ∀ d, d ≠ 1 → wordSum d (ϑ s) = 0) (d : ℕ) :
    ∀ s ∈ Icc a b, wordSum d (G s) = (C s - C a) ^ d / (d.factorial : ℂ) := by
  induction d with
  | zero =>
    intro s hs
    rw [wordSum_zero, hG.nil hS (fun s hs => (wordSum_zero (ϑ s)).symm.trans
      (hϑ s hs 0 (by omega))) hs, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  | succ d ih =>
    intro s hs
    have hc : ContinuousOn (fun s => wordSum (d + 1) (G s) -
        (C s - C a) ^ (d + 1) / ((d + 1).factorial : ℂ)) (Icc a b) :=
      (continuousOn_finsetSum _ fun w _ => hG.continuousOn w).sub
        (((hCc.sub continuousOn_const).pow (d + 1)).div_const _)
    have hd : ∀ s ∈ Ioo a b \ S, HasDerivAt (fun s => wordSum (d + 1) (G s) -
        (C s - C a) ^ (d + 1) / ((d + 1).factorial : ℂ)) 0 s := by
      intro s hs
      have h := (HasDerivAt.fun_sum fun w (_ : w ∈ wordsOfLength m (d + 1)) =>
        hG.hasDerivAt s hs w).sub ((((hC s hs).sub_const (C a)).pow (d + 1)).div_const
          ((d + 1).factorial : ℂ))
      have e1 : ∑ w ∈ wordsOfLength m (d + 1), wordMul (G s) (ϑ s) w =
          wordSum d (G s) * wordSum 1 (ϑ s) := by
        change wordSum (d + 1) (wordMul (G s) (ϑ s)) = _
        rw [wordSum_wordMul, Finset.sum_eq_single (d, 1)]
        · intro p hp hne
          rw [hϑ s hs p.2 fun h2 => hne (Prod.ext
            (by have := Finset.mem_antidiagonal.mp hp; simp only at this ⊢; omega) h2), mul_zero]
        · intro h
          exact absurd (Finset.mem_antidiagonal.mpr (rfl : (d, 1).1 + (d, 1).2 = d + 1)) h
      have e : ∑ w ∈ wordsOfLength m (d + 1), wordMul (G s) (ϑ s) w -
          ((d + 1 : ℕ) : ℂ) * (C s - C a) ^ (d + 1 - 1) * wordSum 1 (ϑ s) /
            ((d + 1).factorial : ℂ) = 0 := by
        rw [e1, ih s (Ioo_subset_Icc_self hs.1), Nat.add_sub_cancel, Nat.factorial_succ]
        have h1 : ((d.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
        have h2 : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        push_cast
        push_cast at h2
        field_simp
        ring
      rwa [e] at h
    have h := eq_left_of_hasDerivAt_zero_off_countable hS hc hd hs
    rw [hG.init, wordSum_wordOne (Nat.succ_ne_zero d), sub_self, zero_pow (Nat.succ_ne_zero d),
      zero_div, sub_zero] at h
    exact sub_eq_zero.mp h

end IsWordTransport

end Milnor

end Kontsevich

end
