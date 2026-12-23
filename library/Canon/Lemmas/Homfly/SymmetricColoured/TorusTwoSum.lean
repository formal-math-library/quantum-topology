/-
The coloured sum of the two-strand torus braids and of the trefoil.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Formula
import Canon.Lemmas.Homfly.SymmetricColoured.TorusTwoEigen
import Canon.Lemmas.Homfly.SymmetricColoured.TorusTwoMoments
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.OrderOfElement

/-!
# The coloured sum of the two-strand torus braids

On two strands the states of content `(2 n - M, M)` are the pairs of monomials, so the weight trace
of the `q`-th power of the generator is the trace of a power of `Homfly.SymColour.pairMatrix`, and
the alternating trace at the rows `(2 n - j, j)` is the `q`-th power of one eigenvalue.  For
`q = 3`, with the framing factor `a ^ (-3 n) v ^ (-3 n (n - 1))`, the coloured sum is
`Homfly.SymColour.trefoilSeq`, as the two halves of the moment are exchanged by the swap of rows.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.colouredSum_two`: the coloured sum of a power of the generator;
* `Homfly.SymColour.colouredSum_trefoil`: the trefoil.
-/

noncomputable section

open Finset QHolonomic Matrix

namespace Homfly.SymColour

variable {K : Type*} [Field K] {v : Kˣ} {n : ℕ}

/-- A pair of monomials as a state of two strands. -/
def stateOf (p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) : Fin 2 → ℕ →₀ ℕ :=
  ![p.1, p.2]

/-- A state determines its pair. -/
theorem stateOf_injective : Function.Injective stateOf := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

/-- A positive letter on a state of two strands. -/
theorem symSite_stateOf (i : Fin (2 - 1)) (p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :
    symSite v (i, true) (Finsupp.single (stateOf p) 1) =
      Finsupp.mapDomain stateOf (symBraid v p.1 p.2) := by
  have hl : siteLeft (k := 2) (i, true) = 0 := Fin.ext (by simp [siteLeft])
  have hr : siteRight (k := 2) (i, true) = 1 := Fin.ext (by simp [siteRight])
  rw [symSite, Finsupp.linearCombination_single, one_smul, if_pos rfl, hl, hr]
  simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  funext x
  funext j
  fin_cases j <;> simp [stateOf]

/-- A power of the generator on the states of two strands. -/
theorem symWord_replicate (i : Fin (2 - 1)) (q : ℕ) (x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) →₀ K) :
    symWord v (List.replicate q (i, true)) (Finsupp.mapDomain stateOf x) =
      Finsupp.mapDomain stateOf ((pairLin v)^[q] x) := by
  induction q generalizing x with
  | zero => rfl
  | succ q ih =>
    have h : symSite v (i, true) (Finsupp.mapDomain stateOf x) =
        Finsupp.mapDomain stateOf (pairLin v x) := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [Finsupp.mapDomain_add, map_add, hf, hg]
      | single p c =>
        rw [Finsupp.mapDomain_single, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single,
          ← Finsupp.smul_single, map_smul, map_smul, symSite_stateOf, Finsupp.mapDomain_smul,
          pairLin, Finsupp.linearCombination_single, one_smul]
    rw [List.replicate_succ, symWord, LinearMap.comp_apply, h, ih, Function.iterate_succ_apply]

/-- The states of two strands of content `(2 n - M, M)`. -/
theorem contentStates_two {M : ℕ} (hM : M ≤ n) :
    contentStates 2 n (content ![((2 * n - M : ℕ) : ℤ), (M : ℤ)]) =
      univ.image fun i => stateOf (twoPair n M i) := by
  set μ := content ![((2 * n - M : ℕ) : ℤ), (M : ℤ)] with hμ
  have hμ' : ∀ c, μ c = if c = 0 then 2 * n - M else if c = 1 then M else 0 := by
    intro c
    simp only [hμ, content, Finsupp.onFinset_apply]
    match c with
    | 0 => simp
    | 1 => simp
    | c + 2 => simp
  ext f
  simp only [contentStates, mem_filter, mem_piAntidiag, mem_image, mem_univ, true_and,
    Fin.sum_univ_two, implies_true, and_true]
  constructor
  · rintro ⟨hsum, hn⟩
    have hc : ∀ c, f 0 c + f 1 c = μ c := fun c => by rw [← hsum, Finsupp.add_apply]
    have h01 : ∀ j c, 1 < c → f j c = 0 := by
      intro j c hc1
      have := hc c
      rw [hμ', if_neg (by omega), if_neg (by omega)] at this
      fin_cases j <;> simp <;> omega
    have key : ∀ j, f j 0 + f j 1 = n ∧ f j = twoMono n (f j 1) := by
      intro j
      have h0 : f j 0 + f j 1 = n := by
        rw [← hn j, Finsupp.sum_of_support_subset _ (s := range 2) ?_ _ fun _ _ => rfl]
        · simp [sum_range_succ]
        · intro c hc'
          rw [mem_range]
          by_contra h
          exact Finsupp.mem_support_iff.1 hc' (h01 j c (by omega))
      refine ⟨h0, ?_⟩
      ext c
      rw [twoMono_apply]
      split_ifs with h h'
      · subst h; omega
      · rw [h']
      · exact h01 j c (by omega)
    have hM1 := hc 1
    rw [hμ', if_neg one_ne_zero, if_pos rfl] at hM1
    refine ⟨⟨f 0 1, by omega⟩, ?_⟩
    funext j
    fin_cases j
    · exact (key 0).2.symm
    · simp only [twoPair, stateOf]
      rw [show M - f 0 1 = f 1 1 by omega]
      exact (key 1).2.symm
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    refine ⟨?_, fun j => ?_⟩
    · ext c
      simp only [stateOf, twoPair, Matrix.cons_val_zero, Matrix.cons_val_one, Finsupp.add_apply,
        twoMono_apply, hμ']
      split_ifs <;> omega
    · fin_cases j
      · exact (mem_mono.1 (twoMono_mem (n := n) (i := i) (by omega))).1
      · exact (mem_mono.1 (twoMono_mem (n := n) (i := M - i) (by omega))).1

/-- The weight trace of a power of the generator at content `(2 n - M, M)`. -/
theorem weightTraceInt_two (i : Fin (2 - 1)) (q : ℕ) {M : ℕ} (hM : M ≤ n) :
    weightTraceInt v n (List.replicate q (i, true)) ![((2 * n - M : ℕ) : ℤ), (M : ℤ)] =
      (pairMatrix v n M ^ q).trace := by
  classical
  rw [weightTraceInt, if_pos (by intro j; fin_cases j <;> simp), weightTrace,
    contentStates_two hM, sum_image fun _ _ _ _ h => twoPair_injective M (stateOf_injective h),
    Matrix.trace]
  refine sum_congr rfl fun u _ => ?_
  have h := symWord_replicate (v := v) i q (Finsupp.single (twoPair n M u) 1)
  rw [Finsupp.mapDomain_single] at h
  rw [h, Finsupp.mapDomain_apply stateOf_injective, pairLin_iterate_single hM]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, (twoPair_injective M).eq_iff]

/-- The alternating trace of a power of the generator at the rows `(2 n - j, j)`. -/
theorem alternatingTrace_two (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) (i : Fin (2 - 1)) (q : ℕ)
    {j : ℕ} (hj : j ≤ n) {l : ℕ → ℕ} (h0 : l 0 = 2 * n - j) (h1 : l 1 = j) :
    alternatingTrace v n (List.replicate q (i, true)) 2 l = twoEigen v n j ^ q := by
  classical
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [alternatingTrace, hu, sum_pair hne]
  have e1 : (fun c : Fin 2 => (l c : ℤ) + ((1 : Equiv.Perm (Fin 2)) c : ℕ) - (c : ℕ)) =
      ![((2 * n - j : ℕ) : ℤ), (j : ℤ)] := by
    funext c
    fin_cases c <;> simp [h0, h1]
  rw [e1, weightTraceInt_two i q hj, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · rw [weightTraceInt, if_neg ?_, neg_zero, add_zero]
    · have h : pairMatrix v n 0 = Matrix.diagonal fun _ => twoEigen v n 0 := by
        ext u w
        obtain rfl : u = 0 := Fin.fin_one_eq_zero u
        obtain rfl : w = 0 := Fin.fin_one_eq_zero w
        rw [Matrix.diagonal_apply_eq, show (0 : Fin (0 + 1)) = Fin.last 0 from rfl,
          pairMatrix_last]
        simp [twoEigen]
      rw [h, Matrix.diagonal_pow, Matrix.trace_diagonal]
      simp
    · intro h
      have := h 1
      simp [h1] at this
  · obtain ⟨M, rfl⟩ : ∃ M, j = M + 1 := ⟨j - 1, by omega⟩
    have e2 : (fun c : Fin 2 => (l c : ℤ) + ((Equiv.swap 0 1 : Equiv.Perm (Fin 2)) c : ℕ) -
        (c : ℕ)) = ![((2 * n - M : ℕ) : ℤ), (M : ℤ)] := by
      funext c
      fin_cases c <;> simp [h0, h1]
      all_goals omega
    rw [e2, weightTraceInt_two i q (by omega), trace_pairMatrix_pow_succ hv (by omega) q]
    ring

/-- The decreasing pairs of rows of total `2 n`. -/
theorem rowVectors_two :
    rowVectors 2 (2 * n) = (range (n + 1)).image fun j => ![2 * n - j, j] := by
  ext l
  simp only [rowVectors, mem_filter, mem_piAntidiag, mem_image, mem_range, Fin.sum_univ_two,
    mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨hsum, hanti⟩
    have := hanti (Fin.zero_le (1 : Fin 2))
    refine ⟨l 1, by omega, ?_⟩
    funext c
    fin_cases c <;> simp
    all_goals omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨by simp; omega, ?_⟩
    intro c d hcd
    fin_cases c <;> fin_cases d <;> simp at hcd ⊢
    omega

/-- `torusFactor` as a product of quotients. -/
theorem torusFactor_eq_prod (a : Kˣ) (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) (i : ℕ) :
    torusFactor a v i = ∏ t ∈ range i, shiftBrc a v ((t : ℤ) - 1) / brc v ((t : ℤ) + 1) := by
  induction i with
  | zero => simp [torusFactor, shiftProd, qFactInv, qFact]
  | succ i ih =>
    have h0 : brc v ((i : ℤ) + 1) ≠ 0 := by
      simpa using brc_ne_zero v hv one_ne_zero (n := (i : ℤ) + 1) (by omega)
    rw [prod_range_succ, ← ih, mul_div_assoc', eq_div_iff h0, mul_comm,
      brc_mul_torusFactor_succ hv, mul_comm]

/-- The quantum dimension of two rows. -/
theorem colourDim_two {a : Kˣ} (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1) (hS : shiftBrc a v (-1) ≠ 0)
    (l : ℕ → ℕ) :
    colourDim v a 2 l = brc v ((l 0 : ℤ) - l 1 + 1) * torusFactor a v (l 0 + 1) *
      torusFactor a v (l 1) / shiftBrc a v (-1) := by
  have hb : brc v 1 ≠ 0 := by
    simpa using brc_ne_zero v hv one_ne_zero (n := 1) one_ne_zero
  have hd : ∀ m : ℤ, qInt v m = brc v m / brc v 1 := by
    intro m
    simp [qInt, brc]
  have hd' : ∀ c : ℤ, shiftedQInt v a c = shiftBrc a v c / brc v 1 := by
    intro c
    simp [shiftedQInt, shiftBrc, brc, mul_comm]
  rw [colourDim, prod_range_succ, prod_range_one, torusFactor_eq_prod a hv, prod_range_succ',
    torusFactor_eq_prod a hv]
  simp only [Nat.Ico_succ_singleton, prod_singleton, Ico_self, prod_empty, one_mul, Nat.cast_zero,
    sub_zero, zero_add, hd, hd', Nat.cast_ofNat, Nat.cast_succ, zero_sub,
    div_div_div_cancel_right₀ hb]
  have e0 : ∀ t : ℕ, (t : ℤ) + 1 - 1 = t ∧ (2 : ℤ) + t = t + 1 + 1 := fun t => ⟨by ring, by ring⟩
  simp only [(e0 _).1, (e0 _).2]
  have e1 : ∀ t : ℕ, (2 : ℤ) - 1 + t = t + 1 := fun t => by ring
  simp only [e1]
  field_simp

/-- **The coloured sum of a power of the generator on two strands.** -/
theorem colouredSum_two {a : Kˣ} (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1)
    (hS : shiftBrc a v (-1) ≠ 0) (i : Fin (2 - 1)) (q : ℕ) :
    colouredSum v a n (List.replicate q (i, true)) =
      ∑ j ∈ range (n + 1), twoEigen v n j ^ q *
        (brc v ((2 * n : ℤ) - 2 * j + 1) * torusFactor a v (2 * n + 1 - j) * torusFactor a v j /
          shiftBrc a v (-1)) := by
  rw [colouredSum, rowVectors_two, sum_image]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have h0 : extendRows ![2 * n - j, j] 0 = 2 * n - j := by simp [extendRows]
    have h1 : extendRows ![2 * n - j, j] 1 = j := by simp [extendRows]
    rw [alternatingTrace_two hv i q (by omega) h0 h1, colourDim_two hv hS, h0, h1,
      show 2 * n - j + 1 = 2 * n + 1 - j by omega,
      show ((2 * n - j : ℕ) : ℤ) - j + 1 = (2 * n : ℤ) - 2 * j + 1 by omega]
  · intro x _ y _ h
    simpa using congrFun h 1

/-- A sum over an antidiagonal of odd total by halves. -/
theorem sum_antidiagonal_halves (n : ℕ) (g : ℕ → ℕ → K) :
    ∑ p ∈ antidiagonal (2 * n + 1), g p.1 p.2 =
      ∑ j ∈ range (n + 1), (g (2 * n + 1 - j) j + g j (2 * n + 1 - j)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ g, show (2 * n + 1).succ = n + 1 + (n + 1) by
    omega, sum_range_add, sum_add_distrib, add_comm]
  congr 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 1 <;> omega

/-- **The trefoil.**  With its framing factor the coloured sum of the cube of the generator is
`trefoilSeq`. -/
theorem colouredSum_trefoil {a : Kˣ} (hv : ∀ z : ℤ, z ≠ 0 → v ^ z ≠ 1)
    (hS : shiftBrc a v (-1) ≠ 0) (i : Fin (2 - 1)) :
    ((a ^ (-3 * (n : ℤ)) * v ^ (-3 * (n : ℤ) * ((n : ℤ) - 1)) : Kˣ) : K) *
        colouredSum v a n (List.replicate 3 (i, true)) = trefoilSeq a v n := by
  rw [colouredSum_two hv hS, trefoilSeq, torusMoment,
    sum_antidiagonal_halves n fun x y => (-1) ^ y *
      ((v ^ (-3 * (x : ℤ) * y + 2 * x) : Kˣ) : K) * torusFactor a v x * torusFactor a v y,
    mul_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  obtain ⟨i', hi'⟩ : ∃ i', i' = 2 * n + 1 - j := ⟨_, rfl⟩
  rw [← hi']
  have hsign : ((-1 : K) ^ i') = -(-1) ^ j := by
    have h : i' + j = 2 * n + 1 := by omega
    calc ((-1 : K) ^ i') = (-1) ^ i' * ((-1) ^ j * (-1) ^ j) := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      _ = (-1) ^ (2 * n + 1) * (-1) ^ j := by rw [← mul_assoc, ← pow_add, h]
      _ = -(-1) ^ j := by rw [pow_succ, pow_mul]; simp
  rw [hsign, twoEigen, mul_pow, ← pow_mul, mul_comm j 3, pow_mul,
    show ((-1 : K) ^ 3) = -1 by norm_num]
  simp only [brc, Units.val_mul, Units.val_zpow_eq_zpow_val, ← zpow_natCast ((v : K) ^ (_ : ℤ)) 3,
    ← _root_.zpow_mul]
  push_cast
  have hvK : (v : K) ≠ 0 := v.ne_zero
  have hi'' : (i' : ℤ) = 2 * n + 1 - j := by omega
  rw [hi'']
  have e1 : (v : K) ^ (-3 * (n : ℤ) * ((n : ℤ) - 1)) *
      (v : K) ^ (((n : ℤ) * n - 2 * n * j + j * j - j) * 3) * (v : K) ^ (2 * (n : ℤ) - 2 * j + 1) =
      (v : K) ^ ((n : ℤ) - 1) *
        (v : K) ^ (-3 * (2 * (n : ℤ) + 1 - j) * j + 2 * (2 * n + 1 - j)) := by
    rw [← zpow_add₀ hvK, ← zpow_add₀ hvK, ← zpow_add₀ hvK]
    congr 1
    ring
  have e2 : (v : K) ^ (-3 * (n : ℤ) * ((n : ℤ) - 1)) *
      (v : K) ^ (((n : ℤ) * n - 2 * n * j + j * j - j) * 3) *
        (v : K) ^ (-(2 * (n : ℤ) - 2 * j + 1)) =
      (v : K) ^ ((n : ℤ) - 1) * (v : K) ^ (-3 * (j : ℤ) * (2 * (n : ℤ) + 1 - j) + 2 * j) := by
    rw [← zpow_add₀ hvK, ← zpow_add₀ hvK, ← zpow_add₀ hvK]
    congr 1
    ring
  field_simp
  linear_combination (torusFactor a v i' * torusFactor a v j) * e1 -
    (torusFactor a v i' * torusFactor a v j) * e2

end Homfly.SymColour

end
