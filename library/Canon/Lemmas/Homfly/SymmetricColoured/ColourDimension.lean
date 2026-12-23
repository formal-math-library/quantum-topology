/-
Quantum dimensions of type A, uniformly in the rank.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Braid
import Canon.Lemmas.Homfly.SymmetricColoured.CentredDeterminant
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAValues
import Mathlib.GroupTheory.OrderOfElement

/-!
# Quantum dimensions of type A, uniformly in the rank

Weyl's quotient for the weight of a decreasing `l` of type `A_(N - 1)` is the product over the
pairs `i < j` of `[l_i - l_j + j - i] / [j - i]`.  If `l` has at most `k` rows, the pairs with
`j ≥ k` telescope to `∏_(t < l_i) [N - i + t] / [k - i + t]`, and so the quantum dimension is a
product in `q` and `a = q ^ N` (`Homfly.SymColour.colourDim`).

## Main results

* `Homfly.SymColour.colourDim`: the product.
* `Homfly.SymColour.weylQuantumDim_eq_colourDim`: it is the quantum dimension at `a = q ^ N`.
-/

noncomputable section

namespace Homfly.SymColour

open Finset QuantumGroup QuantumGroup.CartanDatum

variable {K : Type*} [Field K] (v : Kˣ)

/-- The bracket `(a v ^ c - a⁻¹ v ^ (-c)) / (v - v⁻¹)`, which is `[N + c]` at `a = v ^ N`. -/
def shiftedQInt (a : Kˣ) (c : ℤ) : K :=
  (((a * v ^ c : Kˣ) : K) - ((a⁻¹ * v ^ (-c) : Kˣ) : K)) / ((v : K) - ((v⁻¹ : Kˣ) : K))

/-- At `a = v ^ N` the shifted bracket is the quantum integer of `N + c`. -/
theorem shiftedQInt_zpow (N c : ℤ) : shiftedQInt v (v ^ N) c = qInt v (N + c) := by
  simp only [shiftedQInt, qInt, ← zpow_neg, ← zpow_add, neg_add]

variable {v}

/-- A unit that is not a root of unity differs from its inverse. -/
theorem sub_inv_ne_zero (hv : ¬ IsOfFinOrder v) : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0 := by
  intro h
  refine hv (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
  rw [sq]
  nth_rewrite 1 [Units.ext (sub_eq_zero.1 h)]
  exact inv_mul_cancel v

/-- Quantum integers other than zero do not vanish at a parameter that is not a root of
unity. -/
theorem qInt_ne_zero (hv : ¬ IsOfFinOrder v) {m : ℤ} (hm : m ≠ 0) : qInt v m ≠ 0 := by
  refine div_ne_zero ?_ (sub_inv_ne_zero hv)
  intro h
  have h1 : v ^ m = v ^ (-m) := Units.ext (sub_eq_zero.1 h)
  refine hv (isOfFinOrder_iff_zpow_eq_one.2 ⟨2 * m, by omega, ?_⟩)
  rw [two_mul, zpow_add]
  nth_rewrite 1 [h1]
  rw [← zpow_add, neg_add_cancel, zpow_zero]

variable (v)

/-- The quantum dimension of a weight with at most `k` rows `l`, as a product in `v` and `a`. -/
def colourDim (a : Kˣ) (k : ℕ) (l : ℕ → ℕ) : K :=
  ∏ i ∈ range k,
    (∏ j ∈ Ico (i + 1) k, qInt v ((l i : ℤ) - l j + j - i) / qInt v ((j : ℤ) - i)) *
      ∏ t ∈ range (l i), shiftedQInt v a ((t : ℤ) - i) / qInt v ((k : ℤ) - i + t)

variable {v}

/-- The quotients of the quantum integers along the columns from `k` to `M` telescope. -/
theorem prod_Ico_qInt_div (hv : ¬ IsOfFinOrder v) {i k : ℕ} (hik : i < k) (b : ℕ) :
    ∀ M, k ≤ M → ∏ j ∈ Ico k M, qInt v ((b : ℤ) + j - i) / qInt v ((j : ℤ) - i) =
      ∏ t ∈ range b, qInt v ((M : ℤ) - i + t) / qInt v ((k : ℤ) - i + t) := by
  refine Nat.le_induction ?_ ?_
  · rw [Ico_self, prod_empty]
    exact (prod_eq_one fun t _ => div_self (qInt_ne_zero hv (by omega))).symm
  · intro M hM ih
    rw [prod_Ico_succ_top hM, ih, prod_div_distrib, prod_div_distrib]
    have h1 : qInt v ((M : ℤ) - i) ≠ 0 := qInt_ne_zero hv (by omega)
    have h2 : (∏ t ∈ range b, qInt v ((M : ℤ) - i + t)) * qInt v ((b : ℤ) + M - i) =
        qInt v ((M : ℤ) - i) * ∏ t ∈ range b, qInt v (((M + 1 : ℕ) : ℤ) - i + t) := by
      have := prod_range_succ' (fun t : ℕ => qInt v ((M : ℤ) - i + t)) b
      rw [prod_range_succ] at this
      rw [show ((b : ℤ) + M - i) = (M : ℤ) - i + b by ring, this, mul_comm (qInt v _)]
      congr 1
      · exact prod_congr rfl fun t _ => congrArg _ (by push_cast; ring)
      · simp
    rw [div_mul_div_comm, h2, mul_comm (qInt v ((M : ℤ) - i)), mul_div_mul_right _ _ h1]

/-- With at most `k` rows the product over all pairs is `colourDim` at `a = v ^ M`. -/
theorem prod_pairs_eq_colourDim (hv : ¬ IsOfFinOrder v) {k M : ℕ} (hkM : k ≤ M) {l : ℕ → ℕ}
    (hl : ∀ i, k ≤ i → l i = 0) :
    ∏ i ∈ range M, ∏ j ∈ Ico (i + 1) M,
        qInt v ((l i : ℤ) - l j + j - i) / qInt v ((j : ℤ) - i) =
      colourDim v (v ^ (M : ℤ)) k l := by
  rw [← prod_range_mul_prod_Ico _ hkM, prod_eq_one (s := Ico k M) fun i hi => ?_, mul_one]
  · refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [← prod_Ico_consecutive _ (by omega : i + 1 ≤ k) hkM]
    congr 1
    refine (prod_congr rfl fun j hj => ?_).trans
      ((prod_Ico_qInt_div hv hi (l i) M hkM).trans (prod_congr rfl fun t _ => ?_))
    · rw [hl j (mem_Ico.1 hj).1, Nat.cast_zero, sub_zero]
    · rw [shiftedQInt_zpow]
      congr 2
      ring
  · refine prod_eq_one fun j hj => ?_
    rw [hl i (mem_Ico.1 hi).1, hl j (by have := mem_Ico.1 hi; have := mem_Ico.1 hj; omega),
      Nat.cast_zero, sub_zero, zero_add, div_self]
    exact qInt_ne_zero hv (by have := mem_Ico.1 hj; omega)

/-- The value of the alternating sum over permutations at `e^μ ↦ v ^ (-2ρ, μ)`. -/
theorem expEval_typeAAlternant (n : ℕ) (s : Kˣ) (f : Fin (n + 1) → ℤ) :
    expEval s ((typeA n).scaledPairing (⇑(-(typeA n).twoRho))) (typeAAlternant f) =
      ∏ i, ∏ j ∈ Ioi i, ((((s ^ (typeA n).index) ^ (f j - f i) : Kˣ) : K) -
        (((s ^ (typeA n).index) ^ (f i - f j) : Kˣ) : K)) := by
  rw [← det_zpow_centred, Matrix.det_apply, typeAAlternant, map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [expEval_single, Units.smul_def, zsmul_eq_mul]
  congr 1
  have hg : ∀ g : Fin (n + 1) → ℤ,
      (typeA n).scaledPairing (⇑(-(typeA n).twoRho)) (typeAWeight n g) =
        ∑ j, (typeA n).index * (g j * (2 * (j : ℕ) - n)) := by
    intro g
    have e : g = ∑ j, g j • (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e, map_sum, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_zsmul, map_zsmul, CartanDatum.scaledPairing_apply, Finsupp.coe_neg,
      CartanDatum.form_neg_left, form_twoRho_typeAWeight_single, smul_eq_mul]
    ring
  rw [hg]
  simp only [Matrix.of_apply, Function.comp_apply, ← Units.coe_prod, ← zpow_mul]
  congr 1
  have hz : ∀ (S : Finset (Fin (n + 1))) (g : Fin (n + 1) → ℤ),
      s ^ ∑ i ∈ S, g i = ∏ i ∈ S, s ^ g i := by
    intro S g
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i S hi ih => rw [sum_cons, prod_cons, zpow_add, ih]
  exact hz univ _

/-- **The quantum dimension of type `A` at `a = v ^ N`.**  For a decreasing `l` with at most `k`
rows, Weyl's quotient for the weight of `l` of type `A_n` is `colourDim` at `v ^ (n + 1)`. -/
theorem weylQuantumDim_eq_colourDim {n : ℕ} {s : Kˣ} (hs : ¬ IsOfFinOrder s) {k : ℕ}
    (hk : k ≤ n + 1) {l : ℕ → ℕ} (hl : ∀ i, k ≤ i → l i = 0) (hanti : Antitone l) :
    weylQuantumDim (typeA n) s (typeAWeight n fun i => (l i : ℤ)) =
      colourDim (s ^ (typeA n).index) ((s ^ (typeA n).index) ^ ((n + 1 : ℕ) : ℤ)) k l := by
  set v := s ^ (typeA n).index with hv'
  have hv : ¬ IsOfFinOrder v := fun h => by
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact QuantumInvariant.pow_index_pow_ne_one _ s (isFiniteType_typeA n) hs m hm.ne' h1
  have hd : ∀ i : Fin (n + 1), (typeADelta n i : ℤ) = n - (i : ℕ) := fun i => by
    have := i.isLt
    simp only [typeADelta]
    omega
  have hD : StrictAnti fun i : Fin (n + 1) => (typeADelta n i : ℤ) := fun i j hij => by
    simp only [hd]
    simp only [Fin.lt_def] at hij
    omega
  have hA : StrictAnti fun i : Fin (n + 1) => (l i : ℤ) + typeADelta n i := fun i j hij => by
    have h1 := hanti (Fin.le_def.1 hij.le)
    simp only [hd]
    simp only [Fin.lt_def] at hij
    omega
  rw [weylQuantumDim, ← typeAWeight_typeADelta, weylAlternant_typeAWeight hD, ← map_add,
    show ((fun i : Fin (n + 1) => (l i : ℤ)) + fun i : Fin (n + 1) => (typeADelta n i : ℤ)) =
      fun i : Fin (n + 1) => (l i : ℤ) + typeADelta n i from rfl,
    weylAlternant_typeAWeight hA, expEval_typeAAlternant, expEval_typeAAlternant,
    inv_mul_eq_div, ← prod_pairs_eq_colourDim hv hk hl, ← prod_div_distrib,
    ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => ?_
  have hmap : (Ioi i).map Fin.valEmbedding = Ico ((i : ℕ) + 1) (n + 1) := by
    rw [Fin.map_valEmbedding_Ioi]
    ext j
    simp [mem_Ioo, mem_Ico]
  rw [← prod_div_distrib, ← hmap, prod_map]
  refine prod_congr rfl fun j hj => ?_
  have hne : ((v : K) - ((v⁻¹ : Kˣ) : K)) ≠ 0 := sub_inv_ne_zero hv
  simp only [qInt, Fin.valEmbedding_apply, hd]
  rw [div_div_div_cancel_right₀ hne, ← neg_div_neg_eq, neg_sub, neg_sub]
  congr 4 <;> ring

end Homfly.SymColour
