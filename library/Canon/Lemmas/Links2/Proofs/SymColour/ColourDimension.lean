import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension

/-!
# Quantum dimensions in the invariants coloured by symmetric powers

The proofs on invariants coloured by symmetric powers take the quantum dimension of a colour with at
most `k` rows as a product over the pairs of rows and over the rows, in any field and with the
parameters `v` and `a`. The official quantum dimension is the product over the cells by contents and
hook lengths, as a series in the coupling. This file proves that the product of the proofs is the
product over the cells, for every diagram with at most `k` rows and every `v` that is not a root of
unity, and so that it is the official quantum dimension at `v = q ^ (1 / 2)`.
-/

namespace Published2.Links.SymColour

open Finset Homfly.SymColour

variable {K : Type*} [Field K] {v : Kˣ}

/-- One row of the quantum dimension of the proofs is the product over its cells by hook lengths. -/
theorem prod_row_eq (hv : ¬ IsOfFinOrder v) (R : YoungDiagram) {k i : ℕ} (hk : R.colLen 0 ≤ k)
    (hi : i < k) (f : ℕ → K) :
    (∏ j ∈ Ico (i + 1) k,
          qInt v ((R.rowLen i : ℤ) - R.rowLen j + j - i) / qInt v ((j : ℤ) - i)) *
        ∏ t ∈ range (R.rowLen i), f t / qInt v ((k : ℤ) - i + t) =
      ∏ t ∈ range (R.rowLen i), f t / qInt v (R.hookLength (i, t)) := by
  have h := R.prod_hookLength_row_mul hk hi fun m => qInt v (m : ℤ)
  have h1 : ∏ m ∈ range (R.rowLen i + (k - 1 - i)), qInt v ((m + 1 : ℕ) : ℤ) =
      (∏ j ∈ Ico (i + 1) k, qInt v ((j : ℤ) - i)) *
        ∏ t ∈ range (R.rowLen i), qInt v ((k : ℤ) - i + t) := by
    rw [add_comm, prod_range_add, prod_Ico_eq_prod_range, show k - (i + 1) = k - 1 - i by omega]
    congr 1
    · exact prod_congr rfl fun m _ => congrArg _ (by omega)
    · exact prod_congr rfl fun m _ => congrArg _ (by omega)
  have h2 : ∏ j ∈ Ico (i + 1) k, qInt v ((R.rowLen i : ℤ) - R.rowLen j + j - i) =
      ∏ j ∈ Ico (i + 1) k,
        qInt v ((R.rowLen i + (k - 1 - i) - (R.rowLen j + (k - 1 - j)) : ℕ) : ℤ) := by
    refine prod_congr rfl fun j hj => congrArg _ ?_
    rw [mem_Ico] at hj
    have := R.rowLen_anti i j (by omega)
    omega
  have h3 : ∏ t ∈ range (R.rowLen i), qInt v (R.hookLength (i, t) : ℤ) ≠ 0 :=
    prod_ne_zero_iff.2 fun t ht => qInt_ne_zero hv (by
      have hc := YoungDiagram.mem_iff_lt_rowLen.2 (mem_range.1 ht)
      have := YoungDiagram.mem_iff_lt_colLen.1 hc
      have := mem_range.1 ht
      show ((R.rowLen i + R.colLen t - i - t - 1 : ℕ) : ℤ) ≠ 0
      omega)
  have h4 : ∏ j ∈ Ico (i + 1) k, qInt v ((j : ℤ) - i) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => qInt_ne_zero hv (by
      have := mem_Ico.1 hj
      omega)
  have h5 : ∏ t ∈ range (R.rowLen i), qInt v ((k : ℤ) - i + t) ≠ 0 :=
    prod_ne_zero_iff.2 fun t _ => qInt_ne_zero hv (by omega)
  rw [h1] at h
  rw [prod_div_distrib, prod_div_distrib, prod_div_distrib, h2]
  field_simp
  linear_combination (∏ t ∈ range (R.rowLen i), f t) * h

/-- The quantum dimension of the proofs is the product over the cells of the quotients
`(a v ^ c - a⁻¹ v ^ (-c)) / (v ^ h - v ^ (-h))`, with `c` the content and `h` the hook length: for
every Young diagram with at most `k` rows, in every field, for every `a` and every `v` that is not a
root of unity. -/
theorem colourDim_eq_prod_cells (hv : ¬ IsOfFinOrder v) (a : Kˣ) (R : YoungDiagram) {k : ℕ}
    (hk : R.colLen 0 ≤ k) :
    colourDim v a k R.rowLen =
      ∏ c ∈ R.cells, (((a * v ^ ((c.2 : ℤ) - c.1) : Kˣ) : K) -
          ((a⁻¹ * v ^ (-((c.2 : ℤ) - c.1)) : Kˣ) : K)) /
        (((v ^ (R.hookLength c : ℤ) : Kˣ) : K) - ((v ^ (-(R.hookLength c : ℤ)) : Kˣ) : K)) := by
  rw [R.prod_cells_eq_prod_rows hk, colourDim]
  refine prod_congr rfl fun i hi => ?_
  rw [prod_row_eq hv R hk (mem_range.1 hi)]
  refine prod_congr rfl fun t _ => ?_
  rw [shiftedQInt, qInt, div_div_div_cancel_right₀ (sub_inv_ne_zero hv)]

/-- The quantum dimension of the proofs is the official one: for every Young diagram with at most
`k` rows and every non-zero number `l`, its value in the Laurent series in the coupling at
`v = q ^ (1 / 2)` and `a = l` is the official quantum dimension. -/
theorem colourDim_eq_quantumDimension (l : ℂˣ) (R : YoungDiagram) {k : ℕ} (hk : R.colLen 0 ≤ k) :
    colourDim Homfly.TorusKnot.halfUnit
        (Units.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ).toMonoidHom l) k R.rowLen =
      Homfly.TorusKnot.quantumDimension l R := by
  have hv : ¬ IsOfFinOrder Homfly.TorusKnot.halfUnit := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
    exact Homfly.TorusKnot.halfUnit_zpow_ne_one hn h1
  have hq (m : ℤ) : ((Homfly.TorusKnot.halfUnit ^ m : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      Homfly.TorusKnot.qPow ((m : ℂ) / 2) := by
    rw [Homfly.TorusKnot.halfUnit_zpow, Homfly.TorusKnot.halfPow, Homfly.TorusKnot.expPow_eq_qPow,
      Rat.smul_def]
    congr 1
    push_cast
    ring
  rw [colourDim_eq_prod_cells hv _ R hk, Homfly.TorusKnot.quantumDimension]
  refine prod_congr rfl fun c _ => ?_
  rw [Units.val_mul, Units.val_mul, hq, hq, hq, hq, ← map_inv]
  simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, neg_div]
  rfl

end Published2.Links.SymColour
