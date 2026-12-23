/-
The order of the factors in the Kontsevich integral of a product: for the three strands that
move one after the other, the integral of the product is not the product of the integrals in
the other order.
-/
import Canon.Lemmas.Kontsevich.PlanarStrandsProduct
import Canon.Lemmas.Kontsevich.MiddleStrandFeet

/-!
# The order of the factors in the Kontsevich integral of a product

`TangleB.shearStrands` is the product `A · B` of its upper half `A`, in which only the strand `0`
moves, and its lower half `B`, in which only the strand `2` moves.  Up to degree two its
Kontsevich integral is `Z(A) Z(B)` (`Kontsevich.stringLinkIntegral.term_shearStrands_double`).
This file shows that it is not `Z(B) Z(A)`: the terms of degree one of `Z(A)` and `Z(B)`,

`(2πi)⁻¹ (log (3/2) t₀₁ + log (4/3) t₀₂)` and `-(2πi)⁻¹ (log (4/3) t₀₂ + log 2 t₁₂)`,

do not commute in the algebra of diagrams on three strands.  The weight system of the cross
product, with the matrix entries `(1, 2)`, `(1, 0)`, `(2, 0)` along the strands, takes the value
`(2πi)⁻² (log (3/2) log (4/3) - log (3/2) log 2 + log (4/3) log 2) ≠ 0` on the product of the
first with the second, and zero on the product in the other order.

## Main results

* `Kontsevich.stringLinkIntegral.so3Strands_ofFeet`: the weight system of the cross product on
  a chord diagram listed by its feet.
* `Kontsevich.stringLinkIntegral.so3Strands_ofFeet_chordsWord_two`: its values on the diagrams
  of two chords on three strands.
* `Kontsevich.stringLinkIntegral.unframedTerm_shearUpper_one`,
  `Kontsevich.stringLinkIntegral.unframedTerm_shearLower_one`: the terms of degree one of the
  two halves.
* `Kontsevich.stringLinkIntegral.term_shearStrands_two_ne`: in degree two, the integral of
  `A · B` is not the term of `Z(B) Z(A)`.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

section Forms

open TangleB

variable (h : ℝ)

/-- The integral over the levels of the form of the chord between the strands `0` and `2` of
the upper half `TangleB.shearUpper`: `log (4/3)`, the distance falling from `1/2` to `3/8`. -/
theorem integral_levelForm_shearUpper_zero_two (hh : 0 < h) :
    ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i (t / 2)) 0 2 τ : ℂ) =
      (Real.log (4 / 3) : ℝ) := by
  rw [integral_levelForm h hh isStrandPositions_shearPosition.upper
    (by decide : (0 : Fin 3) < 2)]
  congr 1
  simp only [shearPosition_zero, shearPosition_two]
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * (0 / 2) - 1 ≤ 0),
    Real.smoothTransition.zero_of_nonpos (by norm_num : (2 : ℝ) * (1 / 2) - 1 ≤ 0),
    ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- The integral over the levels of the form of the chord between the strands `0` and `2` of
the lower half `TangleB.shearLower`: `-log (4/3)`, the distance growing from `3/8` to `1/2`. -/
theorem integral_levelForm_shearLower_zero_two (hh : 0 < h) :
    ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => shearPosition i ((t + 1) / 2)) 0 2 τ : ℂ) =
      -(Real.log (4 / 3) : ℝ) := by
  rw [integral_levelForm h hh isStrandPositions_shearPosition.lower
    (by decide : (0 : Fin 3) < 2), ← Complex.ofReal_neg]
  congr 1
  simp only [shearPosition_zero, shearPosition_two]
  rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * ((0 + 1) / 2)),
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * ((1 + 1) / 2)),
    ← Real.log_div (by norm_num) (by norm_num), ← Real.log_inv]
  norm_num

end Forms

namespace stringLinkIntegral

open TangleB Jacobi TangleDiagram Diagram

/-- The weight system of the cross product on the class of a chord diagram listed by its feet:
the sum over the colourings `k` of the chords of the product of the entries of the strands, the
strand `s` carrying the product of the matrices of the colours of its feet. -/
theorem so3Strands_ofFeet {m d : ℕ} {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (r c : Fin m → Fin 3) :
    so3Strands ℂ r c (ofFeet W) =
      ((∑ k : Fin d → Fin 3, ∏ s, so3Entry ℤ (r s) (c s) ((W s).map fun f => k f.1) : ℤ) : ℂ) := by
  unfold ofFeet
  rw [dif_pos hW, so3Strands_of_intCast, TangleDiagram.so3Sum_eq_sum_comp _ _ (feetEdge d)
    (feetEdge_surjective d) (feetEdge_eq_iff _ _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have : IsEmpty (feetDiagram W hW).V := Fin.isEmpty
  exact (congrArg₂ (· * ·) (Finset.prod_of_isEmpty _) rfl).trans (one_mul _)

/-- The values of the weight system of the cross product, for the matrix entries `(1, 2)`,
`(1, 0)`, `(2, 0)` along the three strands, on the diagrams of a chord above another chord: `1`
for the chord `01` above the chord `12`, `-1` for `01` above `02` and for `02` above `12`, and
zero for the other pairs of chords. -/
theorem so3Strands_ofFeet_chordsWord_two {a b : Fin 3 × Fin 3} (ha : a.1 < a.2)
    (hb : b.1 < b.2) :
    so3Strands ℂ ![1, 1, 2] ![2, 0, 0] (ofFeet (chordsWord ![a, b])) =
      if a = (0, 1) ∧ b = (1, 2) then 1
      else if a = (0, 1) ∧ b = (0, 2) ∨ a = (0, 2) ∧ b = (1, 2) then -1 else 0 := by
  have hW : IsFeetCode (chordsWord ![a, b]) := isFeetCode_chordsWord fun j => by
    fin_cases j
    exacts [ha.ne, hb.ne]
  have key : ∀ a b : Fin 3 × Fin 3, a.1 < a.2 → b.1 < b.2 →
      (∑ k : Fin 2 → Fin 3, ∏ s : Fin 3, so3Entry ℤ (![1, 1, 2] s) (![2, 0, 0] s)
        ((chordsWord ![a, b] s).map fun f => k f.1)) =
      if a = (0, 1) ∧ b = (1, 2) then 1
      else if a = (0, 1) ∧ b = (0, 2) ∨ a = (0, 2) ∧ b = (1, 2) then -1 else 0 := by
    simp only [sum_fin_succ_fun, sum_fin_zero_fun]
    decide
  rw [so3Strands_ofFeet hW, key a b ha hb]
  push_cast
  rfl

variable (h : ℝ) (hh : 0 < h)

/-- The pairs of three strands, the strand with the smaller number first. -/
private theorem filter_fst_lt_snd_three :
    (Finset.univ.filter fun a : Fin 3 × Fin 3 => a.1 < a.2) = {(0, 1), (0, 2), (1, 2)} := by
  decide

/-- **Degree one of the upper half.**  The term of degree one of the Kontsevich integral of
`TangleB.shearUpper`: the chord between the strands `0` and `1` with the coefficient
`(2πi)⁻¹ log (3/2)` plus the chord between the strands `0` and `2` with the coefficient
`(2πi)⁻¹ log (4/3)`. -/
theorem unframedTerm_shearUpper_one :
    unframedTerm (shearUpper h hh) 1 =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (3 / 2) : ℝ)) •
          ofFeet (chordsWord ![((0 : Fin 3), (1 : Fin 3))]) +
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Real.log (4 / 3) : ℝ)) •
          ofFeet (chordsWord ![((0 : Fin 3), (2 : Fin 3))]) := by
  unfold shearUpper
  rw [unframedTerm_planarStrands_one, filter_fst_lt_snd_three, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((0 : Fin 3), (1 : Fin 3))) (by decide),
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((0 : Fin 3), (2 : Fin 3))) (by decide),
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((1 : Fin 3), (2 : Fin 3))) (by decide),
    (integral_levelForm_shearUpper h hh).1, (integral_levelForm_shearUpper h hh).2,
    integral_levelForm_shearUpper_zero_two h hh, mul_zero, zero_smul, add_zero]

/-- **Degree one of the lower half.**  The term of degree one of the Kontsevich integral of
`TangleB.shearLower`: the chord between the strands `0` and `2` with the coefficient
`-(2πi)⁻¹ log (4/3)` plus the chord between the strands `1` and `2` with the coefficient
`-(2πi)⁻¹ log 2`. -/
theorem unframedTerm_shearLower_one :
    unframedTerm (shearLower h hh) 1 =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(Real.log (4 / 3) : ℝ)) •
          ofFeet (chordsWord ![((0 : Fin 3), (2 : Fin 3))]) +
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * -(Real.log 2 : ℝ)) •
          ofFeet (chordsWord ![((1 : Fin 3), (2 : Fin 3))]) := by
  unfold shearLower
  rw [unframedTerm_planarStrands_one, filter_fst_lt_snd_three, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((0 : Fin 3), (1 : Fin 3))) (by decide),
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((0 : Fin 3), (2 : Fin 3))) (by decide),
    coefficient_planarStrands_chordsWord_one h hh _ (a := ((1 : Fin 3), (2 : Fin 3))) (by decide),
    (integral_levelForm_shearLower h hh).1, (integral_levelForm_shearLower h hh).2,
    integral_levelForm_shearLower_zero_two h hh, mul_zero, zero_smul, zero_add]

/-- The numbers `u = log (3/2)`, `v = log (4/3)` and `l = log 2` satisfy `u v - u l + v l ≠ 0`:
as `v = l - u` and `5 u < 3 l`, the number is `l² - u l - u² > 0`. -/
private theorem log_mul_log_sub_ne_zero :
    Real.log (3 / 2) * Real.log (4 / 3) - Real.log (3 / 2) * Real.log 2 +
      Real.log (4 / 3) * Real.log 2 ≠ 0 := by
  have hv : Real.log (4 / 3) = Real.log 2 - Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hu : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h5 : 5 * Real.log (3 / 2) < 3 * Real.log 2 := by
    have hlt : Real.log ((3 / 2) ^ 5) < Real.log (2 ^ 3) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    exact_mod_cast hlt
  rw [hv]
  nlinarith [mul_pos (sub_pos.2 h5) (add_pos (mul_pos (by norm_num : (0 : ℝ) < 3)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))) (mul_pos (by norm_num : (0 : ℝ) < 2) hu)),
    sq_nonneg (Real.log (3 / 2))]

/-- **The order of the factors matters.**  In degree two the Kontsevich integral of
`TangleB.shearStrands`, the product `A · B` of its upper half `A` and its lower half `B`, is not
the term of degree two of the product `Z(B) Z(A)` of the integrals in the other order: the terms
of degree one of `Z(A)` and `Z(B)` do not commute, as the weight system of the cross product
shows. -/
theorem term_shearStrands_two_ne :
    term (shearStrands h hh) 0 2 ≠
      ∑ p ∈ Finset.antidiagonal 2, term (shearLower h hh) 0 p.1 * term (shearUpper h hh) 0 p.2 := by
  intro heq
  have a2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [term_shearStrands_double h hh 2 le_rfl, a2, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, term_zero, term_zero, one_mul, mul_one,
    one_mul, mul_one] at heq
  dsimp only at heq
  have hcomm : term (shearUpper h hh) 0 1 * term (shearLower h hh) 0 1 =
      term (shearLower h hh) 0 1 * term (shearUpper h hh) 0 1 := by
    refine add_right_cancel (b := term (shearUpper h hh) 0 2 + term (shearLower h hh) 0 2) ?_
    calc term (shearUpper h hh) 0 1 * term (shearLower h hh) 0 1 +
          (term (shearUpper h hh) 0 2 + term (shearLower h hh) 0 2) =
        term (shearLower h hh) 0 2 + (term (shearUpper h hh) 0 1 * term (shearLower h hh) 0 1 +
          term (shearUpper h hh) 0 2) := by abel
      _ = term (shearUpper h hh) 0 2 + (term (shearLower h hh) 0 1 * term (shearUpper h hh) 0 1 +
          term (shearLower h hh) 0 2) := heq
      _ = term (shearLower h hh) 0 1 * term (shearUpper h hh) 0 1 +
          (term (shearUpper h hh) 0 2 + term (shearLower h hh) 0 2) := by abel
  rw [term_one, term_one, unframedTerm_shearUpper_one, unframedTerm_shearLower_one] at hcomm
  have hφ := congrArg (so3Strands ℂ ![1, 1, 2] ![2, 0, 0]) hcomm
  have h01 : ((0 : Fin 3), (1 : Fin 3)).1 < ((0 : Fin 3), (1 : Fin 3)).2 := by decide
  have h02 : ((0 : Fin 3), (2 : Fin 3)).1 < ((0 : Fin 3), (2 : Fin 3)).2 := by decide
  have h12 : ((1 : Fin 3), (2 : Fin 3)).1 < ((1 : Fin 3), (2 : Fin 3)).2 := by decide
  have v₁ := so3Strands_ofFeet_chordsWord_two h01 h02
  have v₂ := so3Strands_ofFeet_chordsWord_two h01 h12
  have v₃ := so3Strands_ofFeet_chordsWord_two h02 h02
  have v₄ := so3Strands_ofFeet_chordsWord_two h02 h12
  have v₅ := so3Strands_ofFeet_chordsWord_two h02 h01
  have v₆ := so3Strands_ofFeet_chordsWord_two h12 h01
  have v₇ := so3Strands_ofFeet_chordsWord_two h12 h02
  rw [if_neg (by decide), if_pos (by decide)] at v₁ v₄
  rw [if_pos (by decide)] at v₂
  rw [if_neg (by decide), if_neg (by decide)] at v₃ v₅ v₆ v₇
  simp only [add_mul, mul_add, smul_mul_smul_comm, ofFeet_chordsWord_mul h01.ne h02.ne,
    ofFeet_chordsWord_mul h01.ne h12.ne, ofFeet_chordsWord_mul h02.ne h02.ne,
    ofFeet_chordsWord_mul h02.ne h12.ne, ofFeet_chordsWord_mul h02.ne h01.ne,
    ofFeet_chordsWord_mul h12.ne h01.ne, ofFeet_chordsWord_mul h12.ne h02.ne, map_add, map_smul,
    v₁, v₂, v₃, v₄, v₅, v₆, v₇, smul_eq_mul] at hφ
  have hpi : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  have key : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2 *
      ((Real.log (3 / 2) * Real.log (4 / 3) - Real.log (3 / 2) * Real.log 2 +
        Real.log (4 / 3) * Real.log 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination hφ
  rcases mul_eq_zero.1 key with h0 | h0
  · exact pow_ne_zero 2 hpi h0
  · exact log_mul_log_sub_ne_zero (Complex.ofReal_eq_zero.1 h0)

end stringLinkIntegral

end Kontsevich

end
