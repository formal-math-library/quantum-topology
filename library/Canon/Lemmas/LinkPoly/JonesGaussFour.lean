/-
The Jones polynomial at a primitive eighth root of unity from the Gauss sum of the signed
Laplacian of the checkerboard graph modulo four.
-/
import Canon.Lemmas.JonesCounting.TaitPotts
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The Jones polynomial at `t = ± i` as a Gauss sum modulo `4`

At a primitive eighth root of unity `x`, standing for `t ^ (1 / 2)`, the number
`δ = -x - x⁻¹` has `δ ^ 2 = 2`, and the Jones state sum of a code is a Potts sum with two
colours on its checkerboard graph (`LinkPoly.pow_mul_jonesAt_eq_sum_fin`).  For two colours
`a`, `b`, read as `0` and `1` modulo `4`, the square `(a - b) ^ 2` is `0` when they are equal
and `1` otherwise, so the Potts sum is the product of the weights of the crossings times the
Gauss sum of the signed Laplacian of the graph modulo `4` at the fourth root of unity `x ^ 2`.

* `LinkPoly.sum_prod_ite_eq_mul_sum_pow_four`: the Potts sum as a Gauss sum.
* `LinkPoly.jonesAt_of_eighth_root_eq_zero`: if the Gauss sum vanishes, so does the value of the
  Jones polynomial.
* `LinkPoly.jonesAt_of_eighth_root`: if the Gauss sum is `(x ^ 2) ^ u * (1 + x ^ 2) ^ e`, then
  the value of the Jones polynomial is a sign times a power of `x` times a power of `δ`, whose
  exponent is a natural number because the value is integral over `ℤ`.
-/

namespace LinkPoly

open Diagram JonesCounting Matrix Finset

section Ring

variable {K : Type*} [CommRing K]

/-- The inverse of a primitive eighth root of unity is its seventh power. -/
theorem inv_eq_pow_seven (x : Kˣ) (hx : (x : K) ^ 4 = -1) : ((x⁻¹ : Kˣ) : K) = (x : K) ^ 7 := by
  have h8 : (x : K) ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hx, neg_one_sq]
  calc ((x⁻¹ : Kˣ) : K) = ((x⁻¹ : Kˣ) : K) * (x : K) ^ 8 := by rw [h8, mul_one]
    _ = (((x⁻¹ : Kˣ) : K) * (x : K)) * (x : K) ^ 7 := by ring
    _ = (x : K) ^ 7 := by rw [Units.inv_mul, one_mul]

/-- At a primitive eighth root of unity `x`, the square of `-x - x⁻¹` is `2`. -/
theorem neg_sub_inv_sq_of_pow_four (x : Kˣ) (hx : (x : K) ^ 4 = -1) :
    (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ 2 = 2 := by
  rw [inv_eq_pow_seven x hx]
  linear_combination ((x : K) ^ 10 - (x : K) ^ 6 + 2 * (x : K) ^ 4 + (x : K) ^ 2 - 2) * hx

/-- The factor of an edge of the checkerboard graph at a primitive eighth root of unity `x`:
the weight at equal colours, as the weight times the value of the character `a ↦ (x ^ 2) ^ a`
at the signed square of the difference of the two colours. -/
theorem ite_eq_mul_pow_val_four (x : Kˣ) (hx : (x : K) ^ 4 = -1) (a b t : Bool) :
    (if a = b then (if t = true then -((x⁻¹ : Kˣ) : K) ^ 2 else -(x : K) ^ 2) else 1) =
      (if t = true then -((x⁻¹ : Kˣ) : K) ^ 2 else -(x : K) ^ 2) *
        ((x : K) ^ 2) ^ ((if (!t) = true then (1 : ZMod 4) else -1) *
          ((if a = true then 1 else 0) - (if b = true then 1 else 0)) ^ 2).val := by
  have hval : ∀ a b t : Bool, ((if (!t) = true then (1 : ZMod 4) else -1) *
      ((if a = true then 1 else 0) - (if b = true then 1 else 0)) ^ 2).val =
      if a = b then 0 else if t = true then 3 else 1 := by decide
  have hY := inv_eq_pow_seven x hx
  rw [hval, hY]
  by_cases hab : a = b
  · rw [if_pos hab, if_pos hab, pow_zero, mul_one]
  · rw [if_neg hab, if_neg hab]
    cases t
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      linear_combination hx
    · rw [if_pos rfl, if_pos rfl]
      linear_combination ((x : K) ^ 16 - (x : K) ^ 12 + (x : K) ^ 8 - (x : K) ^ 4 + 1) * hx

/-- The Potts sum of the checkerboard graph at a primitive eighth root of unity `x`: the sum
over the colourings of the dart numbers with two colours is the product of the weights of the
crossings times the Gauss sum of the signed Laplacian modulo `4` at `x ^ 2`. -/
theorem sum_prod_ite_eq_mul_sum_pow_four (x : Kˣ) (hx : (x : K) ^ 4 = -1) (D : PD) :
    ∑ y : Fin (4 * D.numCrossings) → Fin 2, ∏ c : D.Crossing,
        (if y (circleLabel D (c, 0)) = y (circleLabel D (c, 2)) then
          (if D.checkerState (checker D) c = true then -((x⁻¹ : Kˣ) : K) ^ 2 else -(x : K) ^ 2)
        else 1) =
      ((-((x⁻¹ : Kˣ) : K) ^ 2) ^ (univ.filter fun c => D.checkerState (checker D) c = true).card *
        (-(x : K) ^ 2) ^ (univ.filter fun c => D.checkerState (checker D) c = false).card) *
      ∑ y : Fin (4 * D.numCrossings) → Bool,
        ((x : K) ^ 2) ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
          ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
            (fun i => if y i then (1 : ZMod 4) else 0)).val := by
  have h4 : ((x : K) ^ 2) ^ 4 = 1 := by
    rw [← pow_mul, show 2 * 4 = 4 * 2 from rfl, pow_mul, hx, neg_one_sq]
  have hW : ∏ c : D.Crossing, (if D.checkerState (checker D) c = true then
      -((x⁻¹ : Kˣ) : K) ^ 2 else -(x : K) ^ 2) =
      (-((x⁻¹ : Kˣ) : K) ^ 2) ^ (univ.filter fun c => D.checkerState (checker D) c = true).card *
        (-(x : K) ^ 2) ^ (univ.filter fun c => D.checkerState (checker D) c = false).card := by
    rw [prod_ite, prod_const, prod_const]
    congr 3
    exact filter_congr fun c _ => Iff.of_eq (Bool.not_eq_true _)
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => finTwoEquiv) _ _ fun y => ?_
  have hL : (fun i => if (Equiv.piCongrRight fun _ => finTwoEquiv) y i = true then
        (1 : ZMod 4) else 0) ⬝ᵥ
      ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
        (fun i => if (Equiv.piCongrRight fun _ => finTwoEquiv) y i = true then
          (1 : ZMod 4) else 0) =
      ∑ c : D.Crossing, (if (!D.checkerState (checker D) c) = true then (1 : ZMod 4) else -1) *
        ((if finTwoEquiv (y (circleLabel D (c, 0))) = true then 1 else 0) -
          (if finTwoEquiv (y (circleLabel D (c, 2))) = true then 1 else 0)) ^ 2 := by
    rw [taitLaplacian, taitEdges_eq]
    exact dotProduct_map_lapEntry_mulVec (fun c : D.Crossing => circleLabel D (c, 0))
      (fun c : D.Crossing => circleLabel D (c, 2)) (fun c => !D.checkerState (checker D) c) _
  rw [hL, pow_val_sum h4, ← hW, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  have h := ite_eq_mul_pow_val_four x hx (finTwoEquiv (y (circleLabel D (c, 0))))
    (finTwoEquiv (y (circleLabel D (c, 2)))) (D.checkerState (checker D) c)
  simp only [Equiv.apply_eq_iff_eq] at h
  exact h

/-- The algebra of the value at a primitive eighth root of unity `x`: with `δ = -x - x⁻¹`,
`δ ^ 2 = 2`, `-x⁻¹ ^ 2 = x ^ 2`, `-x ^ 2 = x ^ 6`, `1 + x ^ 2 = -x δ`, `x⁻¹ = x ^ 7` and
`-1 = x ^ 4`, the state sum in terms of a Gauss sum `(x ^ 2) ^ u * (1 + x ^ 2) ^ e` becomes a
sign times a power of `x` times a power of `δ`. -/
theorem pow_mul_eq_of_pow_four_eq_neg_one (x : Kˣ) (hx : (x : K) ^ 4 = -1)
    (N v p m a b loops u e : ℕ) (V : K)
    (h : (2 : K) ^ N * (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ (v + 1) * V =
      (-1) ^ (a + b) * (x : K) ^ p * ((x⁻¹ : Kˣ) : K) ^ (2 * m) *
        ((-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ loops * ((x : K) ^ a * ((2 : K) ^ v *
          (((-((x⁻¹ : Kˣ) : K) ^ 2) ^ a * (-(x : K) ^ 2) ^ b) *
            (((x : K) ^ 2) ^ u * (1 + (x : K) ^ 2) ^ e)))))) :
    (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ (2 * N + v + 1) * V =
      ((-1) ^ e * (x : K) ^ (p + 6 * m + 7 * a + 2 * b + 2 * u + e)) *
        (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ (loops + 2 * v + e) := by
  have h8 : (x : K) ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hx, neg_one_sq]
  have hδ := neg_sub_inv_sq_of_pow_four x hx
  have hY := inv_eq_pow_seven x hx
  have e1 : (-1 : K) = (x : K) ^ 4 := hx.symm
  have e2 : -((x⁻¹ : Kˣ) : K) ^ 2 = (x : K) ^ 2 := by
    rw [hY]
    linear_combination (-(x : K) ^ 10 + (x : K) ^ 6 - (x : K) ^ 2) * hx
  have e3 : -(x : K) ^ 2 = (x : K) ^ 6 := by linear_combination (-(x : K) ^ 2) * hx
  have e4 : 1 + (x : K) ^ 2 = -((x : K) * (-(x : K) - ((x⁻¹ : Kˣ) : K))) := by
    rw [hY]
    linear_combination (1 - (x : K) ^ 4) * hx
  have e5 : (x : K) ^ (p + 6 * m + 7 * a + 2 * b + 2 * u + e) =
      (x : K) ^ (p + 14 * m + 7 * a + 10 * b + 2 * u + e) := by
    rw [show p + 14 * m + 7 * a + 10 * b + 2 * u + e =
      (p + 6 * m + 7 * a + 2 * b + 2 * u + e) + 8 * (m + b) by ring, pow_add _ _ (8 * (m + b)),
      pow_mul, h8, one_pow, mul_one]
  rw [e2, e3, e4] at h
  rw [e5]
  generalize -(x : K) - ((x⁻¹ : Kˣ) : K) = δ at h hδ ⊢
  have e6 : δ ^ (2 * N + v + 1) * V = (2 : K) ^ N * δ ^ (v + 1) * V := by
    rw [← hδ, ← pow_mul, ← pow_add, add_assoc]
  rw [e6, h, neg_pow ((x : K) * δ), mul_pow, hY, ← hδ]
  nth_rewrite 1 [e1]
  ring

/-- The Jones state sum at a primitive eighth root of unity `x` in terms of the Gauss sum of
the signed Laplacian of the checkerboard graph modulo `4` at `x ^ 2`. -/
theorem pow_mul_jonesAt_eq_mul_sum_pow_four (x : Kˣ) (hx : (x : K) ^ 4 = -1) (D : PD)
    (o : D.Orientation) (hD : 0 < D.numComponentsB) :
    (2 : K) ^ (4 * D.numCrossings) *
        (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ (numVerts (edgeTableOf D) + 1) * jonesAt x D o =
      (-1) ^ ((univ.filter fun c => D.checkerState (checker D) c = true).card +
          (univ.filter fun c => D.checkerState (checker D) c = false).card) *
        (x : K) ^ (univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Kˣ) : K) ^ (2 * (univ.filter fun c => D.sign o c = -1).card) *
        ((-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ D.loops *
          ((x : K) ^ (univ.filter fun c => D.checkerState (checker D) c = true).card *
            ((2 : K) ^ numVerts (edgeTableOf D) *
              (((-((x⁻¹ : Kˣ) : K) ^ 2) ^
                    (univ.filter fun c => D.checkerState (checker D) c = true).card *
                  (-(x : K) ^ 2) ^
                    (univ.filter fun c => D.checkerState (checker D) c = false).card) *
                ∑ y : Fin (4 * D.numCrossings) → Bool,
                  ((x : K) ^ 2) ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
                    ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
                      (fun i => if y i then (1 : ZMod 4) else 0)).val)))) := by
  have hq : (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^ 2 = ((2 : ℕ) : K) := by
    rw [neg_sub_inv_sq_of_pow_four x hx, Nat.cast_ofNat]
  have hn : (univ.filter fun c => D.checkerState (checker D) c = true).card +
      (univ.filter fun c => D.checkerState (checker D) c = false).card = D.numCrossings := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset D.Crossing))
      fun c => D.checkerState (checker D) c = true
    rw [card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h
    congr 2
    exact filter_congr fun c _ => Iff.of_eq (Bool.not_eq_true _).symm
  have hv : numVerts (edgeTableOf D) ≤ 4 * D.numCrossings := by
    have h := (isCircleLabel_circleLabel D).numCircles_le_card
    rwa [Fintype.card_fin, ← numVerts_eq] at h
  have h := pow_mul_jonesAt_eq_sum_fin x 2 hq D o hD
  rw [sum_prod_ite_eq_mul_sum_pow_four x hx D, Nat.cast_ofNat] at h
  have e : (2 : K) ^ (4 * D.numCrossings) =
      (2 : K) ^ (4 * D.numCrossings - numVerts (edgeTableOf D)) *
        (2 : K) ^ numVerts (edgeTableOf D) := by
    rw [← pow_add, Nat.sub_add_cancel hv]
  rw [hn, e]
  linear_combination (2 : K) ^ numVerts (edgeTableOf D) * h

end Ring

section Field

variable {K : Type*} [Field K] [CharZero K]

/-- At a primitive eighth root of unity `x`, the number `-x - x⁻¹` is not zero. -/
theorem neg_sub_inv_ne_zero_of_pow_four (x : Kˣ) (hx : (x : K) ^ 4 = -1) :
    -(x : K) - ((x⁻¹ : Kˣ) : K) ≠ 0 := by
  intro h0
  have h := neg_sub_inv_sq_of_pow_four x hx
  rw [h0, zero_pow two_ne_zero] at h
  exact two_ne_zero h.symm

/-- **The value at a primitive eighth root of unity, the vanishing case.** At a primitive
eighth root of unity `x` (`t = x ^ 2 = ± i`): if the Gauss sum of the signed Laplacian of the
checkerboard graph modulo `4` at `x ^ 2` vanishes, so does the Jones state sum. -/
theorem jonesAt_of_eighth_root_eq_zero (x : Kˣ) (hx : (x : K) ^ 4 = -1) (D : PD)
    (o : D.Orientation) (hD : 0 < D.numComponentsB)
    (hG : ∑ y : Fin (4 * D.numCrossings) → Bool,
        ((x : K) ^ 2) ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
          ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
            (fun i => if y i then (1 : ZMod 4) else 0)).val = 0) :
    jonesAt x D o = 0 := by
  have h := pow_mul_jonesAt_eq_mul_sum_pow_four x hx D o hD
  rw [hG, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (neg_sub_inv_ne_zero_of_pow_four x hx)))

/-- **The value at a primitive eighth root of unity.** At a primitive eighth root of unity
`x` (`t = x ^ 2 = ± i`): if the Gauss sum of the signed Laplacian of the checkerboard graph
modulo `4` at `I = x ^ 2` is `I ^ u * (1 + I) ^ e`, then the exponent of `δ = -x - x⁻¹` below is
a natural number, because the state sum is integral over `ℤ` and `δ ^ 2 = 2`, and the Jones
state sum is a sign times a power of `x` times a power of `δ`. -/
theorem jonesAt_of_eighth_root (x : Kˣ) (hx : (x : K) ^ 4 = -1) (D : PD)
    (o : D.Orientation) (hD : 0 < D.numComponentsB) (u e : ℕ)
    (hG : ∑ y : Fin (4 * D.numCrossings) → Bool,
        ((x : K) ^ 2) ^ ((fun i => if y i then (1 : ZMod 4) else 0) ⬝ᵥ
          ((taitLaplacian D).map (Int.cast : ℤ → ZMod 4)) *ᵥ
            (fun i => if y i then (1 : ZMod 4) else 0)).val =
      ((x : K) ^ 2) ^ u * (1 + (x : K) ^ 2) ^ e) :
    2 * (4 * D.numCrossings) + 1 ≤ D.loops + e + numVerts (edgeTableOf D) ∧
    jonesAt x D o = (-1) ^ e *
      (x : K) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        6 * (Finset.univ.filter fun c => D.sign o c = -1).card +
        7 * (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card +
        2 * (Finset.univ.filter fun c => D.checkerState (checker D) c = false).card +
        2 * u + e) *
      (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^
        (D.loops + e + numVerts (edgeTableOf D) - (2 * (4 * D.numCrossings) + 1)) := by
  have h := pow_mul_jonesAt_eq_mul_sum_pow_four x hx D o hD
  rw [hG] at h
  have key := pow_mul_eq_of_pow_four_eq_neg_one x hx _ _ _ _ _ _ _ u e _ h
  have h8 : (x : K) ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hx, neg_one_sq]
  have hxi : IsIntegral ℤ (x : K) :=
    IsIntegral.of_pow (n := 8) (by norm_num) (by rw [h8]; exact isIntegral_one)
  have hxi' : IsIntegral ℤ ((x⁻¹ : Kˣ) : K) := by
    rw [inv_eq_pow_seven x hx]
    exact hxi.pow 7
  have hδ0 := neg_sub_inv_ne_zero_of_pow_four x hx
  have hle := le_of_pow_mul_eq_of_isIntegral (q := 2) le_rfl
    (by rw [neg_sub_inv_sq_of_pow_four x hx, Nat.cast_ofNat])
    (isIntegral_jonesAt x hxi hxi' D o)
    (u' := (-1) ^ e * ((x⁻¹ : Kˣ) : K) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        6 * (Finset.univ.filter fun c => D.sign o c = -1).card +
        7 * (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card +
        2 * (Finset.univ.filter fun c => D.checkerState (checker D) c = false).card +
        2 * u + e))
    (by rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, Units.mul_inv, one_pow, mul_one,
      ← pow_two, neg_one_sq, one_pow])
    ((isIntegral_one.neg.pow _).mul (hxi'.pow _)) key
  refine ⟨by omega, ?_⟩
  refine mul_left_cancel₀ (pow_ne_zero (2 * (4 * D.numCrossings) +
    numVerts (edgeTableOf D) + 1) hδ0) ?_
  rw [key, mul_left_comm, ← pow_add]
  congr 2
  omega

end Field

end LinkPoly
