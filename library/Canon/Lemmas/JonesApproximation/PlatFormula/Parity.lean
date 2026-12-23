import Canon.Lemmas.JonesApproximation.PlatFormula.Circles
import Canon.Lemmas.JonesApproximation.PlatFormula.Transfer
import Canon.Lemmas.JonesRep.WordMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The parity of the circles of a plat closure, and the Jones polynomial at `e^{πi/r}`

The path model of Aharonov, Jones and Landau evaluates the Jones polynomial with
`A⁻² = -e^{πi/r}` as the square root of the variable. With the other square root `e^{πi/r}` of
`e^{2πi/r}` the loop value `2 cos(π/r)` of the Kauffman state sum changes its sign, so the two
values of a plat closure are compared through the parity of the number of circles of each state.
The negatives of the matrices of the Temperley–Lieb generators of the path model satisfy the
relations of the Temperley–Lieb algebra with loop value `-2 cos(π/r)`; comparing this
representation with the path model itself gives the parity: the circles of the plat closure of a
word of `m` generators on `2n` strands are `n + m` modulo `2`.

## Main statements

* `JonesApproximation.platLoops_mod_two`: `platLoops n T ≡ n + |T|` modulo `2`.
* `JonesApproximation.eval₂_jones_platClosure_exp`: the Jones polynomial of the plat closure of a
  word `w` on `2n` strands with `e^{πi/r}` as the square root of the variable, divided by
  `(2 cos(π/r)) ^ (n - 1)`, is `(-1) ^ (n - 1)` times a product over the crossings of powers of
  `e^{πi/(2r)}` times the complex conjugate of the entry at the zigzag walk of the matrix of `w`
  in the path model.
-/

namespace JonesApproximation

open JonesRep TemperleyLiebB

/-- The negatives of the matrices of the generators of the path model represent the
Temperley–Lieb algebra with loop value `-2 cos(π/k)`. -/
theorem exists_algHom_neg_tl (k n ℓ : ℕ) :
    ∃ f : TL ℝ (-(2 * Real.cos (Real.pi / k))) n →ₐ[ℝ] Matrix (Path k n ℓ) (Path k n ℓ) ℝ,
      ∀ (i : ℕ) (hi : i + 1 < n), f (TL.gen ℝ (-(2 * Real.cos (Real.pi / k))) i hi) =
        -tl k n ℓ ⟨i, by omega⟩ := by
  obtain ⟨f, hf⟩ := TL.exists_algHom_of_relations (k := ℝ) (δ := -(2 * Real.cos (Real.pi / k)))
    (n := n) (fun i => -tlOrZero k n ℓ i)
    (fun i hi => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1), neg_mul_neg, neg_smul_neg]
      exact tl_mul_self _)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1), tlOrZero_of_lt k n ℓ (by omega : j < n - 1),
        neg_mul_neg, mul_neg, neg_inj]
      rcases hij with h | h
      · exact tl_mul_mul_self' (i := ⟨j, by omega⟩) (j := ⟨i, by omega⟩) h
      · exact tl_mul_mul_self (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h)
    (fun i j hi hj hij => by
      rw [tlOrZero_of_lt k n ℓ (by omega : i < n - 1), tlOrZero_of_lt k n ℓ (by omega : j < n - 1),
        neg_mul_neg, neg_mul_neg]
      exact tl_comm_of_add_two_le (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) (by
        change i + 2 ≤ j
        omega))
  exact ⟨f, fun i hi => by rw [hf i hi, tlOrZero_of_lt k n ℓ (by omega : i < n - 1)]⟩

/-- The entry at the zigzag walk of a matrix between two copies of the product of the generators
at the even places. -/
theorem capWord_mul_mul_capWord_apply_zigzag (k n : ℕ) (hk : 3 ≤ k)
    (M : Matrix (Path k (2 * n) 1) (Path k (2 * n) 1) ℝ) :
    (((Braid.capWord n).map (tlOrZero k (2 * n) 1)).prod * M *
        ((Braid.capWord n).map (tlOrZero k (2 * n) 1)).prod) (zigzag k n hk) (zigzag k n hk) =
      (2 * Real.cos (Real.pi / k)) ^ n * M (zigzag k n hk) (zigzag k n hk) *
        (2 * Real.cos (Real.pi / k)) ^ n := by
  classical
  have hP := prod_tlOrZero_zigzag k n hk (Braid.capWord n) (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact ⟨j, List.mem_range.1 hj, rfl⟩)
  have hlen : (Braid.capWord n).length = n := by
    unfold Braid.capWord
    rw [List.length_map, List.length_range]
  rw [hlen] at hP
  rw [Matrix.mul_apply,
    Finset.sum_eq_single (zigzag k n hk)
      (fun b _ hb => by rw [(hP b).1, if_neg hb, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).1, if_pos rfl, Matrix.mul_apply,
    Finset.sum_eq_single (zigzag k n hk)
      (fun b _ hb => by rw [(hP b).2, if_neg hb, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), (hP _).2, if_pos rfl]

/-- A power of the matrix `-1` acts as the same power of the scalar `-1`. -/
theorem neg_one_pow_mul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℝ) : (-1 : Matrix ι ι ℝ) ^ m * P = (-1 : ℝ) ^ m • P := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_smul]

/-- **The parity of the circles of a plat closure**, as a sign: for a word `T` in the
Temperley–Lieb generators on `2n` strands, `(-1) ^ platLoops n T = (-1) ^ (n + |T|)`. -/
theorem neg_one_pow_platLoops (n : ℕ) (T : List (Fin (2 * n - 1))) :
    (-1 : ℝ) ^ Braid.platLoops n T = (-1) ^ (n + T.length) := by
  classical
  have hk : 3 ≤ 3 := le_refl 3
  obtain ⟨f, hf⟩ := exists_algHom_neg_tl 3 (2 * n) 1
  have hd : (2 * Real.cos (Real.pi / (3 : ℕ))) ≠ 0 := (two_mul_cos_pos hk).ne'
  -- the images of the three products
  have hcap : ((Braid.capWord n).map fun i =>
      f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i)) =
        ((Braid.capWord n).map (tlOrZero 3 (2 * n) 1)).map Neg.neg := by
    rw [List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have hj' : j < n := List.mem_range.1 hj
    have h1 : 2 * j + 1 < 2 * n := by omega
    rw [TL.genOrOne_of_lt h1, hf _ h1, Function.comp_apply,
      tlOrZero_of_lt 3 (2 * n) 1 (by omega)]
  have hword : (T.map fun i : Fin (2 * n - 1) =>
      f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i.val)) =
        (T.map (tl 3 (2 * n) 1)).map Neg.neg := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have h1 : (i : ℕ) + 1 < 2 * n := by have := i.isLt; omega
    rw [TL.genOrOne_of_lt h1, hf _ h1, Function.comp_apply]
  have key := congrArg f
    (Braid.capWord_mul_word_mul_capWord ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) n T)
  rw [map_mul, map_mul, map_smul, map_list_prod, map_list_prod, List.map_map, List.map_map] at key
  change ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i)).prod *
      (T.map fun i : Fin (2 * n - 1) =>
        f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i.val)).prod *
      ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i)).prod =
    (-(2 * Real.cos (Real.pi / (3 : ℕ)))) ^ Braid.platLoops n T •
      ((Braid.capWord n).map fun i =>
        f (TL.genOrOne ℝ (-(2 * Real.cos (Real.pi / (3 : ℕ)))) (2 * n) i)).prod at key
  have hlen : (Braid.capWord n).length = n := by
    unfold Braid.capWord
    rw [List.length_map, List.length_range]
  rw [hcap, hword, List.prod_map_neg, List.prod_map_neg, List.length_map, List.length_map, hlen,
    neg_one_pow_mul_matrix, neg_one_pow_mul_matrix, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_smul] at key
  have hentry := congrFun (congrFun key (zigzag 3 n hk)) (zigzag 3 n hk)
  rw [Matrix.smul_apply, Matrix.smul_apply, capWord_mul_mul_capWord_apply_zigzag, smul_eq_mul,
    smul_eq_mul] at hentry
  have hP := (prod_tlOrZero_zigzag 3 n hk (Braid.capWord n) (fun i hi => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    exact ⟨j, List.mem_range.1 hj, rfl⟩) (zigzag 3 n hk)).1
  rw [if_pos rfl, hlen] at hP
  rw [hP] at hentry
  have hF := two_mul_cos_pow_platLoops 3 n hk T
  unfold tlWordMatrix at hF
  have hE : (2 * Real.cos (Real.pi / (3 : ℕ))) ^ Braid.platLoops n T *
      (2 * Real.cos (Real.pi / (3 : ℕ))) ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd)
  have hsq : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [neg_pow (2 * Real.cos (Real.pi / (3 : ℕ)))] at hentry
  rw [pow_add]
  refine mul_right_cancel₀ hE ?_
  linear_combination (-((-1 : ℝ) ^ n)) * hentry -
    ((-1 : ℝ) ^ n) ^ 3 * (-1) ^ T.length * (2 * Real.cos (Real.pi / (3 : ℕ))) ^ n * hF +
    (-((-1 : ℝ) ^ Braid.platLoops n T * ((2 * Real.cos (Real.pi / (3 : ℕ))) ^ Braid.platLoops n T *
        (2 * Real.cos (Real.pi / (3 : ℕ))) ^ n)) +
      (-1 : ℝ) ^ n * (-1) ^ T.length * ((2 * Real.cos (Real.pi / (3 : ℕ))) ^ Braid.platLoops n T *
        (2 * Real.cos (Real.pi / (3 : ℕ))) ^ n)) * hsq

/-- **The parity of the circles of a plat closure.** The number of circles of the plat closure
of a word `T` in the Temperley–Lieb generators on `2n` strands has the parity of `n + |T|`. -/
theorem platLoops_mod_two (n : ℕ) (T : List (Fin (2 * n - 1))) :
    Braid.platLoops n T % 2 = (n + T.length) % 2 := by
  have h := neg_one_pow_platLoops n T
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n + T.length)] at h
  rcases Nat.mod_two_eq_zero_or_one (Braid.platLoops n T) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (n + T.length) with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> norm_num at h

/-! ### The Jones polynomial with `e^{πi/r}` as the square root of the variable -/

open Diagram LinkPoly LaurentPolynomial

/-- The number of letters of the word of a state: the number of letters whose bit agrees with
their flag. -/
theorem length_stateWord {m : ℕ} (w : List (Fin m × Bool)) (s : Fin w.length → Bool) :
    (stateWord w s).length = (Finset.univ.filter fun l => s l = (w.get l).2).card := by
  unfold stateWord
  rw [List.length_map]
  rfl

/-- The signs by which the terms of a state in the two state sums differ make a product over
the letters that does not depend on the state. -/
theorem neg_I_pow_mul_I_pow_mul_neg_one_pow {m : ℕ} (w : List (Fin m × Bool))
    (s : Fin w.length → Bool) :
    (-Complex.I) ^ (Finset.univ.filter fun l => s l = false).card *
        Complex.I ^ (Finset.univ.filter fun l => s l = true).card *
        (-1) ^ (stateWord w s).length =
      ∏ l : Fin w.length, if (w.get l).2 then -Complex.I else Complex.I := by
  rw [length_stateWord, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_const,
    Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  cases s l <;> cases (w.get l).2 <;> simp

/-- A power with the negative of a sum of integers as its exponent is a product. -/
theorem zpow_neg_sum {ι : Type*} (s : Finset ι) (y : ℂ) (hy : y ≠ 0) (f : ι → ℤ) :
    y ^ (-∑ i ∈ s, f i) = ∏ i ∈ s, y ^ (-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_add, zpow_add₀ hy, ih]

/-- The exponent of `e^{πi/(2r)}` that a crossing of a plat closure contributes to the Jones
polynomial with `e^{πi/r}` as the square root of the variable. The crossing is a letter with the
flag `flag`, and `same` tells whether the strand leaves the crossing at both of its ends `0` and
`1` or at neither. -/
def crossingExponent (r : ℕ) (flag same : Bool) : ℕ :=
  if flag then (if same then r - 3 else r + 3) else (if same then 3 * r + 3 else 3 * r - 3)

/-- **The Jones polynomial of a plat closure at `e^{πi/r}`.** Let `r ≥ 3`, `d = 2 cos(π/r)` and
`ζ = e^{πi/(2r)}`, and let `w` be a braid word on `2n` strands, `n ≥ 1`, with an orientation `o`
of its plat closure. The Jones polynomial of the plat closure with `e^{πi/r}` substituted for
`t ^ (1 / 2)`, divided by `d ^ (n - 1)`, is `(-1) ^ (n - 1)` times the product over the
crossings `c` of `ζ ^ crossingExponent r f c`, with `f` the flag of the letter and `c` telling
whether `o` leaves the crossing at both of its ends `0` and `1` or at neither, times the complex
conjugate of the entry at the zigzag walk of the matrix of `w` in the path model. -/
theorem eval₂_jones_platClosure_exp (r n : ℕ) (hr : 3 ≤ r) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) :
    eval₂ (Int.castRingHom ℂ) (Circle.toUnits (Circle.exp (Real.pi / r)))
          (jones (Braid.platClosure n w) o) /
        ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) =
      (-1) ^ (n - 1) *
        (∏ c : Fin w.length, Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^
          crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1))) *
        star (wordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr)) := by
  classical
  set z : ℂ := Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) with hz_def
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hzr : z ^ r = Complex.I := by
    have e : (r : ℂ) * (((Real.pi / (2 * r) : ℝ) : ℂ) * Complex.I) =
        Real.pi / 2 * Complex.I := by
      push_cast
      field_simp
    rw [hz_def, ← Complex.exp_nat_mul, e, Complex.exp_pi_div_two_mul_I]
  have hA : kauffmanA r = Complex.I * z⁻¹ := by
    unfold kauffmanA
    rw [hz_def, ← Complex.exp_neg]
    congr 2
    push_cast
    ring
  set B : ℂˣ := (Units.mk0 z hz)⁻¹ with hB
  set Au : ℂˣ := Units.mk0 (kauffmanA r) (kauffmanA_ne_zero r) with hAu
  have hBval : (B : ℂ) = -Complex.I * kauffmanA r := by
    rw [hB, Units.val_inv_eq_inv_val, Units.val_mk0, hA]
    linear_combination z⁻¹ * Complex.I_mul_I
  have hBinv : ((B⁻¹ : ℂˣ) : ℂ) = Complex.I * (kauffmanA r)⁻¹ := by
    rw [hB, inv_inv, Units.val_mk0, hA, mul_inv, inv_inv, ← mul_assoc,
      mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
  have hpt : Circle.toUnits (Circle.exp (Real.pi / r)) = B⁻¹ ^ 2 := by
    apply Units.ext
    rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, Units.val_pow_eq_pow_val, hB,
      inv_inv, Units.val_mk0, hz_def, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  -- the loop values
  have hδA : -(kauffmanA r) ^ 2 - ((kauffmanA r)⁻¹) ^ 2 =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
    linear_combination -kauffmanA_sq_add_inv_sq r
  have hδB : -(B : ℂ) ^ 2 - ((B⁻¹ : ℂˣ) : ℂ) ^ 2 = -((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) := by
    rw [hBval, hBinv, mul_pow, mul_pow, neg_sq, Complex.I_sq]
    linear_combination kauffmanA_sq_add_inv_sq r
  -- the two state sums
  have hsumA : normBracket Au (Braid.platClosure n w) =
      ∑ s : Fin w.length → Bool,
        kauffmanA r ^ (Finset.univ.filter fun l => s l = false).card *
          (kauffmanA r)⁻¹ ^ (Finset.univ.filter fun l => s l = true).card *
          ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^
            ((Braid.platClosure n w).numCircles s - 1) := by
    unfold normBracket
    rw [hAu, Units.val_inv_eq_inv_val, Units.val_mk0, hδA]
    rfl
  have hsumB : normBracket B (Braid.platClosure n w) =
      ∑ s : Fin w.length → Bool,
        (-Complex.I * kauffmanA r) ^ (Finset.univ.filter fun l => s l = false).card *
          (Complex.I * (kauffmanA r)⁻¹) ^ (Finset.univ.filter fun l => s l = true).card *
          (-((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)) ^
            ((Braid.platClosure n w).numCircles s - 1) := by
    unfold normBracket
    rw [hδB, hBval, hBinv]
    rfl
  have hsum : normBracket B (Braid.platClosure n w) =
      (-1) ^ (n - 1) * (∏ l : Fin w.length, if (w.get l).2 then -Complex.I else Complex.I) *
        normBracket Au (Braid.platClosure n w) := by
    rw [hsumB, hsumA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : 1 ≤ (Braid.platClosure n w).numCircles s :=
      one_le_numCircles _ (platClosure_numCrossings_pos_or_loops_pos hn w) s
    have hpar : (-1 : ℂ) ^ ((Braid.platClosure n w).numCircles s - 1) =
        (-1) ^ (n - 1) * (-1) ^ (stateWord w s).length := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n - 1 + _)]
      congr 1
      have := platLoops_mod_two n (stateWord w s)
      rw [← Braid.numCircles_platClosure_eq_platLoops w s] at this
      omega
    rw [← neg_I_pow_mul_I_pow_mul_neg_one_pow w s,
      neg_pow (((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)), hpar, mul_pow, mul_pow]
    ring
  -- the state sum of the path model
  have hA3 : normBracket Au (Braid.platClosure n w) =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) *
        platWordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr) := by
    have h1 := eval₂_jones_platClosure_of_circles r n hr hn w o fun s =>
      (congrArg (fun c => (2 * Real.cos (Real.pi / r)) ^ c)
        (Braid.numCircles_platClosure_eq_platLoops w s)).trans
        (two_mul_cos_pow_platLoops r n hr _)
    rw [eval₂_jones_eq_zpow_mul_normBracket, mul_assoc] at h1
    exact mul_left_cancel₀ (Units.ne_zero _) h1
  -- the entry of the path model
  have hstar : platWordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr) =
      star (wordMatrix r (2 * n) 1 w (zigzag r n hr) (zigzag r n hr)) := by
    rw [platWordMatrix_eq_map_star]
    rfl
  -- the units of the crossings
  have hy : (((-B ^ 3 : ℂˣ) : ℂ)) = -(z⁻¹) ^ 3 := by
    rw [Units.val_neg, Units.val_pow_eq_pow_val, hB, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hy0 : -(z⁻¹) ^ 3 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero hz))
  have hunit : ((((-B ^ 3) ^ (-(Braid.platClosure n w).writhe o) : ℂˣ) : ℂ)) *
      (∏ l : Fin w.length, if (w.get l).2 then -Complex.I else Complex.I) =
      ∏ c : Fin w.length, z ^ crossingExponent r (w.get c).2 (o.out (c, 0) == o.out (c, 1)) := by
    have e1 : ((-(z⁻¹) ^ 3) ^ (-(Braid.platClosure n w).writhe o) : ℂ) =
        ∏ c : Fin w.length, (-(z⁻¹) ^ 3) ^ (-(Braid.platClosure n w).sign o c) :=
      zpow_neg_sum Finset.univ _ hy0 _
    rw [Units.val_zpow_eq_zpow_val, hy, e1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    have e2 : (Braid.platClosure n w).sign o c =
        if (o.out (c, 0) == o.out (c, 1)) != (w.get c).2 then 1 else -1 := by
      unfold PD.sign
      rw [Braid.PlatModel.oddOver_platClosure]
    rw [e2]
    unfold crossingExponent
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq, neg_one_mul]
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero _ hz
    have h1 : z ^ (r - 3) = Complex.I * (z ^ 3)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hz3).2 (by rw [← pow_add, Nat.sub_add_cancel hr, hzr])
    have h2 : z ^ (r + 3) = Complex.I * z ^ 3 := by rw [pow_add, hzr]
    have h3 : z ^ (3 * r + 3) = -Complex.I * z ^ 3 := by
      rw [pow_add, mul_comm 3 r, pow_mul, hzr, hI3]
    have h4 : z ^ (3 * r - 3) = -Complex.I * (z ^ 3)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hz3).2 (by
        rw [← pow_add, Nat.sub_add_cancel (by omega), mul_comm 3 r, pow_mul, hzr, hI3])
    generalize (w.get c).2 = f
    generalize (o.out (c, 0) == o.out (c, 1)) = b
    cases f <;> cases b
    · change (-(z⁻¹) ^ 3) ^ (-(-1 : ℤ)) * Complex.I = z ^ (3 * r - 3)
      rw [neg_neg, zpow_one, inv_pow, h4]
      ring
    · change (-(z⁻¹) ^ 3) ^ (-(1 : ℤ)) * Complex.I = z ^ (3 * r + 3)
      rw [zpow_neg, zpow_one, inv_pow, inv_neg, inv_inv, h3]
      ring
    · change (-(z⁻¹) ^ 3) ^ (-(1 : ℤ)) * -Complex.I = z ^ (r + 3)
      rw [zpow_neg, zpow_one, inv_pow, inv_neg, inv_inv, h2]
      ring
    · change (-(z⁻¹) ^ 3) ^ (-(-1 : ℤ)) * -Complex.I = z ^ (r - 3)
      rw [neg_neg, zpow_one, inv_pow, h1]
      ring
  rw [hpt, eval₂_jones_eq_zpow_mul_normBracket, hsum, hA3, ← hunit, ← hstar]
  have hd0 : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (two_mul_cos_pos hr).ne')
  field_simp

end JonesApproximation
