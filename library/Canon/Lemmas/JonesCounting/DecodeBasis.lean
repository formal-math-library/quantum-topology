import Canon.Lemmas.JonesCounting.Decode
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Decoding a count from coordinates with respect to any numbers of a cyclotomic field

Let `r ≥ 3` and `ζ = e ^ (π i / r)`. The decoder of `JonesCounting.exists_polyTime_decode` reads
the coordinates of a number in the powers of `ζ`. Here the powers are replaced by any numbers
`β i` of the field `ℚ(ζ)` (`JonesCounting.exists_polyTime_decode_of_mem_adjoin`), as is needed
when the coordinates are taken in a basis of an isomorphic field.

Every `β i` is a combination `∑ j < 2 r, q i j ζ ^ j` with rational coefficients
(`JonesCounting.exists_eq_sum_pow_of_mem_adjoin`), and `ζ ^ (2 r i + j) = ζ ^ j`. So a
combination `∑ c i β i` is the combination of the powers `ζ ^ k`, `k < 2 r nb`, whose
coefficient at `k = 2 r i + j` is `c i q i j`. The list of these products of fractions
(`JonesCounting.expandList`) is computed in polynomial time from the list of the `c i`
(`JonesCounting.polyTime_expandList`); its members are not in lowest terms, which the decoder
allows (`JonesCounting.decode_eq_of_list`).
-/

namespace JonesCounting

open Complexity PCode IntermediateField

/-! ### Members of `ℚ(e ^ (π i / r))` as combinations of powers -/

/-- The number `e ^ (π i / r)` is a `2 r`-th root of one. -/
theorem exp_pi_mul_I_div_pow_two_mul {r : ℕ} (hr : 0 < r) :
    Complex.exp (Real.pi * Complex.I / r) ^ (2 * r) = 1 := by
  have hrc : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : ((2 * r : ℕ) : ℂ) * (Real.pi * Complex.I / r) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [← Complex.exp_nat_mul, e, Complex.exp_two_pi_mul_I]

/-- Every member of the field `ℚ(ζ)`, `ζ = e ^ (π i / r)`, is a combination of the powers
`1, ζ, …, ζ ^ (2 r - 1)` with rational coefficients. -/
theorem exists_eq_sum_pow_of_mem_adjoin {r : ℕ} (hr : 0 < r) {x : ℂ}
    (hx : x ∈ ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) :
    ∃ q : Fin (2 * r) → ℚ,
      x = ∑ j : Fin (2 * r), (q j : ℂ) * Complex.exp (Real.pi * Complex.I / r) ^ (j : ℕ) := by
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I / r)
  have hζ1 : ζ ^ (2 * r) = 1 := exp_pi_mul_I_div_pow_two_mul hr
  have halg : IsAlgebraic ℚ ζ :=
    (IsIntegral.of_pow (n := 2 * r) (by omega) (hζ1 ▸ isIntegral_one)).isAlgebraic
  have hx' : x ∈ Algebra.adjoin ℚ {ζ} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic halg]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, hp⟩ := hx'
  have hp' : Polynomial.aeval ζ p = x := hp
  have hmem : Polynomial.aeval ζ p ∈
      Submodule.span ℚ (Set.range fun j : Fin (2 * r) => ζ ^ (j : ℕ)) := by
    rw [Polynomial.aeval_eq_sum_range]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨i % (2 * r), Nat.mod_lt _ (by omega)⟩, ?_⟩
    simp only
    conv_rhs => rw [← Nat.div_add_mod i (2 * r), pow_add, pow_mul, hζ1, one_pow, one_mul]
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  refine ⟨q, ?_⟩
  rw [← hp', ← hq]
  exact Finset.sum_congr rfl fun j _ => Rat.smul_def _ _

/-! ### The list of the products of the coordinates by fixed fractions -/

/-- The list of the products of the coordinates in a list by fixed fractions: at the place
`k < n` stands the coordinate `k / m` of the list times the fraction `± a k / d k`, the sign
being minus when `s k` holds. The products are not reduced. -/
def expandList (m n : ℕ) (a d : ℕ → ℕ) (s : ℕ → Bool) (l : List (ℕ × Bool)) :
    List (ℕ × Bool) :=
  (List.range n).flatMap fun k =>
    [(coordNum l (k / m) * a k, xor (coordNeg l (k / m)) (s k)),
      (coordDen l (k / m) * d k, false)]

variable {m n : ℕ} (a d : ℕ → ℕ) (s : ℕ → Bool) (l : List (ℕ × Bool)) {k : ℕ}

/-- The numerators of the list of products. -/
theorem coordNum_expandList (hk : k < n) :
    coordNum (expandList m n a d s l) k = coordNum l (k / m) * a k := by
  rw [coordNum, expandList, (getD_flatMap_pair _ _ _ _ _).1, List.getElem?_range hk]
  rfl

/-- The signs of the list of products. -/
theorem coordNeg_expandList (hk : k < n) :
    coordNeg (expandList m n a d s l) k = xor (coordNeg l (k / m)) (s k) := by
  rw [coordNeg, expandList, (getD_flatMap_pair _ _ _ _ _).1, List.getElem?_range hk]
  rfl

/-- The denominators of the list of products. -/
theorem coordDen_expandList (hk : k < n) :
    coordDen (expandList m n a d s l) k = coordDen l (k / m) * d k := by
  rw [coordDen, expandList, (getD_flatMap_pair _ _ _ _ _).2, List.getElem?_range hk]
  rfl

/-- The list of products is computed in polynomial time from the list. -/
theorem polyTime_expandList (m n : ℕ) (a d : ℕ → ℕ) (s : ℕ → Bool) :
    PolyTime fun l : List (ℕ × Bool) => expandList m n a d s l := by
  induction n with
  | zero => exact polyTime_const _
  | succ n ih =>
    have h₁ : PolyTime fun l : List (ℕ × Bool) => coordNum l (n / m) := by
      unfold coordNum
      have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * (n / m)) () :=
        polyTime_const _
      fun_prop
    have h₂ : PolyTime fun l : List (ℕ × Bool) => coordNeg l (n / m) := by
      unfold coordNeg
      have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * (n / m)) () :=
        polyTime_const _
      fun_prop
    have h₃ : PolyTime fun l : List (ℕ × Bool) => coordDen l (n / m) := by
      unfold coordDen
      have : PolyTime fun _ : List (ℕ × Bool) => List.replicate (2 * (n / m) + 1) () :=
        polyTime_const _
      fun_prop
    have h₄ : PolyTime fun l : List (ℕ × Bool) => xor (coordNeg l (n / m)) (s n) :=
      (PolyTime.of_bool fun b => xor b (s n)).comp h₂
    have h : PolyTime fun l : List (ℕ × Bool) => expandList m n a d s l ++
        [(coordNum l (n / m) * a n, xor (coordNeg l (n / m)) (s n)),
          (coordDen l (n / m) * d n, false)] :=
      ih.append (((h₁.mul (polyTime_const _)).prodMk h₄).cons
        (((h₃.mul (polyTime_const _)).prodMk (polyTime_const _)).cons (polyTime_const _)))
    refine h.congr fun l => ?_
    simp [expandList, List.range_succ]

/-! ### The product of two fractions -/

/-- The real value of the product of two rational numbers, from the absolute values and the
signs of the numerators and from the denominators. -/
theorem ratCast_mul_eq_ite (p q : ℚ) :
    ((p * q : ℚ) : ℝ) =
      if xor (decide (p.num < 0)) (decide (q.num < 0)) then
        -(((p.num.natAbs * q.num.natAbs : ℕ) : ℝ) / ((p.den * q.den : ℕ) : ℝ))
      else ((p.num.natAbs * q.num.natAbs : ℕ) : ℝ) / ((p.den * q.den : ℕ) : ℝ) := by
  have hp : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.den_nz
  have hq : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [Rat.cast_mul]
  by_cases h₁ : p.num < 0 <;> by_cases h₂ : q.num < 0
  · rw [ratCast_eq_neg_of_num_neg p h₁, ratCast_eq_neg_of_num_neg q h₂]
    simp only [h₁, h₂, decide_true, Bool.xor_self, Bool.false_eq_true, if_false]
    push_cast
    field_simp
  · rw [ratCast_eq_neg_of_num_neg p h₁, ratCast_eq_of_num_nonneg q h₂]
    simp only [h₁, h₂, decide_true, decide_false, Bool.xor_false, if_true]
    push_cast
    field_simp
  · rw [ratCast_eq_of_num_nonneg p h₁, ratCast_eq_neg_of_num_neg q h₂]
    simp only [h₁, h₂, decide_true, decide_false, Bool.false_xor, if_true]
    push_cast
    field_simp
  · rw [ratCast_eq_of_num_nonneg p h₁, ratCast_eq_of_num_nonneg q h₂]
    simp only [h₁, h₂, decide_false, Bool.xor_self, Bool.false_eq_true, if_false]
    push_cast
    field_simp

/-! ### The decoder -/

/-- **Decoding in any numbers of the field.** Let `β i`, `i < nb`, be numbers of the field
`ℚ(e ^ (π i / r))`. Some function computed in polynomial time finds the number `g` from the
numerators (absolute value and sign) and the denominators of rational numbers `c i` and the
numbers `N`, `E` and `e` in unary, as soon as `∑ c i β i` lies within `d ^ N / 2 ^ (e + 2)` of
`d ^ N (-1) ^ N ζ ^ E (1 - 2 g / 2 ^ e)`, where `d = 2 cos(π / r)` and
`ζ = e ^ (π i / (2 r))`. -/
theorem exists_polyTime_decode_of_mem_adjoin {r : ℕ} (hr : 3 ≤ r) {nb : ℕ} (β : Fin nb → ℂ)
    (hβ : ∀ i, β i ∈ ℚ⟮Complex.exp (Real.pi * Complex.I / r)⟯) :
    ∃ dec : List (ℕ × Bool) → ℕ → ℕ → ℕ → ℕ,
      PolyTime (fun p : List (ℕ × Bool) × List Unit × List Unit × List Unit =>
        dec p.1 p.2.1.length p.2.2.1.length p.2.2.2.length) ∧
      ∀ (c : Fin nb → ℚ) (N E e g : ℕ), g ≤ 2 ^ e →
        ‖(∑ i : Fin nb, (c i : ℂ) * β i) -
            ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ N * (-1) ^ N *
              Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) ^ E *
              (1 - 2 * ((g : ℂ) / 2 ^ e))‖ ≤
          (2 * Real.cos (Real.pi / r)) ^ N / 2 ^ (e + 2) →
        dec ((List.finRange nb).flatMap fun i =>
            [((c i).num.natAbs, decide ((c i).num < 0)), ((c i).den, false)]) N E e = g := by
  have hr0 : 0 < r := by omega
  have hζ1 := exp_pi_mul_I_div_pow_two_mul hr0
  set ζ : ℂ := Complex.exp (Real.pi * Complex.I / r)
  choose q hq using fun i => exists_eq_sum_pow_of_mem_adjoin hr0 (hβ i)
  -- the fraction at the place `k = 2 r i + j` is `q i j`
  set Q : ℕ → ℚ := fun k =>
    if h : k / (2 * r) < nb then q ⟨k / (2 * r), h⟩ ⟨k % (2 * r), Nat.mod_lt _ (by omega)⟩
    else 0 with hQdef
  have hQ : ∀ (i : Fin nb) (j : Fin (2 * r)), Q ((j : ℕ) + 2 * r * (i : ℕ)) = q i j := by
    intro i j
    have h₁ : ((j : ℕ) + 2 * r * (i : ℕ)) / (2 * r) = i := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.isLt, zero_add]
    have h₂ : ((j : ℕ) + 2 * r * (i : ℕ)) % (2 * r) = j := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    rw [hQdef]
    simp only
    rw [dif_pos (by rw [h₁]; exact i.isLt)]
    exact congrArg₂ q (Fin.ext h₁) (Fin.ext h₂)
  have hdiv : ∀ k : Fin (nb * (2 * r)), (k : ℕ) / (2 * r) < nb := fun k =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))
  -- the constants of the decoder of the powers, for `2 r nb` coordinates
  obtain ⟨e₀, h⟩ := exists_polyTime_numerators_family
    (fun t => if t < 4 * r then Real.cos (Real.pi / (2 * r) * t)
      else (2 * Real.cos (Real.pi / r))⁻¹) (4 * r) fun t _ => isAlgebraic_decode_constant r t
  obtain ⟨cp, cn, hc⟩ := h e₀ le_rfl
  set a : ℕ → ℕ := fun k => (Q k).num.natAbs
  set d : ℕ → ℕ := fun k => (Q k).den
  set s : ℕ → Bool := fun k => decide ((Q k).num < 0)
  refine ⟨fun l N E e => decode r (nb * (2 * r)) e₀ cp cn
    (expandList (2 * r) (nb * (2 * r)) a d s l) N E e, ?_, fun c N E e g _ hnorm => ?_⟩
  · have hl : PolyTime fun p : DecodeInput =>
        (expandList (2 * r) (nb * (2 * r)) a d s p.1, p.2) :=
      ((polyTime_expandList (2 * r) (nb * (2 * r)) a d s).comp PolyTime.fst').prodMk
        PolyTime.snd'
    have hdec := polyTime_decode hr0 (nb * (2 * r)) e₀ (fun t ht => (hc t ht).1)
      (fun t ht => (hc t ht).2.1)
    exact (hdec.comp hl :)
  · -- the coefficients of the powers
    set c' : Fin (nb * (2 * r)) → ℚ := fun k => c ⟨(k : ℕ) / (2 * r), hdiv k⟩ * Q k with hc'
    have hsum : (∑ k : Fin (nb * (2 * r)), (c' k : ℂ) * ζ ^ (k : ℕ)) =
        ∑ i : Fin nb, (c i : ℂ) * β i := by
      rw [← Fintype.sum_equiv finProdFinEquiv
        (fun x : Fin nb × Fin (2 * r) => (c' (finProdFinEquiv x) : ℂ) *
          ζ ^ (finProdFinEquiv x : ℕ)) _ fun _ => rfl, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h₁ : ((finProdFinEquiv (i, j) : Fin (nb * (2 * r))) : ℕ) / (2 * r) = i := by
        rw [finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt j.isLt, zero_add]
      have hv : ((finProdFinEquiv (i, j) : Fin (nb * (2 * r))) : ℕ) = j + 2 * r * i :=
        finProdFinEquiv_apply_val (i, j)
      have h₂ : c' (finProdFinEquiv (i, j)) = c i * q i j := by
        have e₁ : (⟨((finProdFinEquiv (i, j) : Fin (nb * (2 * r))) : ℕ) / (2 * r), hdiv _⟩ :
            Fin nb) = i := Fin.ext h₁
        have e₂ : Q ((finProdFinEquiv (i, j) : Fin (nb * (2 * r))) : ℕ) = q i j := by
          rw [hv]
          exact hQ i j
        rw [hc']
        simp only
        rw [e₁, e₂]
      rw [h₂, hv, pow_add, pow_mul, hζ1, one_pow, mul_one]
      push_cast
      ring
    rw [← hsum] at hnorm
    have hreal := abs_one_sub_sum_cos_le hr c' N E e g hnorm
    change decode r (nb * (2 * r)) e₀ cp cn
      (expandList (2 * r) (nb * (2 * r)) a d s (coordList c)) N E e = g
    refine decode_eq_of_list hr (fun t ht => (hc t ht).2.2) _ (fun k => (c' k : ℝ))
      (fun k => ?_) (fun k => ?_) N E e g hreal
    · rw [coordDen_expandList _ _ _ _ k.isLt]
      have h₁ : coordDen (coordList c) ((k : ℕ) / (2 * r)) = (c ⟨(k : ℕ) / (2 * r), hdiv k⟩).den :=
        coordDen_coordList c ⟨(k : ℕ) / (2 * r), hdiv k⟩
      rw [h₁]
      exact Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
    · have h₁ : coordDen (coordList c) ((k : ℕ) / (2 * r)) = (c ⟨(k : ℕ) / (2 * r), hdiv k⟩).den :=
        coordDen_coordList c ⟨(k : ℕ) / (2 * r), hdiv k⟩
      have h₂ : coordNum (coordList c) ((k : ℕ) / (2 * r)) =
          (c ⟨(k : ℕ) / (2 * r), hdiv k⟩).num.natAbs :=
        coordNum_coordList c ⟨(k : ℕ) / (2 * r), hdiv k⟩
      have h₃ : coordNeg (coordList c) ((k : ℕ) / (2 * r)) =
          decide ((c ⟨(k : ℕ) / (2 * r), hdiv k⟩).num < 0) :=
        coordNeg_coordList c ⟨(k : ℕ) / (2 * r), hdiv k⟩
      rw [coordDen_expandList _ _ _ _ k.isLt, coordNum_expandList _ _ _ _ k.isLt,
        coordNeg_expandList _ _ _ _ k.isLt, h₁, h₂, h₃]
      exact ratCast_mul_eq_ite _ _

end JonesCounting
