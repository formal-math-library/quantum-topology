/-
The critical points of a function near a node.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PointVertex

/-!
# Critical points near a node

Let `P` and `Q` be monic polynomials of positive degrees `p` and `q`.  For `b ≠ 0` the critical
points of the function `P z + Q w` on the curve `z w = b` are the roots `z` of a polynomial of
degree `p + q`.  Their coordinates `w` are the roots of the polynomial with `P` and `Q` exchanged.
The critical values are not all equal to one number.

## Main definitions

* `GromovWitten.nodePolynomial`: the polynomial.

## Main results

* `GromovWitten.roots_nodePolynomial_swap`: the other coordinates.
* `GromovWitten.exists_ne_zero_of_mem_roots`: not all critical values are zero.
-/

open Polynomial Finset

noncomputable section

namespace GromovWitten

variable {P Q : ℂ[X]} {b c : ℂ}

/-- The polynomial `z ^ q (z P' z - w Q' w)`, where `w = b / z` and `q` is the degree of `Q`. -/
def nodePolynomial (P Q : ℂ[X]) (b : ℂ) : ℂ[X] :=
  X ^ Q.natDegree * (X * P.derivative) - ∑ j ∈ range (Q.natDegree + 1),
    C ((X * Q.derivative).coeff j * b ^ j) * X ^ (Q.natDegree - j)

/-- Multiplication by `z` keeps the degree of a derivative below that of the polynomial. -/
theorem natDegree_X_mul_derivative_le (P : ℂ[X]) : (X * P.derivative).natDegree ≤ P.natDegree := by
  rcases Nat.eq_zero_or_pos P.natDegree with h | h
  · rw [derivative_eq_zero.2 h, mul_zero, natDegree_zero]
    exact Nat.zero_le _
  · exact natDegree_mul_le.trans (by rw [natDegree_X, natDegree_derivative]; omega)

theorem coeff_X_mul_derivative (P : ℂ[X]) (j : ℕ) : (X * P.derivative).coeff j = j * P.coeff j := by
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

/-- A polynomial in `b / z` times a power of `z`. -/
theorem sum_eval_div {q : ℕ} (hQ : Q.natDegree ≤ q) {z : ℂ} (hz : z ≠ 0) :
    (∑ j ∈ range (q + 1), C (Q.coeff j * b ^ j) * X ^ (q - j)).eval z =
      z ^ q * Q.eval (b / z) := by
  rw [eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hQ), mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, div_pow,
    pow_sub₀ _ hz (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  field_simp

/-- The values of the polynomial. -/
theorem eval_nodePolynomial {z : ℂ} (hz : z ≠ 0) : (nodePolynomial P Q b).eval z =
    z ^ Q.natDegree * ((X * P.derivative).eval z - (X * Q.derivative).eval (b / z)) := by
  rw [nodePolynomial, eval_sub, sum_eval_div (natDegree_X_mul_derivative_le Q) hz, eval_mul,
    eval_pow, eval_X, mul_sub]

/-- The leading coefficient. -/
theorem coeff_nodePolynomial (hP : P.Monic) (hp : 0 < P.natDegree) :
    (nodePolynomial P Q b).coeff (P.natDegree + Q.natDegree) = P.natDegree := by
  rw [nodePolynomial, coeff_sub, coeff_X_pow_mul, coeff_X_mul_derivative, hP.coeff_natDegree,
    finsetSum_coeff, sum_eq_zero, mul_one, sub_zero]
  intro j hj
  rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]

theorem natDegree_nodePolynomial (hP : P.Monic) (hp : 0 < P.natDegree) :
    (nodePolynomial P Q b).natDegree = P.natDegree + Q.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by
    rw [coeff_nodePolynomial hP hp]
    exact Nat.cast_ne_zero.2 hp.ne')
  refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_sum_le_of_forall_le _ _ fun j _ => ?_))
  · exact natDegree_mul_le.trans (by
      rw [natDegree_X_pow]
      have := natDegree_X_mul_derivative_le P
      omega)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- For `b ≠ 0` the roots are not zero. -/
theorem ne_zero_of_mem_roots (hQ : Q.Monic) (hq : 0 < Q.natDegree) (hb : b ≠ 0) {z : ℂ}
    (hz : z ∈ (nodePolynomial P Q b).roots) : z ≠ 0 := by
  rintro rfl
  have h := isRoot_of_mem_roots hz
  rw [IsRoot, nodePolynomial, eval_sub, eval_mul, eval_pow, eval_X, zero_pow hq.ne', zero_mul,
    zero_sub, neg_eq_zero, eval_finsetSum, sum_eq_single_of_mem _ (self_mem_range_succ _)
      fun j hj hj' => by rw [eval_mul, eval_pow, eval_X, zero_pow (by
        have := mem_range.1 hj; omega), mul_zero],
    coeff_X_mul_derivative, hQ.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, mul_one,
    eval_C] at h
  exact mul_ne_zero (Nat.cast_ne_zero.2 hq.ne') (pow_ne_zero _ hb) h

/-- **The two coordinates** of the critical points: the `w = b / z` are the roots of the polynomial
with `P` and `Q` exchanged. -/
theorem roots_nodePolynomial_swap (hP : P.Monic) (hp : 0 < P.natDegree) (hQ : Q.Monic)
    (hq : 0 < Q.natDegree) (hb : b ≠ 0) :
    (nodePolynomial Q P b).roots = (nodePolynomial P Q b).roots.map (b / ·) := by
  set R := nodePolynomial P Q b
  have hcard : Multiset.card R.roots = P.natDegree + Q.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_nodePolynomial hP hp)
  have hlead : R.leadingCoeff = P.natDegree := by
    rw [leadingCoeff, natDegree_nodePolynomial hP hp, coeff_nodePolynomial hP hp]
  have hsplit : ∀ z, R.eval z = P.natDegree * (R.roots.map fun a => z - a).prod := fun z => by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := R)), hlead]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  have key : ∀ B : Multiset ℂ, (∀ a ∈ B, a ≠ 0) → ∀ w : ℂ, w ≠ 0 →
      w ^ Multiset.card B * (B.map fun a => b / w - a).prod =
        (B.map fun a => -a).prod * (B.map fun a => w - b / a).prod := fun B => by
    induction B using Multiset.induction_on with
    | empty => simp
    | cons a B ih =>
      intro hB w hw
      have ha := hB a (Multiset.mem_cons_self a B)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      have h1 : w * (b / w - a) = -a * (w - b / a) := by field_simp; ring
      linear_combination (w ^ Multiset.card B * (B.map fun a => b / w - a).prod) * h1 +
        (-a * (w - b / a)) * ih (fun a ha => hB a (Multiset.mem_cons_of_mem ha)) w hw
  have hR0 : ∀ a ∈ R.roots, a ≠ 0 := fun a ha => ne_zero_of_mem_roots hQ hq hb ha
  have hc : -(P.natDegree / b ^ Q.natDegree * (R.roots.map fun a => -a).prod) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 hp.ne') (pow_ne_zero _ hb))
      (Multiset.prod_ne_zero fun h => by
        obtain ⟨a, ha, ha0⟩ := Multiset.mem_map.1 h
        exact hR0 a ha (neg_eq_zero.1 ha0)))
  rw [← roots_multiset_prod_X_sub_C (R.roots.map (b / ·)), ← roots_C_mul (Multiset.prod _) hc]
  refine congrArg roots (eq_of_infinite_eval_eq _ _
    ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun w (hw : w ≠ 0) => ?_))
  have h1 := hsplit (b / w)
  rw [eval_nodePolynomial (div_ne_zero hb hw), div_div_cancel₀ hb] at h1
  have h2 := key R.roots hR0 w hw
  rw [hcard, pow_add] at h2
  rw [Set.mem_ofPred_eq, eval_nodePolynomial hw, eval_C_mul, eval_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  have hbw : b ^ Q.natDegree / w ^ Q.natDegree ≠ 0 :=
    div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ hw)
  rw [div_pow, mul_comm, ← eq_div_iff hbw, div_div_eq_mul_div] at h1
  linear_combination -w ^ P.natDegree * h1 - P.natDegree / b ^ Q.natDegree * h2

/-! ### The critical values -/

/-- If all zeros of `z g' - q g` are zeros of the polynomial `g`, there are fewer of them, counted
with their multiplicities, than the degree of `g`. -/
theorem card_roots_lt {g : ℂ[X]} {q : ℂ} (hg0 : g.eval 0 ≠ 0) (hd : 0 < g.natDegree)
    (hR : X * g.derivative - C q * g ≠ 0)
    (h : ∀ w ∈ (X * g.derivative - C q * g).roots, g.eval w = 0) :
    Multiset.card (X * g.derivative - C q * g).roots < g.natDegree := by
  classical
  set R := X * g.derivative - C q * g with hRdef
  have hg : g ≠ 0 := fun h => hg0 (by rw [h, eval_zero])
  have hg' : g.derivative ≠ 0 := fun h => hd.ne' (derivative_eq_zero.1 h)
  have hcount : ∀ w, R.roots.count w ≤ g.roots.count w - 1 := fun w => by
    by_cases hw : w ∈ R.roots
    swap
    · rw [Multiset.count_eq_zero_of_notMem hw]
      exact Nat.zero_le _
    have hgw : g.IsRoot w := h w hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hg0 hgw
    have hpos := (rootMultiplicity_pos hg).2 hgw
    rw [count_roots, count_roots]
    by_contra! hlt
    have h1 := (le_rootMultiplicity_iff hR (a := w) (n := g.rootMultiplicity w)).1 (by omega)
    have h2 := dvd_add h1 ((pow_rootMultiplicity_dvd g w).mul_left (C q))
    rw [hRdef, sub_add_cancel] at h2
    have h3 : IsCoprime (X - C w) X := by
      have := isCoprime_X_sub_C_of_isUnit_sub (a := w) (b := 0) (by simpa using hw0)
      rwa [C_0, sub_zero] at this
    have h4 := (le_rootMultiplicity_iff hg').2 (h3.pow_left.dvd_of_dvd_mul_left h2)
    rw [derivative_rootMultiplicity_of_root hgw] at h4
    omega
  have hsub : R.roots.toFinset ⊆ g.roots.toFinset := fun w hw => by
    rw [Multiset.mem_toFinset] at hw ⊢
    exact (mem_roots hg).2 (h w hw)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (natDegree_pos_iff_degree_pos.1 hd).ne'
  rw [← Multiset.toFinset_sum_count_eq, ← IsAlgClosed.card_roots_eq_natDegree (p := g),
    ← Multiset.toFinset_sum_count_eq g.roots]
  refine ((sum_le_sum fun w _ => hcount w).trans (sum_le_sum_of_subset hsub)).trans_lt
    (sum_lt_sum (fun w _ => Nat.sub_le _ _) ⟨z, Multiset.mem_toFinset.2 ((mem_roots hg).2 hz), ?_⟩)
  have := Multiset.one_le_count_iff_mem.2 ((mem_roots hg).2 hz)
  omega

/-- For `b ≠ 0` there is a critical point at which the function is not zero. -/
theorem exists_ne_zero_of_mem_roots (hP : P.Monic) (hp : 0 < P.natDegree) (hQ : Q.Monic)
    (hq : 0 < Q.natDegree) (hb : b ≠ 0) (c : ℂ) :
    ∃ z ∈ (nodePolynomial P Q b).roots, P.eval z + Q.eval (b / z) + c ≠ 0 := by
  by_contra! h
  -- the numerator of the function
  set S := ∑ j ∈ range (Q.natDegree + 1), C (Q.coeff j * b ^ j) * X ^ (Q.natDegree - j) with hS
  set g := X ^ Q.natDegree * (P + C c) + S
  have hgz : ∀ z : ℂ, z ≠ 0 → g.eval z = z ^ Q.natDegree * (P.eval z + Q.eval (b / z) + c) :=
    fun z hz => by
      rw [eval_add, hS, sum_eval_div le_rfl hz, eval_mul, eval_pow, eval_X, eval_add, eval_C]
      ring
  have hR : X * g.derivative - C (Q.natDegree : ℂ) * g = nodePolynomial P Q b := by
    have h1 : X * S.derivative - C (Q.natDegree : ℂ) * S = -∑ j ∈ range (Q.natDegree + 1),
        C ((X * Q.derivative).coeff j * b ^ j) * X ^ (Q.natDegree - j) := by
      rw [hS, derivative_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
      rw [hk, Nat.add_sub_cancel_left, coeff_X_mul_derivative, derivative_C_mul, derivative_X_pow]
      rcases k with _ | k
      · simp
        ring
      · simp only [Nat.add_sub_cancel, C_mul, map_natCast]
        push_cast
        ring
    have h2 : X * (X ^ Q.natDegree * (P + C c)).derivative - C (Q.natDegree : ℂ) *
        (X ^ Q.natDegree * (P + C c)) = X ^ Q.natDegree * (X * P.derivative) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq
      rw [hk, derivative_mul, derivative_X_pow, derivative_add, derivative_C, add_zero]
      simp only [Nat.add_sub_cancel, map_natCast]
      push_cast
      ring
    rw [derivative_add, nodePolynomial]
    linear_combination h1 + h2
  have hdR := natDegree_nodePolynomial (b := b) (Q := Q) hP hp
  have hd : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 => by
    rw [← hR, derivative_eq_zero.2 h0, mul_zero, zero_sub, natDegree_neg] at hdR
    have := (natDegree_C_mul_le (Q.natDegree : ℂ) g).trans_eq h0
    omega
  have hg0 : g.eval 0 ≠ 0 := by
    rw [eval_add, eval_mul, eval_pow, eval_X, zero_pow hq.ne', zero_mul, zero_add, hS,
      eval_finsetSum, sum_eq_single_of_mem _ (self_mem_range_succ _) fun j hj hj' => by
        rw [eval_mul, eval_pow, eval_X, zero_pow (by have := mem_range.1 hj; omega), mul_zero],
      hQ.coeff_natDegree, Nat.sub_self, pow_zero, mul_one, one_mul, eval_C]
    exact pow_ne_zero _ hb
  have hlt := card_roots_lt hg0 hd
    (by rw [hR]; exact fun h => by rw [h, natDegree_zero] at hdR; omega) fun w hw => by
      rw [hR] at hw
      rw [hgz w (ne_zero_of_mem_roots hQ hq hb hw), h w hw, mul_zero]
  rw [hR, IsAlgClosed.card_roots_eq_natDegree, hdR] at hlt
  refine absurd hlt (not_lt.2 ((natDegree_add_le _ _).trans (max_le ?_
    (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_))))
  · exact natDegree_mul_le.trans (by rw [natDegree_X_pow, natDegree_add_C]; omega)
  · omega

end GromovWitten
