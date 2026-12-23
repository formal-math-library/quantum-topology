/-
The functions near a node that joins two covers.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodePolynomial

/-!
# The node between two covers

Near a node that joins two covers of degrees `p` and `q`, a map to the sphere is a function
`P z + Q w + c` on a curve `z w = b`, where `P` and `Q` are monic polynomials of degrees `p` and
`q` without constant terms.  The branch points are the values at the critical points, for `b = 0`
also the value at the node, twice.  Their power sums are continuous in the coefficients.  They are
all zero for `z ^ p` and `w ^ q` with `b = c = 0` only.

## Main definitions

* `GromovWitten.nodeCritical`: the critical points.
* `GromovWitten.nodeBranch`: the branch divisor.

## Main results

* `GromovWitten.card_nodeBranch`: there are `p + q` branch points.
* `GromovWitten.continuous_powerSum_nodeBranch`: continuity.
* `GromovWitten.nodeBranch_scaleRoots`: homogeneity.
* `GromovWitten.eq_zero_of_nodeBranch`: all branch points are zero for the powers only.
-/

open Polynomial Finset

noncomputable section

namespace GromovWitten

variable {P Q : ℂ[X]} {b c : ℂ}

/-- For `b = 0` the polynomial is a multiple of the derivative of `P`. -/
theorem nodePolynomial_zero (P Q : ℂ[X]) :
    nodePolynomial P Q 0 = X ^ (Q.natDegree + 1) * P.derivative := by
  rw [nodePolynomial, sum_eq_zero, sub_zero, pow_succ, mul_assoc]
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rw [zero_pow hj.ne', mul_zero, C_0, zero_mul]

/-- The **critical points** `(z, w)` of the function `P z + Q w` on the curve `z w = b`, with their
multiplicities.  For `b = 0` the curve has a node, which counts twice. -/
def nodeCritical (P Q : ℂ[X]) (b : ℂ) : Multiset (ℂ × ℂ) :=
  if b = 0 then (0, 0) ::ₘ (0, 0) ::ₘ
    (P.derivative.roots.map fun z => (z, 0)) + Q.derivative.roots.map fun w => (0, w)
  else (nodePolynomial P Q b).roots.map fun z => (z, b / z)

/-- The power sums of the roots for `b = 0`. -/
theorem powerSum_nodePolynomial_zero (hp : 0 < P.natDegree) {k : ℕ} (hk : 0 < k) :
    powerSum k (nodePolynomial P Q 0).roots = powerSum k P.derivative.roots := by
  have h0 : X ^ (Q.natDegree + 1) * P.derivative ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) fun h => hp.ne' (derivative_eq_zero.1 h)
  rw [nodePolynomial_zero, roots_mul h0, map_add, roots_X_pow, Multiset.nsmul_singleton,
    powerSum_replicate, zero_pow hk.ne', mul_zero, zero_add]

variable (hP : P.Monic) (hp : 0 < P.natDegree) (hQ : Q.Monic) (hq : 0 < Q.natDegree)
include hP hp hQ hq

/-- The moments of the critical points. -/
theorem sum_nodeCritical (i j : ℕ) :
    ((nodeCritical P Q b).map fun x => x.1 ^ i * x.2 ^ j).sum =
      if j ≤ i then b ^ j * powerSum (i - j) (nodePolynomial P Q b).roots
      else b ^ i * powerSum (j - i) (nodePolynomial Q P b).roots := by
  unfold nodeCritical
  rcases eq_or_ne b 0 with rfl | hb
  · rw [if_pos rfl]
    simp only [Multiset.map_cons, Multiset.map_add, Multiset.map_map, Multiset.sum_cons,
      Multiset.sum_add, Function.comp_def]
    rcases Nat.eq_zero_or_pos i with rfl | hi <;> rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [if_pos le_rfl, powerSum_zero, IsAlgClosed.card_roots_eq_natDegree,
        natDegree_nodePolynomial hP hp]
      have h1 := IsAlgClosed.card_roots_eq_natDegree (p := P.derivative)
      have h2 := IsAlgClosed.card_roots_eq_natDegree (p := Q.derivative)
      rw [natDegree_derivative] at h1 h2
      simp only [pow_zero, mul_one, Multiset.map_const', Multiset.sum_replicate, h1, h2,
        nsmul_eq_mul]
      push_cast [Nat.cast_sub (Nat.succ_le_of_lt hp), Nat.cast_sub (Nat.succ_le_of_lt hq)]
      ring
    · rw [if_neg (by omega), pow_zero, one_mul, Nat.sub_zero, powerSum_nodePolynomial_zero hq hj]
      simp [zero_pow hj.ne', powerSum_apply]
    · rw [if_pos (Nat.zero_le _), pow_zero, one_mul, Nat.sub_zero,
        powerSum_nodePolynomial_zero hp hi]
      simp [zero_pow hi.ne', powerSum_apply]
    · simp [zero_pow hi.ne', zero_pow hj.ne']
  · rw [if_neg hb, Multiset.map_map]
    split_ifs with h
    · rw [powerSum_apply, ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
      have hz := ne_zero_of_mem_roots hQ hq hb hz
      simp only [Function.comp_def]
      rw [div_pow, pow_sub₀ _ hz h]
      field_simp
    · rw [roots_nodePolynomial_swap hP hp hQ hq hb, powerSum_apply, Multiset.map_map,
        ← Multiset.sum_map_mul_left]
      refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
      have hz := ne_zero_of_mem_roots hQ hq hb hz
      simp only [Function.comp_def]
      rw [div_pow, div_pow, pow_sub₀ _ hz (by omega), pow_sub₀ _ hb (by omega)]
      field_simp

omit hP hp hQ hq

/-- The **branch divisor** of the function `P z + Q w + c` on the curve `z w = b`. -/
def nodeBranch (P Q : ℂ[X]) (b c : ℂ) : Multiset ℂ :=
  (nodeCritical P Q b).map fun x => P.eval x.1 + Q.eval x.2 + c

/-- The degree of the branch divisor. -/
theorem card_nodeBranch (hP : P.Monic) (hp : 0 < P.natDegree) (hQ : Q.Monic)
    (hq : 0 < Q.natDegree) :
    Multiset.card (nodeBranch P Q b c) = P.natDegree + Q.natDegree := by
  have h := sum_nodeCritical (b := b) hP hp hQ hq 0 0
  rw [if_pos le_rfl, powerSum_zero, IsAlgClosed.card_roots_eq_natDegree,
    natDegree_nodePolynomial hP hp] at h
  rw [nodeBranch, Multiset.card_map]
  exact_mod_cast (by simpa using h :
    (Multiset.card (nodeCritical P Q b) : ℂ) = P.natDegree + Q.natDegree)

/-- The derivative when the roots are multiplied. -/
theorem eval_X_mul_derivative_scaleRoots (hp : 0 < P.natDegree) (s z : ℂ) :
    (X * (P.scaleRoots s).derivative).eval (s * z) =
      s ^ P.natDegree * (X * P.derivative).eval z := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hp
  rw [eval_mul, derivative_scaleRoots, scaleRoots_eval_mul, natDegree_derivative, hk, eval_mul,
    eval_X, eval_X, Nat.add_sub_cancel]
  ring

/-- The critical points when both coordinates are multiplied. -/
theorem nodeCritical_scaleRoots (hP : P.Monic) (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) (h : s ^ P.natDegree = s' ^ Q.natDegree) :
    nodeCritical (P.scaleRoots s) (Q.scaleRoots s') (s * s' * b) =
      (nodeCritical P Q b).map fun x => (s * x.1, s' * x.2) := by
  unfold nodeCritical
  rcases eq_or_ne b 0 with rfl | hb
  · simp [derivative_scaleRoots, roots_scaleRoots _ hs.isUnit, roots_scaleRoots _ hs'.isUnit]
  · rw [if_neg hb, if_neg (mul_ne_zero (mul_ne_zero hs hs') hb)]
    have key : nodePolynomial (P.scaleRoots s) (Q.scaleRoots s') (s * s' * b) =
        (nodePolynomial P Q b).scaleRoots s := by
      refine eq_of_infinite_eval_eq _ _
        ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun z (hz : z ≠ 0) => ?_)
      obtain ⟨z, rfl⟩ : ∃ y, s * y = z := ⟨z / s, mul_div_cancel₀ z hs⟩
      have hz := right_ne_zero_of_mul hz
      rw [Set.mem_ofPred_eq, scaleRoots_eval_mul, eval_nodePolynomial (mul_ne_zero hs hz),
        eval_nodePolynomial hz, natDegree_nodePolynomial hP hp, natDegree_scaleRoots, mul_assoc s,
        mul_div_mul_left _ _ hs, mul_div_assoc, eval_X_mul_derivative_scaleRoots hp,
        eval_X_mul_derivative_scaleRoots hq, ← h]
      ring
    rw [key, roots_scaleRoots _ hs.isUnit, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z hz => Prod.ext rfl ?_
    simp only [Function.comp_def]
    field_simp

/-- **Homogeneity** of the branch divisor. -/
theorem nodeBranch_scaleRoots (hP : P.Monic) (hp : 0 < P.natDegree) (hq : 0 < Q.natDegree)
    {s s' : ℂ} (hs : s ≠ 0) (hs' : s' ≠ 0) (h : s ^ P.natDegree = s' ^ Q.natDegree) :
    nodeBranch (P.scaleRoots s) (Q.scaleRoots s') (s * s' * b) (s ^ P.natDegree * c) =
      (nodeBranch P Q b c).map (s ^ P.natDegree * ·) := by
  rw [nodeBranch, nodeCritical_scaleRoots hP hp hq hs hs' h, nodeBranch, Multiset.map_map,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_def, scaleRoots_eval_mul]
  rw [h]
  ring

/-- For the powers and `b = c = 0` all branch points are zero. -/
theorem nodeBranch_X_pow {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    nodeBranch (X ^ p) (X ^ q) 0 0 = .replicate (p + q) 0 := by
  refine Multiset.eq_replicate.2 ⟨?_, fun y hy => ?_⟩
  · rw [card_nodeBranch (monic_X_pow p) (by rwa [natDegree_X_pow]) (monic_X_pow q)
      (by rwa [natDegree_X_pow]), natDegree_X_pow, natDegree_X_pow]
  · have h : ∀ {p : ℕ}, 0 < p → ∀ z ∈ (X ^ p : ℂ[X]).derivative.roots, z ^ p = 0 :=
      fun {p} hp z hz => by
        have := Multiset.mem_map_of_mem (X ^ p : ℂ[X]).eval hz
        rw [← criticalValues, criticalValues_X_pow hp] at this
        simpa using Multiset.eq_of_mem_replicate this
    rw [nodeBranch, nodeCritical, if_pos rfl] at hy
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_map, Multiset.mem_add,
      Multiset.mem_cons, Multiset.mem_map, Function.comp_apply, eval_pow, eval_X, zero_pow hp.ne',
      zero_pow hq.ne', add_zero, zero_add] at hy
    rcases hy with (rfl | rfl | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    exacts [rfl, rfl, h hp z hz, h hq z hz]

/-- **Only for the powers** and `b = c = 0` are all branch points zero. -/
theorem eq_zero_of_nodeBranch (hP : P.Monic) (hp : 0 < P.natDegree) (hP0 : P.eval 0 = 0)
    (hQ : Q.Monic) (hq : 0 < Q.natDegree) (hQ0 : Q.eval 0 = 0)
    (h : ∀ y ∈ nodeBranch P Q b c, y = 0) :
    P = X ^ P.natDegree ∧ Q = X ^ Q.natDegree ∧ b = 0 ∧ c = 0 := by
  have h' : ∀ x ∈ nodeCritical P Q b, P.eval x.1 + Q.eval x.2 + c = 0 := fun x hx =>
    h _ (Multiset.mem_map_of_mem _ hx)
  unfold nodeCritical at h'
  by_cases hb : b = 0
  swap
  · rw [if_neg hb] at h'
    obtain ⟨z, hz, hne⟩ := exists_ne_zero_of_mem_roots hP hp hQ hq hb c
    exact absurd (h' _ (Multiset.mem_map_of_mem _ hz)) hne
  rw [if_pos hb] at h'
  have hc : c = 0 := by simpa [hP0, hQ0] using h' (0, 0) (by simp)
  refine ⟨eq_X_pow_of_eval_roots_derivative hP hP0 fun w hw => ?_,
    eq_X_pow_of_eval_roots_derivative hQ hQ0 fun w hw => ?_, hb, hc⟩
  · have := h' (w, 0) (Multiset.mem_add.2 (.inl (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem _ hw)))))
    simpa [hQ0, hc] using this
  · have := h' (0, w) (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hw)))
    simpa [hP0, hc] using this

/-- Sums of products of values of two polynomials in terms of the moments. -/
theorem sum_map_eval_mul_eval {A A' : ℂ[X]} {N N' : ℕ} (hA : A.natDegree ≤ N)
    (hA' : A'.natDegree ≤ N') (B : Multiset (ℂ × ℂ)) :
    (B.map fun y => A.eval y.1 * A'.eval y.2).sum = ∑ i ∈ range (N + 1), ∑ j ∈ range (N' + 1),
      A.coeff i * A'.coeff j * (B.map fun y => y.1 ^ i * y.2 ^ j).sum := by
  simp only [← Multiset.sum_map_mul_left, ← Multiset.sum_map_sum]
  refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hA), eval_eq_sum_range' (Nat.lt_succ_of_le hA'),
    sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

section

variable {T : Type*} [TopologicalSpace T] {P Q : T → ℂ[X]} {b c : T → ℂ} {p q : ℕ}

theorem continuous_coeff_nodePolynomial (hq : ∀ x, (Q x).natDegree = q)
    (hPc : ∀ j, Continuous fun x => (P x).coeff j) (hQc : ∀ j, Continuous fun x => (Q x).coeff j)
    (hb : Continuous b) (j : ℕ) :
    Continuous fun x => (nodePolynomial (P x) (Q x) (b x)).coeff j := by
  simp only [nodePolynomial, hq, coeff_sub, coeff_X_pow_mul', finsetSum_coeff, coeff_C_mul,
    coeff_X_pow, coeff_X_mul_derivative]
  refine Continuous.sub ?_ (continuous_finsetSum _ fun k _ =>
    (((hQc k).const_mul (k : ℂ)).mul (hb.pow k)).mul continuous_const)
  split_ifs
  · exact (hPc _).const_mul _
  · exact continuous_const

/-- **Continuity** of the power sums of the branch divisor. -/
theorem continuous_powerSum_nodeBranch (hp0 : 0 < p) (hq0 : 0 < q) (hP : ∀ x, (P x).Monic)
    (hQ : ∀ x, (Q x).Monic) (hp : ∀ x, (P x).natDegree = p) (hq : ∀ x, (Q x).natDegree = q)
    (hPc : ∀ j, Continuous fun x => (P x).coeff j) (hQc : ∀ j, Continuous fun x => (Q x).coeff j)
    (hb : Continuous b) (hc : Continuous c) (m : ℕ) :
    Continuous fun x => powerSum m (nodeBranch (P x) (Q x) (b x) (c x)) := by
  have hp' : ∀ x, 0 < (P x).natDegree := fun x => by rwa [hp]
  have hq' : ∀ x, 0 < (Q x).natDegree := fun x => by rwa [hq]
  have h1 : ∀ k, Continuous fun x => powerSum k (nodePolynomial (P x) (Q x) (b x)).roots := fun k =>
    continuous_powerSum_roots (d := p + q) (c := p) (Nat.cast_ne_zero.2 hp0.ne')
      (fun x => by rw [natDegree_nodePolynomial (hP x) (hp' x), hp, hq])
      (fun x => by rw [leadingCoeff, natDegree_nodePolynomial (hP x) (hp' x),
        coeff_nodePolynomial (hP x) (hp' x), hp]) (continuous_coeff_nodePolynomial hq hPc hQc hb) k
  have h2 : ∀ k, Continuous fun x => powerSum k (nodePolynomial (Q x) (P x) (b x)).roots := fun k =>
    continuous_powerSum_roots (d := q + p) (c := q) (Nat.cast_ne_zero.2 hq0.ne')
      (fun x => by rw [natDegree_nodePolynomial (hQ x) (hq' x), hp, hq])
      (fun x => by rw [leadingCoeff, natDegree_nodePolynomial (hQ x) (hq' x),
        coeff_nodePolynomial (hQ x) (hq' x), hq]) (continuous_coeff_nodePolynomial hp hQc hPc hb) k
  have h3 : ∀ i j, Continuous fun x =>
      ((nodeCritical (P x) (Q x) (b x)).map fun y => y.1 ^ i * y.2 ^ j).sum := fun i j => by
    refine Continuous.congr ?_ fun x =>
      (sum_nodeCritical (hP x) (hp' x) (hQ x) (hq' x) i j).symm
    split_ifs
    · exact (hb.pow j).mul (h1 _)
    · exact (hb.pow i).mul (h2 _)
  have h4 : ∀ j, Continuous fun x => (Q x + C (c x)).coeff j := fun j => by
    simp only [coeff_add, coeff_C]
    refine (hQc j).add ?_
    split_ifs
    · exact hc
    · exact continuous_const
  refine Continuous.congr (f := fun x => ∑ k ∈ range (m + 1),
    (∑ i ∈ range (k * p + 1), ∑ j ∈ range ((m - k) * q + 1), (P x ^ k).coeff i *
      ((Q x + C (c x)) ^ (m - k)).coeff j *
        ((nodeCritical (P x) (Q x) (b x)).map fun y => y.1 ^ i * y.2 ^ j).sum) * m.choose k)
    (continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((continuous_coeff_pow hPc k i).mul
        (continuous_coeff_pow h4 (m - k) j)).mul (h3 i j)).mul continuous_const) fun x => ?_
  have h5 : ∀ k ∈ range (m + 1), (∑ i ∈ range (k * p + 1), ∑ j ∈ range ((m - k) * q + 1),
      (P x ^ k).coeff i * ((Q x + C (c x)) ^ (m - k)).coeff j *
        ((nodeCritical (P x) (Q x) (b x)).map fun y => y.1 ^ i * y.2 ^ j).sum) * m.choose k =
      ((nodeCritical (P x) (Q x) (b x)).map fun y => (P x).eval y.1 ^ k *
        ((Q x).eval y.2 + c x) ^ (m - k) * m.choose k).sum := fun k _ => by
    rw [Multiset.sum_map_mul_right, ← sum_map_eval_mul_eval (natDegree_pow_le.trans_eq (by rw [hp]))
      (natDegree_pow_le.trans_eq (by rw [natDegree_add_C, hq]))]
    simp only [eval_pow, eval_add, eval_C]
  rw [sum_congr rfl h5, ← Multiset.sum_map_sum, nodeBranch, powerSum_apply, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun y _ => by
    rw [Function.comp_apply, add_assoc, add_pow])

end

end GromovWitten
