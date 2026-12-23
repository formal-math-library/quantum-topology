import Canon.Lemmas.Hecke.Bead.Coeff
import Canon.Lemmas.Hecke.Bead.Path
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Lagrange

/-!
# The weights of bead configurations

The weight of a configuration is the product of the distances between the points `q ^ a` of its
beads, a positive number proportional to the quantum dimension of the alcove diagram. The ratio
of the weights before and after a move is a rational function of the phases, and the Lagrange
interpolation formula gives the two sums over the moves that the Markov trace needs.

## Main results

* `HeckeAlgebraB.Bead.sum_weight_move`: the weights after all moves add up to `dimension` times
  the weight.
* `HeckeAlgebraB.Bead.sum_weight_move_diag`: the same sum weighted by the diagonal coefficient of
  the crossing with the move that produced the configuration.
-/

namespace HeckeAlgebraB

namespace Bead

open Finset Polynomial

variable {l : ℕ} [NeZero l]

/-- The product of the squared distances between the phases of the beads. -/
noncomputable def distProd (B : Finset (ZMod l)) : ℝ :=
  ∏ x ∈ B, ∏ y ∈ B.erase x, ‖phase x - phase y‖

/-- The weight of a configuration. -/
noncomputable def weight (B : Finset (ZMod l)) : ℝ := Real.sqrt (distProd B)

/-- The factor of a bead in the ratio of the weights after and before a move. -/
noncomputable def ratio (c j : ZMod l) : ℂ :=
  (root l * phase c - phase j) / (phase c - phase j)

/-- The quantum integer `[k]`, the sum of the weights after the moves relative to the weight. -/
noncomputable def dimension (l k : ℕ) [NeZero l] : ℂ :=
  (half l ^ (k - 1))⁻¹ * ((root l ^ k - 1) / (root l - 1))

/-- The squared distances are positive. -/
theorem distProd_pos (B : Finset (ZMod l)) : 0 < distProd B :=
  prod_pos fun _ _ => prod_pos fun _ hy =>
    norm_pos_iff.2 (phase_sub_ne_zero (ne_of_mem_erase hy).symm)

/-- The weight is positive. -/
theorem weight_pos (B : Finset (ZMod l)) : 0 < weight B := Real.sqrt_pos.2 (distProd_pos B)

/-- Adding a bead. -/
theorem distProd_insert {S : Finset (ZMod l)} {a : ZMod l} (ha : a ∉ S) :
    distProd (insert a S) = distProd S * (∏ y ∈ S, ‖phase a - phase y‖) ^ 2 := by
  have h : ∀ x ∈ S, ∏ y ∈ (insert a S).erase x, ‖phase x - phase y‖ =
      ‖phase a - phase x‖ * ∏ y ∈ S.erase x, ‖phase x - phase y‖ := fun x hx => by
    rw [erase_insert_of_ne fun e : a = x => ha (e ▸ hx),
      prod_insert fun h => ha (mem_of_mem_erase h), norm_sub_rev]
  rw [distProd, prod_insert ha, erase_insert ha, prod_congr rfl h, prod_mul_distrib, distProd]
  ring

/-- The weight after adding a bead. -/
theorem weight_insert {S : Finset (ZMod l)} {a : ZMod l} (ha : a ∉ S) :
    weight (insert a S) = weight S * ∏ y ∈ S, ‖phase a - phase y‖ := by
  rw [weight, distProd_insert ha, Real.sqrt_mul (distProd_pos S).le,
    Real.sqrt_sq (prod_nonneg fun _ _ => norm_nonneg _), weight]

/-- The phase of a residue less one, as a phase times a sine. -/
theorem root_pow_sub_one (m : ℕ) :
    root l ^ m - 1 = half l ^ m * (2 * Complex.I * (Real.sin (Real.pi * m / l) : ℂ)) := by
  rw [← half_mul_half, mul_pow, Complex.ofReal_sin, Complex.sin, half, ← Complex.exp_nat_mul]
  set a : ℂ := (m : ℂ) * ((Real.pi : ℂ) * Complex.I / (l : ℂ))
  have h1 : -((Real.pi * m / l : ℝ) : ℂ) * Complex.I = -a := by
    simp only [a]
    push_cast
    ring
  have h2 : ((Real.pi * m / l : ℝ) : ℂ) * Complex.I = a := by
    simp only [a]
    push_cast
    ring
  rw [h1, h2, Complex.exp_neg]
  have he := Complex.exp_ne_zero a
  field_simp
  linear_combination (Complex.exp a ^ 2 - 1) * Complex.I_sq

/-- A residue is the power of the parameter with its representative as exponent. -/
theorem phase_eq_root_pow (a : ZMod l) : phase a = root l ^ a.val := by
  rw [phase, ZMod.toCircle_apply, root_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- The factor of a bead in the ratio of the weights is `exp (π i / l)` times its length. -/
theorem ratio_eq {c j : ZMod l} (h : c ≠ j) : ratio c j = half l * (‖ratio c j‖ : ℝ) := by
  set d := (c - j).val with hd
  have hd0 : d ≠ 0 := fun e => sub_ne_zero.2 h ((ZMod.val_eq_zero _).1 e)
  have hdl : d < l := ZMod.val_lt _
  have hlr : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hs : 0 < Real.sin (Real.pi * d / l) := by
    have h1 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd0
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hlr]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hdl) Real.pi_pos
  have hs' : 0 ≤ Real.sin (Real.pi * (d + 1 : ℕ) / l) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hlr]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_of_lt hdl) Real.pi_pos.le
  have hc : phase c = phase j * root l ^ d := by
    rw [hd, ← phase_eq_root_pow, ← phase_add, add_sub_cancel]
  have hval : ratio c j = half l *
      ((Real.sin (Real.pi * (d + 1 : ℕ) / l) / Real.sin (Real.pi * d / l) : ℝ) : ℂ) := by
    have e1 : root l * phase c - phase j = phase j * (root l ^ (d + 1) - 1) := by rw [hc]; ring
    have e2 : phase c - phase j = phase j * (root l ^ d - 1) := by rw [hc]; ring
    rw [ratio, e1, e2, mul_div_mul_left _ _ (phase_ne_zero j), root_pow_sub_one,
      root_pow_sub_one, Complex.ofReal_div, pow_succ]
    have := pow_ne_zero d (half_ne_zero (l := l))
    have : (Real.sin (Real.pi * d / l) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp
  have hn : ‖half l‖ = 1 := by
    rw [half, Complex.norm_exp]
    simp
  rw [hval, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hs' hs.le)]

variable {k : ℕ} {B : Finset (ZMod l)}

/-- The weight after a move. -/
theorem weight_move (hB : B.card = k) {c : ZMod l} (h : Movable B c) :
    (weight (move B c) : ℂ) =
      weight B * (half l ^ (k - 1))⁻¹ * ∏ j ∈ B.erase c, ratio c j := by
  have hS : c + 1 ∉ B.erase c := fun hm => h.2 (mem_of_mem_erase hm)
  have hd : ∀ j ∈ B.erase c, ‖ratio c j‖ * ‖phase c - phase j‖ = ‖phase (c + 1) - phase j‖ :=
    fun j hj => by
      rw [ratio, norm_div, phase_add_one,
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 (phase_sub_ne_zero (ne_of_mem_erase hj).symm))]
  have hw : weight (move B c) = weight B * ∏ j ∈ B.erase c, ‖ratio c j‖ := by
    conv_rhs => rw [← insert_erase h.1, weight_insert (notMem_erase c B), erase_insert
      (notMem_erase c B)]
    rw [move, weight_insert hS, mul_assoc, ← prod_mul_distrib]
    congr 1
    exact (prod_congr rfl fun j hj => by rw [mul_comm, hd j hj]).symm
  rw [prod_congr rfl fun j hj => ratio_eq (ne_of_mem_erase hj).symm, prod_mul_distrib, prod_const,
    card_erase_of_mem h.1, hB, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ half_ne_zero),
    hw, Complex.ofReal_mul, Complex.ofReal_prod]

/-- A bead that cannot move contributes nothing. -/
theorem prod_ratio_eq_zero {c : ZMod l} (hl : 2 ≤ l) (hc : c ∈ B) (h : ¬Movable B c) :
    ∏ j ∈ B.erase c, ratio c j = 0 := by
  have : Fact (1 < l) := ⟨hl⟩
  refine prod_eq_zero (i := c + 1) (mem_erase.2 ⟨by simp, not_not.1 fun h' => h ⟨hc, h'⟩⟩) ?_
  rw [ratio, phase_add_one, sub_self, zero_div]

/-- A sum over the moves is a sum over all beads, weighted by the products of the ratios. -/
theorem sum_movable (hl : 2 ≤ l) (hB : B.card = k) (F : ZMod l → ℂ) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) * F c =
      weight B * (half l ^ (k - 1))⁻¹ * ∑ c ∈ B, (∏ j ∈ B.erase c, ratio c j) * F c := by
  rw [← sum_subtype (B.filter (Movable B)) (fun c => by simp [Movable])
    (fun c => (weight (move B c) : ℂ) * F c), mul_sum]
  rw [sum_filter]
  refine sum_congr rfl fun c hc => ?_
  split
  · next h => rw [weight_move hB h]; ring
  · next h => rw [prod_ratio_eq_zero hl hc h, zero_mul, mul_zero]

/-- The phases are injective on a set of residues. -/
theorem injOn_phase : Set.InjOn (phase : ZMod l → ℂ) (B : Set (ZMod l)) :=
  phase_injective.injOn

/-- **The sum of the ratios**: the quantum integer of the number of beads. -/
theorem sum_prod_ratio (hl : 2 ≤ l) (hB : B.card = k) :
    ∑ c ∈ B, ∏ j ∈ B.erase c, ratio c j = (root l ^ k - 1) / (root l - 1) := by
  classical
  set P : ℂ[X] := ∏ j ∈ B, (C (root l) * X - C (phase j)) with hP
  let v : Option (ZMod l) → ℂ := fun o => o.elim 0 phase
  have hv : Set.InjOn v (insertNone B : Set (Option (ZMod l))) := by
    rintro (_ | a) - (_ | b) - hab
    · rfl
    · exact absurd hab.symm (phase_ne_zero b)
    · exact absurd hab (phase_ne_zero a)
    · exact congrArg some (phase_injective hab)
  have hlin : ∀ j : ZMod l, (C (root l) * X - C (phase j)).natDegree ≤ 1 := fun j =>
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).trans_le zero_le_one))
  have hdeg : P.natDegree ≤ k := by
    refine (natDegree_prod_le _ _).trans ?_
    rw [← hB, card_eq_sum_ones]
    exact sum_le_sum fun j _ => hlin j
  have hlead : P.coeff k = root l ^ k := by
    have h := coeff_prod_of_natDegree_le (s := B)
      (f := fun j => C (root l) * X - C (phase j)) 1 (fun j _ => hlin j)
    rw [mul_one, hB] at h
    rw [hP, h, prod_congr rfl (g := fun _ => root l), prod_const, hB]
    intro j _
    simp
  have hcard : #(insertNone B) = k + 1 := by rw [card_insertNone, hB]
  have hmain := Lagrange.coeff_eq_sum hv (P := P) (by
    rw [hcard]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg))
  rw [hcard, Nat.add_sub_cancel, hlead, sum_insertNone] at hmain
  have hnone : P.eval (v none) / ∏ j ∈ (insertNone B).erase none, (v none - v j) = 1 := by
    rw [show (insertNone B).erase none = B.map Function.Embedding.some by
      ext o; cases o <;> simp, prod_map]
    simp only [v, Option.elim, Function.Embedding.some_apply, hP, eval_prod, eval_sub, eval_mul,
      eval_C, eval_X, mul_zero]
    exact div_self (prod_ne_zero_iff.2 fun j _ => by simp [phase_ne_zero])
  have hsome : ∀ c ∈ B, P.eval (v (some c)) /
      ∏ j ∈ (insertNone B).erase (some c), (v (some c) - v j) =
        (root l - 1) * ∏ j ∈ B.erase c, ratio c j := by
    intro c hc
    rw [show (insertNone B).erase (some c) = insertNone (B.erase c) by
      ext o; cases o <;> simp, prod_insertNone]
    simp only [v, Option.elim, hP, eval_prod, eval_sub, eval_mul, eval_C, eval_X, sub_zero]
    rw [← mul_prod_erase B _ hc]
    simp only [ratio, prod_div_distrib]
    have := prod_ne_zero_iff.2 fun j (hj : j ∈ B.erase c) =>
      phase_sub_ne_zero (ne_of_mem_erase hj).symm
    have := phase_ne_zero c
    field_simp
  rw [hnone, sum_congr rfl hsome, ← mul_sum] at hmain
  rw [eq_div_iff (sub_ne_zero.2 (root_ne_one hl)), mul_comm]
  linear_combination -hmain

/-- **The sum weighted by the crossings** with the move into `a + 1`. -/
theorem sum_prod_ratio_diag (hB : B.card = k) {a : ZMod l} (ha : a + 1 ∈ B)
    (ha' : a ∉ B) :
    ∑ c ∈ B, (∏ j ∈ B.erase c, ratio c j) * diag a c = root l ^ k := by
  classical
  have hk : 1 ≤ k := hB ▸ card_pos.2 ⟨_, ha⟩
  set Q : ℂ[X] := ∏ j ∈ B.erase (a + 1), (C (root l) * X - C (phase j)) with hQ
  have hcard : #(B.erase (a + 1)) = k - 1 := by rw [card_erase_of_mem ha, hB]
  have hlin : ∀ j : ZMod l, (C (root l) * X - C (phase j)).natDegree ≤ 1 := fun j =>
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).trans_le zero_le_one))
  have hdeg : Q.natDegree ≤ k - 1 := by
    refine (natDegree_prod_le _ _).trans ?_
    rw [← hcard, card_eq_sum_ones]
    exact sum_le_sum fun j _ => hlin j
  have hlead : Q.coeff (k - 1) = root l ^ (k - 1) := by
    have h := coeff_prod_of_natDegree_le (s := B.erase (a + 1))
      (f := fun j => C (root l) * X - C (phase j)) 1 (fun j _ => hlin j)
    rw [mul_one, hcard] at h
    rw [hQ, h, prod_congr rfl (g := fun _ => root l), prod_const, hcard]
    intro j _
    simp
  have hmain := Lagrange.coeff_eq_sum (injOn_phase (B := B)) (P := Q) (by
    rw [hB]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_of_le_of_lt hdeg (by omega)))
  rw [hB, hlead] at hmain
  rw [show root l ^ k = root l * root l ^ (k - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hk], hmain, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hca : c ≠ a := fun e => ha' (e ▸ hc)
  have hden := prod_ne_zero_iff.2 fun j (hj : j ∈ B.erase c) =>
    phase_sub_ne_zero (ne_of_mem_erase hj).symm
  have hpa : root l * phase c - phase (a + 1) ≠ 0 := by
    rw [← phase_add_one]
    exact phase_sub_ne_zero fun e => hca (add_right_cancel e)
  have hswap : (root l * phase c - phase (a + 1)) * Q.eval (phase c) =
      (root l - 1) * phase c * ∏ j ∈ B.erase c, (root l * phase c - phase j) := by
    simp only [hQ, eval_prod, eval_sub, eval_mul, eval_C, eval_X]
    rw [mul_prod_erase B (fun j => root l * phase c - phase j) ha,
      ← mul_prod_erase B (fun j => root l * phase c - phase j) hc]
    ring
  simp only [ratio, prod_div_distrib, diag]
  rw [phase_add_one] at hswap hpa
  have hca' : phase c - phase a ≠ 0 := phase_sub_ne_zero hca
  field_simp
  linear_combination -hswap

/-- The weights after all moves add up to `dimension` times the weight. -/
theorem sum_weight_move (hl : 2 ≤ l) (hB : B.card = k) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) = dimension l k * weight B := by
  have h := sum_movable hl hB fun _ => 1
  simp only [mul_one] at h
  rw [h, sum_prod_ratio hl hB, dimension]
  ring

/-- The weights after all moves, weighted by the diagonal coefficient with the last move. -/
theorem sum_weight_move_diag (hl : 2 ≤ l) (hB : B.card = k) {a : ZMod l} (ha : a + 1 ∈ B)
    (ha' : a ∉ B) :
    ∑ c : {c // Movable B c}, (weight (move B c) : ℂ) * diag a c =
      (half l ^ (k - 1))⁻¹ * root l ^ k * weight B := by
  rw [sum_movable hl hB fun c => diag a c, sum_prod_ratio_diag hB ha ha']
  ring

end Bead

end HeckeAlgebraB
