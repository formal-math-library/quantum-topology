/-
The fusion matrices of the coloured vertex sum are the quantum Clebsch–Gordan coefficients.
-/
import Canon.Lemmas.ColoredJones.Tail.FusionStep
import Canon.Lemmas.Links3.Proofs.ColoredJones.CrossingMatrix
import Canon.Lemmas.Links3.QuantumSl2.ClebschGordan

/-!
# The fusion matrices and the quantum Clebsch–Gordan coefficients

In the coloured vertex sum two parallel strands of colours `n` and `1` are fused to one strand of
colour `n + 1` or `n - 1` by two matrices. They are the two blocks of the matrix of quantum
Clebsch–Gordan coefficients of `V_n ⊗ V_1`, after the vector `F ^ a v₀` of each module `V_m`
has been multiplied by `q ^ (a (m - a)) [m - a]!`. The basis vectors of `V_n` are the
`F ^ a v₀`. Both sides of the results carry a factor `[a]!`, as the coefficients are computed in the
basis `F ^ a v₀ / [a]!`.

## Main results

* `Published3.Links.FusionMatrix.fusionPlus_eq`, `Published3.Links.FusionMatrix.fusionMinus_eq`
-/

open Diagram.PD PowerSeries QuantumGroup QuantumSl2

namespace Published3.Links.FusionMatrix

variable {k : Type*} [Field k]

/-- The quantum integer `[1]`. -/
private theorem qInt_at_one (q : kˣ) : qInt q 1 = (1 : k) := by
  first
  | (simp; done)
  | simpa using qInt_add_one' q 0

/-- The quantum factorial `[1]!`. -/
private theorem qFactorial_at_one (q : kˣ) : qFactorial q 1 = (1 : k) := by
  have h : qFactorial q (0 + 1) = (1 : k) := by
    rw [qFactorial_succ]
    simp [qInt_at_one]
  exact h

/-- The matrix of `F` on `V_n ⊗ V_1`. -/
private def lower (q : kˣ) (n : ℕ) : Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) k :=
  (WeightModuleB.tensorObj (weylModule q n) (weylModule q 1)).F

/-- The entries of the matrix of `F` on `V_n ⊗ V_1`. -/
private theorem lower_apply (q : kˣ) (n : ℕ) (p p' : Fin (n + 1) × Fin 2) :
    lower q n p p' =
      (if (p.1 : ℕ) = p'.1 + 1 then qInt q ((p.1 : ℕ) : ℤ) else 0) *
          (if p.2 = p'.2 then 1 else 0) +
        (if p.1 = p'.1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) else 0) *
          (if (p.2 : ℕ) = p'.2 + 1 then 1 else 0) := by
  have h1 : (weylModule q n).Kinv p.1 p'.1 =
      if p.1 = p'.1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) else 0 := by
    refine (WeightModuleB.Kinv_apply (weylModule q n) p.1 p'.1).trans ?_
    have h : -(weylModule q n).wt p.1 = 2 * (p.1 : ℤ) - n := by
      change -((n : ℤ) - 2 * (p.1 : ℕ)) = _
      ring
    rw [h]
    rfl
  have h2 : ∀ (m : ℕ) (i j : Fin (m + 1)),
      (weylModule q m).F i j = if (i : ℕ) = j + 1 then qInt q ((i : ℕ) : ℤ) else 0 := by
    intro m i j
    by_cases h : (i : ℕ) = j + 1
    · rw [if_pos h]
      first
      | exact if_pos h
      | exact if_pos h.symm
      | (simp [weylModule, h]; done)
      | (refine (if_pos ?_).trans ?_ <;>
          first
          | exact h
          | exact h.symm
          | (simp [h]; done))
    · rw [if_neg h]
      first
      | exact if_neg h
      | exact if_neg (Ne.symm h)
      | (simp [weylModule, h]; done)
      | (simp [weylModule, h, Ne.symm h]; done)
  have h3 : lower q n p p' =
      (weylModule q n).F p.1 p'.1 * (if p.2 = p'.2 then 1 else 0) +
        (weylModule q n).Kinv p.1 p'.1 * (weylModule q 1).F p.2 p'.2 := by
    clear h1 h2
    first
    | rfl
    | exact add_comm ((weylModule q n).Kinv p.1 p'.1 * (weylModule q 1).F p.2 p'.2) _
    | (rw [mul_ite, mul_one, mul_zero]; rfl)
    | (rw [WeightModuleB.Kinv_apply]; rfl)
    | (rw [WeightModuleB.Kinv_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]; rfl)
    | (obtain ⟨i, j⟩ := p
       obtain ⟨i', j'⟩ := p'
       fin_cases j <;> fin_cases j' <;> rfl)
    | (simp [lower, WeightModuleB.tensorObj, Matrix.one_apply]; done)
    | (simp [lower, WeightModuleB.tensorObj, Matrix.one_apply, WeightModuleB.Kinv_apply]; done)
  have h4 : (weylModule q 1).F p.2 p'.2 = if (p.2 : ℕ) = p'.2 + 1 then 1 else 0 := by
    refine (h2 1 p.2 p'.2).trans ?_
    by_cases h : (p.2 : ℕ) = p'.2 + 1
    · have hp : (p.2 : ℕ) = 1 := by omega
      have hq : qInt q ((p.2 : ℕ) : ℤ) = (1 : k) := by
        rw [hp, Nat.cast_one, qInt_at_one]
      exact (if_pos h).trans (hq.trans (if_pos h).symm)
    · exact (if_neg h).trans (if_neg h).symm
  rw [h1, h2 n, h4] at h3
  exact h3

/-- The coordinates of `F x`, for a vector `x` of `V_n ⊗ V_1`. -/
private theorem lower_mulVec_apply (q : kˣ) (n : ℕ) (x : Fin (n + 1) × Fin 2 → k)
    (p : Fin (n + 1) × Fin 2) :
    (lower q n).mulVec x p =
      ∑ l : Fin (n + 1), (if (p.1 : ℕ) = l + 1 then qInt q ((p.1 : ℕ) : ℤ) else 0) * x (l, p.2) +
        (if p.2 = 1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) * x (p.1, 0) else 0) := by
  obtain ⟨i, j⟩ := p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [lower_apply, add_mul, Finset.sum_add_distrib, Fin.sum_univ_two]
  fin_cases j <;> simp

/-- The coordinates of the vector of `V_n ⊗ V_1` whose coordinates in the vectors
`F ^ a v₀ ⊗ w_b` are `x`. -/
private noncomputable def rescale (q : kˣ) {n : ℕ} (x : Fin (n + 1) × Fin 2 → k)
    (p : Fin (n + 1) × Fin 2) : k :=
  qFactorial q p.1 * x p

/-- The action of `F` in the vectors `F ^ a v₀ ⊗ w_b`. -/
private theorem lower_mulVec_rescale (q : kˣ) (n : ℕ) (x : Fin (n + 1) × Fin 2 → k)
    (p : Fin (n + 1) × Fin 2) :
    (lower q n).mulVec (rescale q x) p =
      qFactorial q p.1 *
        (∑ l : Fin (n + 1), (if (p.1 : ℕ) = l + 1 then 1 else 0) * x (l, p.2) +
          (if p.2 = 1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) * x (p.1, 0) else 0)) := by
  rw [lower_mulVec_apply, mul_add, Finset.mul_sum]
  simp only [rescale]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_
  · by_cases h : (p.1 : ℕ) = l + 1
    · rw [if_pos h, if_pos h, h, qFactorial_succ]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      ring
  · split_ifs <;> ring

/-- The vector `c v_b ⊗ w₀ + d v_{b-1} ⊗ w₁` of `V_n ⊗ V_1`, in the vectors `v_a = F ^ a v₀`. -/
private def weightVector (n b : ℕ) (c d : k) : Fin (n + 1) × Fin 2 → k :=
  fun p => if p.2 = 0 then (if (p.1 : ℕ) = b then c else 0) else if (p.1 : ℕ) + 1 = b then d else 0

/-- The first two vectors `F ^ a v₀` are basis vectors. -/
private theorem rescale_weightVector (q : kˣ) {n b : ℕ} (hb : b ≤ 1) (c d : k) :
    rescale q (weightVector n b c d) = weightVector n b c d := by
  funext p
  simp only [rescale, weightVector]
  by_cases h : (p.1 : ℕ) ≤ 1
  · have h' : qFactorial q (p.1 : ℕ) = (1 : k) := by
      rcases (by omega : (p.1 : ℕ) = 0 ∨ (p.1 : ℕ) = 1) with h0 | h0
      · rw [h0]
        simp
      · rw [h0]
        exact qFactorial_at_one q
    rw [h', one_mul]
  · rw [if_neg (show ¬(p.1 : ℕ) = b by omega), if_neg (show ¬(p.1 : ℕ) + 1 = b by omega),
      ite_self, mul_zero]

/-- The index shift of `F`. -/
private theorem sum_shift {n : ℕ} (i : Fin (n + 1)) (y : k) (e : ℕ) :
    ∑ x : Fin (n + 1), (if (i : ℕ) = x + 1 then (1 : k) else 0) *
      (if (x : ℕ) + 1 = e then y else 0) =
      if (i : ℕ) = e ∧ e ≠ 0 then y else 0 := by
  by_cases hi : (i : ℕ) = e ∧ e ≠ 0
  · obtain ⟨hi, he⟩ := hi
    have he' : e - 1 < n + 1 := by omega
    rw [Finset.sum_eq_single (⟨e - 1, he'⟩ : Fin (n + 1))]
    · have : e - 1 + 1 = e := by omega
      simp [hi, he, this]
    · intro x _ hx
      have : (x : ℕ) + 1 ≠ e := fun h' => hx (Fin.ext (by simp only; omega))
      simp [this]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg hi, Finset.sum_eq_zero]
    intro x _
    by_cases hx : (x : ℕ) + 1 = e
    · rw [if_neg (by omega), zero_mul]
    · rw [if_neg hx, mul_zero]

/-- The action of `F` on a weight vector of `V_n ⊗ V_1`. -/
private theorem lower_mulVec_weightVector (q : kˣ) (n b : ℕ) (c d : k) (h : b = 0 → d = 0) :
    (lower q n).mulVec (rescale q (weightVector n b c d)) =
      rescale q (weightVector n (b + 1) c (d + ((q ^ (2 * (b : ℤ) - n) : kˣ) : k) * c)) := by
  funext ⟨i, j⟩
  rw [lower_mulVec_rescale, rescale]
  refine congrArg (qFactorial q i * ·) ?_
  fin_cases j
  · simp only [weightVector]
    have := sum_shift i c (b + 1)
    simpa using this
  · have := sum_shift i d b
    simp only [weightVector]
    by_cases hib : (i : ℕ) = b
    · subst hib
      by_cases hi : (i : ℕ) = 0
      · simp_all
      · simp_all
    · simp_all

/-- The images of the first highest weight vector under the powers of `F`:
`F ^ a (v₀ ⊗ w₀) = v_a ⊗ w₀ + q ^ (a - 1 - n) [a] v_{a-1} ⊗ w₁`, for `v_a = F ^ a v₀`. -/
private theorem lower_pow_mulVec_top (q : kˣ) (n a : ℕ) :
    (lower q n ^ a).mulVec (clebschGordanVector q n 1 0) =
      rescale q (weightVector n a 1 (((q ^ ((a : ℤ) - 1 - n) : kˣ) : k) * qInt q a)) := by
  induction a with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, rescale_weightVector q (by omega)]
    funext ⟨i, j⟩
    rw [clebschGordanVector_one_zero, Pi.single_apply]
    fin_cases j
    · simp [weightVector]
    · simp [weightVector]
  | succ a ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, lower_mulVec_weightVector _ _ _ _ _ (by
      rintro rfl
      simp)]
    congr 2
    have h1 := qInt_add_one' q (a : ℤ)
    have h2 : ((q ^ ((a : ℤ) + 1 - 1 - n) : kˣ) : k) * ((q⁻¹ : kˣ) : k) =
        ((q ^ ((a : ℤ) - 1 - n) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_sub_one]
      congr 2
      ring
    have h3 : ((q ^ ((a : ℤ) + 1 - 1 - n) : kˣ) : k) * ((q ^ (a : ℤ) : kˣ) : k) =
        ((q ^ (2 * (a : ℤ) - n) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    push_cast [Nat.cast_succ] at *
    rw [h1]
    linear_combination (-qInt q (a : ℤ)) * h2 - h3

/-- The images of the second highest weight vector under the powers of `F`:
`F ^ a ([n] v₀ ⊗ w₁ - q⁻¹ v₁ ⊗ w₀) = q ^ a [n - a] v_a ⊗ w₁ - q⁻¹ v_{a+1} ⊗ w₀`, for
`v_a = F ^ a v₀`. -/
private theorem lower_pow_mulVec_bottom (q : kˣ) {n : ℕ} (hn : n ≠ 0) (a : ℕ) :
    (lower q n ^ a).mulVec (clebschGordanVector q n 1 1) =
      rescale q (weightVector n (a + 1) (-((q⁻¹ : kˣ) : k))
        (((q ^ (a : ℤ) : kˣ) : k) * qInt q (n - a))) := by
  induction a with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, rescale_weightVector q (by omega)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    funext ⟨i, j⟩
    rw [clebschGordanVector_one_one q hn, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
    fin_cases j
    · by_cases hi : i = 1
      · simp [weightVector, hi]
      · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext h)
        simp [weightVector, hi, this]
    · simp [weightVector]
  | succ a ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, lower_mulVec_weightVector _ _ _ _ _ (by simp)]
    congr 2
    have h1 := qInt_add_one q ((n : ℤ) - (a + 1))
    have h2 : ((q ^ (a : ℤ) : kˣ) : k) * (q : k) = ((q ^ ((a : ℤ) + 1) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add_one]
    have h3 : ((q ^ (a : ℤ) : kˣ) : k) * ((q ^ (-((n : ℤ) - (a + 1))) : kˣ) : k) =
        ((q ^ (2 * ((a : ℤ) + 1) - n) : kˣ) : k) * ((q⁻¹ : kˣ) : k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_sub_one]
      congr 2
      ring
    rw [show (n : ℤ) - (a + 1) + 1 = n - a by ring] at h1
    rw [h1]
    push_cast at *
    linear_combination (qInt q ((n : ℤ) - (a + 1))) * h2 + h3

/-- The matrix of `F` on `V_n ⊗ V_1` in the basis of the vectors `F ^ a v₀`. -/
private def vermaLower (q : kˣ) (n : ℕ) :
    Matrix (Fin (n + 1) × Fin 2) (Fin (n + 1) × Fin 2) k :=
  (WeightModuleB.tensorObj (vermaQuotient q n) (vermaQuotient q 1)).F

/-- The entries of the matrix of `F` in the basis of the vectors `F ^ a v₀`. -/
private theorem vermaLower_apply (q : kˣ) (n : ℕ) (p p' : Fin (n + 1) × Fin 2) :
    vermaLower q n p p' =
      (if (p.1 : ℕ) = p'.1 + 1 then 1 else 0) * (if p.2 = p'.2 then 1 else 0) +
        (if p.1 = p'.1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) else 0) *
          (if (p.2 : ℕ) = p'.2 + 1 then 1 else 0) := by
  have h1 : (vermaQuotient q n).Kinv p.1 p'.1 =
      if p.1 = p'.1 then ((q ^ (2 * (p.1 : ℤ) - n) : kˣ) : k) else 0 := by
    refine (WeightModuleB.Kinv_apply (vermaQuotient q n) p.1 p'.1).trans ?_
    have h : -(vermaQuotient q n).wt p.1 = 2 * (p.1 : ℤ) - n := by
      change -((n : ℤ) - 2 * (p.1 : ℕ)) = _
      ring
    rw [h]
    rfl
  have h2 : ∀ (m : ℕ) (i j : Fin (m + 1)),
      (vermaQuotient q m).F i j = if (i : ℕ) = (j : ℕ) + 1 then (1 : k) else 0 := by
    intro m i j
    first
    | rfl
    | exact (if_congr eq_comm rfl rfl :
        (if (j : ℕ) + 1 = (i : ℕ) then (1 : k) else 0) =
          if (i : ℕ) = (j : ℕ) + 1 then (1 : k) else 0)
    | simp [vermaQuotient]
  have h3 : vermaLower q n p p' =
      (vermaQuotient q n).F p.1 p'.1 * (if p.2 = p'.2 then (1 : k) else 0) +
        (vermaQuotient q n).Kinv p.1 p'.1 * (vermaQuotient q 1).F p.2 p'.2 := by
    first
    | rfl
    | exact add_comm _ _
    | simp [vermaLower, WeightModuleB.tensorObj, Matrix.one_apply]
  exact h3.trans (congrArg₂ (· + ·) (congrArg₂ (· * ·) (h2 n p.1 p'.1) rfl)
    (congrArg₂ (· * ·) h1 (h2 1 p.2 p'.2)))

/-- The change of basis commutes with `F`. -/
private theorem lower_mulVec_vermaLower (q : kˣ) (n : ℕ) (v : Fin (n + 1) × Fin 2 → k) :
    (lower q n).mulVec (fun x => qFactorial q (x.1 : ℕ) * v x) =
      fun x => qFactorial q (x.1 : ℕ) * (vermaLower q n).mulVec v x := by
  funext x
  change ∑ y : Fin (n + 1) × Fin 2, lower q n x y * (qFactorial q (y.1 : ℕ) * v y) =
    qFactorial q (x.1 : ℕ) * ∑ y : Fin (n + 1) × Fin 2, vermaLower q n x y * v y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have key : lower q n x y * qFactorial q (y.1 : ℕ) =
      qFactorial q (x.1 : ℕ) * vermaLower q n x y := by
    rw [lower_apply, vermaLower_apply]
    by_cases h : (x.1 : ℕ) = (y.1 : ℕ) + 1
    · have h' : ¬ x.1 = y.1 := fun e => by
        have := congrArg Fin.val e
        omega
      have h'' : (qFactorial q (x.1 : ℕ) : k) =
          qInt q ((x.1 : ℕ) : ℤ) * qFactorial q (y.1 : ℕ) := by
        rw [h, qFactorial_succ]
        all_goals (push_cast <;> ring)
      simp only [if_pos h, if_neg h', h'']
      ring
    · by_cases h' : x.1 = y.1
      · have e : (qFactorial q (x.1 : ℕ) : k) = qFactorial q (y.1 : ℕ) := by rw [h']
        simp only [if_neg h, if_pos h', e]
        ring
      · simp only [if_neg h, if_neg h']
        ring
  linear_combination v y * key

/-- The change of basis commutes with the powers of `F`. -/
private theorem lower_pow_mulVec_rescale (q : kˣ) (n a : ℕ) (v : Fin (n + 1) × Fin 2 → k) :
    (lower q n ^ a).mulVec (fun x => qFactorial q (x.1 : ℕ) * v x) =
      fun x => qFactorial q (x.1 : ℕ) * (vermaLower q n ^ a).mulVec v x := by
  induction a with
  | zero => simp only [pow_zero, Matrix.one_mulVec]
  | succ a ih =>
    rw [pow_succ' (lower q n), ← Matrix.mulVec_mulVec, ih,
      lower_mulVec_vermaLower q n ((vermaLower q n ^ a).mulVec v),
      pow_succ' (vermaLower q n), ← Matrix.mulVec_mulVec]

/-- The powers of `F` in the two bases, on a vector with the same coordinates in both. -/
private theorem vermaLower_pow_mulVec (q : kˣ) (n a : ℕ) {v : Fin (n + 1) × Fin 2 → k}
    (hv : (fun x => qFactorial q (x.1 : ℕ) * v x) = v) (i : Fin (n + 1)) (j : Fin 2) :
    qFactorial q (i : ℕ) * (vermaLower q n ^ a).mulVec v (i, j) =
      (lower q n ^ a).mulVec v (i, j) :=
  (congrFun (lower_pow_mulVec_rescale q n a v) (i, j)).symm.trans
    (congrArg (fun w => (lower q n ^ a).mulVec w (i, j)) hv)

/-- The first highest weight vector has the same coordinates in both bases. -/
private theorem rescale_clebschGordanVector_zero (q : kˣ) (n : ℕ) :
    (fun x : Fin (n + 1) × Fin 2 => qFactorial q (x.1 : ℕ) * clebschGordanVector q n 1 0 x) =
      clebschGordanVector q n 1 0 := by
  have h0 := lower_pow_mulVec_top q n 0
  rw [pow_zero, Matrix.one_mulVec] at h0
  have h1 := h0
  rw [rescale_weightVector q (by omega)] at h1
  funext ⟨i, j⟩
  exact (congrArg (fun t => qFactorial q (i : ℕ) * t) (congrFun h1 (i, j))).trans
    (congrFun h0 (i, j)).symm

/-- The second highest weight vector has the same coordinates in both bases. -/
private theorem rescale_clebschGordanVector_one (q : kˣ) {n : ℕ} (hn : n ≠ 0) :
    (fun x : Fin (n + 1) × Fin 2 => qFactorial q (x.1 : ℕ) * clebschGordanVector q n 1 1 x) =
      clebschGordanVector q n 1 1 := by
  have h0 := lower_pow_mulVec_bottom q hn 0
  rw [pow_zero, Matrix.one_mulVec] at h0
  have h1 := h0
  rw [rescale_weightVector q (by omega)] at h1
  funext ⟨i, j⟩
  exact (congrArg (fun t => qFactorial q (i : ℕ) * t) (congrFun h1 (i, j))).trans
    (congrFun h0 (i, j)).symm

/-- The columns of the first block. -/
private theorem clebschGordan_inl (q : kˣ) (n : ℕ) (i : Fin (n + 1)) (j : Fin 2)
    (a : Fin (n + 2)) :
    qFactorial q i * clebschGordan q n 1 0 (i, j) a = qFactorial q i *
      weightVector n a 1 (((q ^ ((a : ℤ) - 1 - n) : kˣ) : k) * qInt q a) (i, j) := by
  have h : clebschGordan q n 1 0 (i, j) a =
      (vermaLower q n ^ (a : ℕ)).mulVec (clebschGordanVector q n 1 0) (i, j) := rfl
  rw [h]
  refine Eq.trans ?_ (congrFun (lower_pow_mulVec_top q n a) (i, j))
  exact vermaLower_pow_mulVec q n a (rescale_clebschGordanVector_zero q n) i j

/-- The columns of the second block. -/
private theorem clebschGordan_inr (q : kˣ) (n : ℕ) (i : Fin (n + 1)) (j : Fin 2) (a : Fin n) :
    qFactorial q i * clebschGordan q n 1 1 (i, j) a =
      qFactorial q i * weightVector n (a + 1) (-((q⁻¹ : kˣ) : k))
        (((q ^ (a : ℤ) : kˣ) : k) * qInt q (n - a)) (i, j) := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact a.elim0
  have h : clebschGordan q n 1 1 (i, j) a =
      (vermaLower q n ^ (a : ℕ)).mulVec (clebschGordanVector q n 1 1) (i, j) := rfl
  rw [h]
  refine Eq.trans ?_ (congrFun (lower_pow_mulVec_bottom q hn a) (i, j))
  exact vermaLower_pow_mulVec q n a (rescale_clebschGordanVector_one q hn) i j

/-- **Fusing to the colour `n + 1`.** The fusion matrix is the block of the Clebsch–Gordan
coefficients of the summand `V_{n+1}` of `V_n ⊗ V_1`, after the vectors `F ^ a v₀` of `V_n` and of
`V_{n+1}` have been multiplied by `q ^ (a (m - a)) [m - a]!`, for `m = n` and `m = n + 1`, and up to
a constant. Both sides carry the factor `[a]!` of the change to the basis `F ^ a v₀ / [a]!`. -/
theorem fusionPlus_eq (η : kˣ) {A : kˣ} {φ : PowerSeries ℤ →+* k}
    (hφ : φ X = ((A ^ (-4 : ℤ) : kˣ) : k)) (n : ℕ) (a : Fin (n + 1)) (b : Fin 2) (M : Fin (n + 2)) :
    (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) *
        (qFactorial (A ^ 2) (n - a) * qFactorial (A ^ 2) a) * fusionPlus η A φ n a b M =
      (((A ^ 2) ^ (-((n : ℤ) + 1)) : kˣ) : k) * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) *
        ((((A ^ 2) ^ ((M : ℤ) * (n + 1 - M)) : kˣ) : k) * qFactorial (A ^ 2) (n + 1 - M) *
          (qFactorial (A ^ 2) a * clebschGordan (A ^ 2) n 1 0 (a, b) M)) := by
  have hA : ∀ m : ℤ, A ^ (-2 * m) = (A ^ 2) ^ (-m) := fun m => by
    rw [show -2 * m = 2 * -m by ring, zpow_mul]
    rfl
  suffices H : (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) * qFactorial (A ^ 2) (n - a) *
        fusionPlus η A φ n a b M =
      (((A ^ 2) ^ (-((n : ℤ) + 1)) : kˣ) : k) * (((A ^ 2 : kˣ) : k) - (((A ^ 2)⁻¹ : kˣ) : k)) *
        ((((A ^ 2) ^ ((M : ℤ) * (n + 1 - M)) : kˣ) : k) * qFactorial (A ^ 2) (n + 1 - M) *
          weightVector n M 1 ((((A ^ 2) ^ ((M : ℤ) - 1 - n) : kˣ) : k) * qInt (A ^ 2) M)
            (a, b)) by
    rw [clebschGordan_inl]
    linear_combination (qFactorial (A ^ 2) (a : ℕ)) * H
  rw [weightVector]
  by_cases h : (a : ℕ) + b = M
  swap
  · rw [fusionPlus, if_neg h]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [if_pos rfl, if_neg (by simpa using h)]
      ring
    · rw [if_neg one_ne_zero, if_neg (by simpa using h)]
      ring
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ a.2)
  have hr' : (n : ℤ) = a + r := by exact_mod_cast hr
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · have hM : (M : ℕ) = a := by simpa using h.symm
    rw [fusionPlus, if_pos h, if_pos (show ((0 : Fin 2) : ℕ) = 0 from rfl), if_pos rfl,
      if_pos hM.symm, hM,
      show n + 1 - (a : ℕ) = r + 1 by omega, show n - (a : ℕ) = r by omega, qFactorial_succ,
      CrossingMatrix.qBracket_eq_qInt hφ, hA]
    have hm : (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) *
        (((A ^ 2) ^ (-((r + 1 : ℕ) : ℤ)) : kˣ) : k) =
        (((A ^ 2) ^ (-((n : ℤ) + 1)) : kˣ) : k) *
          (((A ^ 2) ^ ((a : ℤ) * (n + 1 - a)) : kˣ) : k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2
      push_cast
      linear_combination hr'
    push_cast at hm ⊢
    linear_combination (qFactorial (A ^ 2) r * (((A : k) ^ 2) - (((A : k) ^ 2)⁻¹)) *
      qInt (A ^ 2) ((r : ℤ) + 1)) * hm
  · have hM : (M : ℕ) = a + 1 := h.symm
    rw [fusionPlus, if_pos h, if_neg (show ((1 : Fin 2) : ℕ) ≠ 0 from one_ne_zero),
      if_neg one_ne_zero, if_pos hM.symm, hM, show n + 1 - (a + 1 : ℕ) = r by omega,
      show n - (a : ℕ) = r by omega, CrossingMatrix.qBracket_eq_qInt hφ, monomialAt, zpow_zero,
      mul_one, hA, hA]
    have hm : (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) *
        ((((A ^ 2) ^ (-((n : ℤ) + 1 - (a + 1 : ℕ))) : kˣ) : k) *
          (((A ^ 2) ^ (-((a + 1 : ℕ) : ℤ)) : kˣ) : k)) =
        (((A ^ 2) ^ (-((n : ℤ) + 1)) : kˣ) : k) *
          ((((A ^ 2) ^ (((a + 1 : ℕ) : ℤ) * (n + 1 - (a + 1 : ℕ))) : kˣ) : k) *
            (((A ^ 2) ^ (((a + 1 : ℕ) : ℤ) - 1 - n) : kˣ) : k)) := by
      simp only [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    push_cast at hm ⊢
    linear_combination (qFactorial (A ^ 2) r * (((A : k) ^ 2) - (((A : k) ^ 2)⁻¹)) *
      qInt (A ^ 2) ((a : ℤ) + 1)) * hm

/-- **Fusing to the colour `n - 1`.** The fusion matrix is the block of the Clebsch–Gordan
coefficients of the summand `V_{n-1}` of `V_n ⊗ V_1`, after the vectors `F ^ a v₀` of `V_n` and of
`V_{n-1}` have been multiplied by `q ^ (a (m - a)) [m - a]!`, for `m = n` and `m = n - 1`. The
factor `[a]!` is there as the basis vectors of `V_n` are the `F ^ a v₀ / [a]!`. -/
theorem fusionMinus_eq (η A : kˣ) (n : ℕ) (a : Fin (n + 1)) (b : Fin 2) (M : Fin n) :
    (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) *
        (qFactorial (A ^ 2) (n - a) * qFactorial (A ^ 2) a) * fusionMinus η A n a b M =
      (((A ^ 2) ^ ((M : ℤ) * (n - 1 - M)) : kˣ) : k) * qFactorial (A ^ 2) (n - 1 - M) *
        (qFactorial (A ^ 2) a * clebschGordan (A ^ 2) n 1 1 (a, b) M) := by
  suffices H : (((A ^ 2) ^ ((a : ℤ) * (n - a)) : kˣ) : k) * qFactorial (A ^ 2) (n - a) *
        fusionMinus η A n a b M =
      (((A ^ 2) ^ ((M : ℤ) * (n - 1 - M)) : kˣ) : k) * qFactorial (A ^ 2) (n - 1 - M) *
        weightVector n (M + 1) (-(((A ^ 2)⁻¹ : kˣ) : k))
          ((((A ^ 2) ^ (M : ℤ) : kˣ) : k) * qInt (A ^ 2) (n - M)) (a, b) by
    rw [clebschGordan_inr]
    linear_combination (qFactorial (A ^ 2) (a : ℕ)) * H
  rw [weightVector]
  by_cases h : (a : ℕ) + b = M + 1
  swap
  · rw [fusionMinus, if_neg h]
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · rw [if_pos rfl, if_neg (by simpa using h)]
      ring
    · rw [if_neg one_ne_zero, if_neg (by simpa using h)]
      ring
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt M.2)
  have hr' : (n : ℤ) = M + 1 + r := by exact_mod_cast hr
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · have hM : (a : ℕ) = M + 1 := h
    rw [fusionMinus, if_pos h, if_pos (show ((0 : Fin 2) : ℕ) = 0 from rfl), if_pos rfl, if_pos hM,
      hM, show n - (M + 1 : ℕ) = r by omega, show n - 1 - (M : ℕ) = r by omega, monomialAt,
      zpow_zero, mul_one, show A ^ (-2 * ((n : ℤ) - M)) = (A ^ 2) ^ (-((n : ℤ) - M)) by
        rw [show -2 * ((n : ℤ) - M) = 2 * -((n : ℤ) - M) by ring, zpow_mul]; rfl]
    have hm : (((A ^ 2) ^ (((M + 1 : ℕ) : ℤ) * (n - (M + 1 : ℕ))) : kˣ) : k) *
        (((A ^ 2) ^ (-((n : ℤ) - M)) : kˣ) : k) =
        (((A ^ 2) ^ ((M : ℤ) * (n - 1 - M)) : kˣ) : k) * (((A ^ 2)⁻¹ : kˣ) : k) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_sub_one]
      congr 2
      push_cast
      ring
    linear_combination (-qFactorial (A ^ 2) r) * hm
  · have hM : (a : ℕ) = M := by simpa using h
    rw [fusionMinus, if_pos h, if_neg (show ((1 : Fin 2) : ℕ) ≠ 0 from one_ne_zero),
      if_neg one_ne_zero, if_pos (by rw [hM]), hM, show n - (M : ℕ) = r + 1 by omega,
      show n - 1 - (M : ℕ) = r by omega, qFactorial_succ, show (n : ℤ) - M = r + 1 by omega]
    have hm : (((A ^ 2) ^ ((M : ℤ) * (r + 1)) : kˣ) : k) =
        (((A ^ 2) ^ ((M : ℤ) * (n - 1 - M)) : kˣ) : k) * (((A ^ 2) ^ (M : ℤ) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      linear_combination (-(M : ℤ)) * hr'
    linear_combination (qFactorial (A ^ 2) r * qInt (A ^ 2) ((r : ℤ) + 1)) * hm

end Published3.Links.FusionMatrix
