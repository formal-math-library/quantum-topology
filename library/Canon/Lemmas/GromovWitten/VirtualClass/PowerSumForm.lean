/-
The divisors near a fixed divisor by their power sums.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BinaryForm
import Canon.Lemmas.GromovWitten.VirtualClass.FormChart
import Canon.Lemmas.GromovWitten.VirtualClass.NewtonCoeff
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Divisors with given power sums

An effective divisor near `j [0] + (r - j) [∞]` consists of `j` points of the plane and of the
inverses of `r - j` such points.  The power sums of both are `r` numbers, on which the
multiplicative group acts with the weights `1, …, j` and `-1, …, -(r - j)`.  Conversely, any `r`
numbers belong to a divisor.

## Main definitions

* `GromovWitten.FormSpace.ofPowerSums`: the divisor with given power sums.

## Main results

* `GromovWitten.FormSpace.ofPowerSums_smul`: it moves with the weights.
* `GromovWitten.FormSpace.ofPowerSums_powerSumVector`: the divisor with the power sums of given
  points consists of these points.
* `GromovWitten.FormSpace.exists_hasFDerivAt_productForm`: the derivative at the fixed divisor.
-/

open Polynomial
open Canon.Models.RiemannSphereOnePoint
open Finset.HasAntidiagonal (antidiagonal mem_antidiagonal)

noncomputable section

namespace GromovWitten.FormSpace

attribute [local instance] nonzeroFormAction

variable {m : ℕ} (j : Fin (m + 1 + 1))

/-- The coordinate that belongs to the coefficient of `z^e`. -/
def coordAt (e : ℕ) : (Fin (m + 1) → ℂ) →L[ℂ] ℂ :=
  ∑ i, if (j.succAbove i : ℕ) = e then ContinuousLinearMap.proj i else 0

/-- The coordinates are those of the vector. -/
theorem coordAt_succAbove (i : Fin (m + 1)) (v : Fin (m + 1) → ℂ) :
    coordAt j (j.succAbove i) v = v i := by
  have h : coordAt j (j.succAbove i) = ContinuousLinearMap.proj i := by
    refine (Finset.sum_eq_single i (fun k _ hk => if_neg fun h => hk ?_)
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos rfl)
    exact Fin.succAbove_right_injective (Fin.ext h)
  rw [h]
  rfl

/-- The monic polynomial of degree `j` whose zeros have the power sums of positive weight. -/
def leftFactor (v : Fin (m + 1) → ℂ) : ℂ[X] :=
  ∑ l ∈ Finset.range (j + 1), C (newtonCoeff (fun l => coordAt j (j - l) v) l) * X ^ ((j : ℕ) - l)

/-- The polynomial with the constant term one, for which the inverses of the zeros have the power
sums of negative weight. -/
def rightFactor (v : Fin (m + 1) → ℂ) : ℂ[X] :=
  ∑ l ∈ Finset.range (m + 1 - j + 1), C (newtonCoeff (fun l => coordAt j (j + l) v) l) * X ^ l

/-- The coefficients of the first factor. -/
theorem coeff_leftFactor (v : Fin (m + 1) → ℂ) (a : ℕ) : (leftFactor j v).coeff a =
    if a ≤ j then newtonCoeff (fun l => coordAt j (j - l) v) (j - a) else 0 := by
  rw [leftFactor, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ((j : ℕ) - a)]
    · simp [Nat.sub_sub_self h]
    · intro l hl hla
      rw [if_neg, mul_zero]
      have := Finset.mem_range_succ_iff.1 hl
      omega
    · simp
  · refine Finset.sum_eq_zero fun l hl => ?_
    rw [if_neg (by omega), mul_zero]

/-- The coefficients of the second factor. -/
theorem coeff_rightFactor (v : Fin (m + 1) → ℂ) (b : ℕ) : (rightFactor j v).coeff b =
    if b ≤ m + 1 - j then newtonCoeff (fun l => coordAt j (j + l) v) b else 0 := by
  rw [rightFactor, finsetSum_coeff]
  simp [coeff_X_pow]

/-- The first factor is monic. -/
theorem natDegree_leftFactor (v : Fin (m + 1) → ℂ) :
    (leftFactor j v).natDegree = j ∧ (leftFactor j v).Monic := by
  have h : (leftFactor j v).natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.2 fun a ha => by
    rw [coeff_leftFactor, if_neg (by omega)]
  have h1 : (leftFactor j v).coeff j = 1 := by simp [coeff_leftFactor]
  have hm := monic_of_natDegree_le_of_coeff_eq_one _ h h1
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero h (h1 ▸ one_ne_zero), hm⟩

/-- The product has at most the degree of the divisors. -/
theorem natDegree_mul_le_of_factors (v : Fin (m + 1) → ℂ) :
    (leftFactor j v * rightFactor j v).natDegree ≤ m + 1 := by
  have h : (rightFactor j v).natDegree ≤ m + 1 - j :=
    natDegree_le_iff_coeff_eq_zero.2 fun a ha => by rw [coeff_rightFactor, if_neg (by omega)]
  have := natDegree_mul_le (p := leftFactor j v) (q := rightFactor j v)
  have := (natDegree_leftFactor j v).1
  omega

/-- The product is not zero. -/
theorem mul_ne_zero_of_factors (v : Fin (m + 1) → ℂ) : leftFactor j v * rightFactor j v ≠ 0 :=
  mul_ne_zero (natDegree_leftFactor j v).2.ne_zero fun h => one_ne_zero (α := ℂ) (by
    simpa [coeff_rightFactor] using congrArg (fun P : ℂ[X] => P.coeff 0) h)

/-- The coefficients of the factors are continuous. -/
theorem continuous_coeff_factors (a : ℕ) : Continuous (fun v => (leftFactor j v).coeff a) ∧
    Continuous fun v => (rightFactor j v).coeff a := by
  simp only [coeff_leftFactor, coeff_rightFactor]
  constructor <;> split_ifs
  all_goals first
    | exact continuous_const
    | exact continuous_newtonCoeff (fun l => (coordAt j _).continuous) _

/-- The product of the factors. -/
def productForm (v : Fin (m + 1) → ℂ) : NonzeroForm (m + 1) :=
  ⟨fun e => (leftFactor j v * rightFactor j v).coeff e, fun h =>
    mul_ne_zero_of_factors j v (Polynomial.ext fun e => by
      rcases lt_or_ge e (m + 1 + 1) with he | he
      · exact congrFun h ⟨e, he⟩
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_factors j v).trans_lt he))⟩

/-- The coefficients of the product. -/
theorem productForm_apply (v : Fin (m + 1) → ℂ) (e : Fin (m + 1 + 1)) :
    (productForm j v).1 e = (leftFactor j v * rightFactor j v).coeff e :=
  rfl

/-- The product is continuous. -/
theorem continuous_productForm : Continuous (productForm j) := by
  refine Continuous.subtype_mk (continuous_pi fun e => ?_) _
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun x _ => (continuous_coeff_factors j x.1).1.mul
    (continuous_coeff_factors j x.2).2

/-- The product has one term only for the vector zero. -/
theorem eq_zero_of_productForm {v : Fin (m + 1) → ℂ}
    (h : ∀ i, (productForm j v).1 (j.succAbove i) = 0) : v = 0 := by
  obtain ⟨hdeg, hmonic⟩ := natDegree_leftFactor j v
  have h1 : leftFactor j v * rightFactor j v =
      C ((leftFactor j v * rightFactor j v).coeff j) * X ^ (j : ℕ) := by
    ext e
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with he
    · rw [he, mul_one]
    · rw [mul_zero]
      rcases lt_or_ge e (m + 1 + 1) with he' | he'
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := ⟨e, he'⟩) (y := j)
          fun h' => he (congrArg Fin.val h')
        have h2 := h i
        rw [hi] at h2
        exact h2
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_factors j v).trans_lt he')
  obtain ⟨c, hc⟩ : ∃ c, (leftFactor j v * rightFactor j v).coeff j = c := ⟨_, rfl⟩
  rw [hc] at h1
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact mul_ne_zero_of_factors j v (by simpa using h1)
  have hP : leftFactor j v = X ^ (j : ℕ) := by
    obtain ⟨i, hi, hP⟩ := (dvd_prime_pow prime_X (j : ℕ)).1
      (((isUnit_C.2 hc0.isUnit).dvd_mul_left).1 (h1 ▸ dvd_mul_right _ _))
    have h2 := eq_of_monic_of_associated hmonic (monic_X_pow i) hP
    rw [h2, natDegree_X_pow] at hdeg
    rw [h2, hdeg]
  have hQ : rightFactor j v = C c := by
    rw [hP, mul_comm (C c)] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h1
  refine funext fun i => ?_
  rw [← coordAt_succAbove j i v]
  rcases lt_or_gt_of_ne (Fin.succAbove_ne j i) with hi | hi
  · have h2 := eq_zero_of_newtonCoeff (σ := fun l => coordAt j (j - l) v) (n := j)
      (m := j - j.succAbove i) (fun l hl hlj => ?_) (by omega) (by omega)
    · rwa [Nat.sub_sub_self hi.le] at h2
    · have h3 := congrArg (fun P : ℂ[X] => P.coeff (j - l)) hP
      simp only [coeff_leftFactor, coeff_X_pow] at h3
      rwa [if_pos (Nat.sub_le _ _), Nat.sub_sub_self hlj, if_neg (by omega)] at h3
  · have h2 := eq_zero_of_newtonCoeff (σ := fun l => coordAt j (j + l) v) (n := m + 1 - j)
      (m := j.succAbove i - j) (fun l hl hlj => ?_) (by omega) (by omega)
    · rwa [Nat.add_sub_cancel' hi.le] at h2
    · have h3 := congrArg (fun P : ℂ[X] => P.coeff l) hQ
      simp only [coeff_rightFactor, coeff_C] at h3
      rwa [if_pos hlj, if_neg hl.ne'] at h3

/-- The coordinates of a moved vector. -/
theorem coordAt_smul (t : ℂˣ) (v : Fin (m + 1) → ℂ) (e : ℕ) :
    coordAt j e (fun i => (t ^ chartWeight j i) • v i) =
      (t : ℂ) ^ ((j : ℤ) - e) * coordAt j e v := by
  have h : ∀ w : Fin (m + 1) → ℂ, coordAt j e w =
      ∑ i, if (j.succAbove i : ℕ) = e then w i else 0 := fun w => by
    rw [coordAt, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  rw [h, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with he
  · rw [chartWeight, he, Units.smul_def, Units.val_zpow_eq_zpow_val]
    rfl
  · rw [mul_zero]

/-- The factors move with the weights. -/
theorem smul_productForm (t : Unit → ℂˣ) (v : Fin (m + 1) → ℂ) :
    ((t, t () ^ (j : ℕ)) : (Unit → ℂˣ) × ℂˣ) • productForm j v =
      productForm j fun i => (t () ^ chartWeight j i) • v i := by
  have ht := (t ()).ne_zero
  have hl : ∀ a, (leftFactor j fun i => (t () ^ chartWeight j i) • v i).coeff a =
      (t () : ℂ) ^ ((j : ℤ) - a) * (leftFactor j v).coeff a := fun a => by
    rw [coeff_leftFactor, coeff_leftFactor]
    split_ifs with ha
    · rw [← Nat.cast_sub ha, zpow_natCast, ← newtonCoeff_pow_mul]
      refine newtonCoeff_congr fun l h1 h2 => ?_
      rw [coordAt_smul, Nat.cast_sub (h2.trans (Nat.sub_le _ _)), sub_sub_cancel, zpow_natCast]
    · rw [mul_zero]
  have hr : ∀ b, (rightFactor j fun i => (t () ^ chartWeight j i) • v i).coeff b =
      (t () : ℂ)⁻¹ ^ b * (rightFactor j v).coeff b := fun b => by
    rw [coeff_rightFactor, coeff_rightFactor]
    split_ifs with ha
    · rw [← newtonCoeff_pow_mul]
      refine newtonCoeff_congr fun l h1 h2 => ?_
      rw [coordAt_smul, Nat.cast_add, sub_add_cancel_left, zpow_neg, zpow_natCast, inv_pow]
    · rw [mul_zero]
  refine Subtype.ext (funext fun e => ?_)
  rw [NonzeroForm.smul_val, productForm_apply, productForm_apply, coeff_mul, coeff_mul,
    Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hl, hr, mul_mul_mul_comm]
  congr 1
  rw [← mem_antidiagonal.1 hx, zpow_sub₀ ht]
  push_cast
  rw [pow_add, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow, inv_pow, mul_assoc]

/-- The first factor for the vector zero. -/
theorem leftFactor_zero : leftFactor j 0 = X ^ (j : ℕ) := by
  ext a
  rw [coeff_leftFactor, coeff_X_pow]
  simp only [map_zero]
  split_ifs with h1 h2 h2
  · simp [h2]
  · exact newtonCoeff_fun_zero (by omega)
  · omega
  · rfl

/-- The second factor for the vector zero. -/
theorem rightFactor_zero : rightFactor j 0 = 1 := by
  ext b
  rw [coeff_rightFactor, coeff_one]
  simp only [map_zero]
  split_ifs with h1 h2 h2
  · simp [h2]
  · exact newtonCoeff_fun_zero (by omega)
  · omega
  · rfl

/-- The first factor for the power sums of given points. -/
theorem leftFactor_eq_prod {v : Fin (m + 1) → ℂ} {B : Multiset ℂ} (hB : Multiset.card B = j)
    (h : ∀ l : ℕ, 0 < l → l ≤ j → coordAt j (j - l) v = powerSum l B) :
    leftFactor j v = (B.map fun b => X - C b).prod := by
  rw [prod_X_sub_C_eq_sum_rootCoeff, hB, leftFactor]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [newtonCoeff_congr fun k h1 h2 => h k h1 (h2.trans (Finset.mem_range_succ_iff.1 hl)),
    newtonCoeff_powerSum]

/-- The second factor for the power sums of given points. -/
theorem rightFactor_eq_prod {v : Fin (m + 1) → ℂ} {B : Multiset ℂ}
    (hB : Multiset.card B = m + 1 - j)
    (h : ∀ l, 0 < l → l ≤ m + 1 - j → coordAt j (j + l) v = powerSum l B) :
    rightFactor j v = (B.map fun b => 1 - C b * X).prod := by
  rw [prod_one_sub_C_mul_X, hB, rightFactor]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [newtonCoeff_congr fun k h1 h2 => h k h1 (h2.trans (Finset.mem_range_succ_iff.1 hl)),
    newtonCoeff_powerSum]

/-- The polynomial with the inverses of given points as zeros. -/
theorem exists_prod_eq_rootPolynomial (B : Multiset ℂ) : ∃ c : ℂ, c ≠ 0 ∧
    (B.map fun b => 1 - C b * X).prod = C c * rootPolynomial (B.map fun b : ℂ => sphereInv b) := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons b B ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ : ∃ c' : ℂ, c' ≠ 0 ∧
        (1 - C b * X : ℂ[X]) = C c' * rootFactor (sphereInv b) := by
      rcases eq_or_ne b 0 with rfl | hb
      · exact ⟨1, one_ne_zero, by simp⟩
      · refine ⟨-b, neg_ne_zero.2 hb, ?_⟩
        rw [sphereInv_coe_of_ne hb, rootFactor_coe, mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hb]
        simp
        ring
    refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, h, h', Multiset.map_cons, rootPolynomial_cons, C_mul]
    ring

/-- The derivatives of the coefficients of the factors. -/
theorem exists_hasFDerivAt_coeff_factors : ∃ dl dr : ℕ → (Fin (m + 1) → ℂ) →L[ℂ] ℂ,
    (∀ a, HasFDerivAt (fun v => (leftFactor j v).coeff a) (dl a) 0) ∧
    (∀ b, HasFDerivAt (fun v => (rightFactor j v).coeff b) (dr b) 0) ∧
    (∀ a, dl a = if a ≤ j then -((j - a : ℕ) : ℂ)⁻¹ • coordAt j a else 0) ∧
    ∀ b, dr b = if b ≤ m + 1 - j then -(b : ℂ)⁻¹ • coordAt j (j + b) else 0 := by
  refine ⟨_, _, fun a => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl⟩
  · simp only [coeff_leftFactor]
    split_ifs with h
    · refine (hasFDerivAt_newtonCoeff (fun l => coordAt j (j - l)) _).congr_fderiv ?_
      rw [Nat.sub_sub_self h]
    · exact hasFDerivAt_const _ _
  · simp only [coeff_rightFactor]
    split_ifs with h
    · exact hasFDerivAt_newtonCoeff (fun l => coordAt j (j + l)) _
    · exact hasFDerivAt_const _ _

/-- The derivative of a coefficient of the product. -/
theorem exists_hasFDerivAt_productForm (i : Fin (m + 1)) : ∃ c : ℂ, c ≠ 0 ∧
    HasFDerivAt (fun v : Fin (m + 1) → ℂ => (productForm j v).1 (j.succAbove i))
      (c • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) => ℂ) i) 0 := by
  have hi : coordAt j (j.succAbove i) = ContinuousLinearMap.proj i :=
    ContinuousLinearMap.ext (coordAt_succAbove j i)
  obtain ⟨dl, dr, hdl, hdr, h1, h2⟩ := exists_hasFDerivAt_coeff_factors j
  have h := HasFDerivAt.fun_sum (u := antidiagonal (j.succAbove i : ℕ)) fun x _ =>
    (hdl x.1).mul (hdr x.2)
  simp only [productForm_apply, coeff_mul]
  rw [leftFactor_zero, rightFactor_zero] at h
  simp only [coeff_X_pow, coeff_one] at h
  have h0 : ∀ (p q : Prop) [Decidable p] [Decidable q] (f g : (Fin (m + 1) → ℂ) →L[ℂ] ℂ),
      (if p then (1 : ℂ) else 0) • f + (if q then (1 : ℂ) else 0) • g =
        (if p then f else 0) + if q then g else 0 := fun p q _ _ f g => by
    ext w
    split_ifs <;> simp
  simp only [h0] at h
  rcases lt_or_gt_of_ne (Fin.succAbove_ne j i) with hij | hij
  · refine ⟨-((j - j.succAbove i : ℕ) : ℂ)⁻¹, neg_ne_zero.2 (inv_ne_zero (Nat.cast_ne_zero.2
      (by omega))), h.congr_fderiv ?_⟩
    refine (Finset.sum_eq_single ((j.succAbove i : ℕ), 0) (fun x hx hx' => ?_) fun h' =>
      absurd (mem_antidiagonal.2 (add_zero _)) h').trans ?_
    · have h1 := mem_antidiagonal.1 hx
      rw [if_neg (by omega), if_neg fun h2 => hx' (Prod.ext (by omega) h2), add_zero]
    · dsimp only
      rw [if_neg (by omega), if_pos rfl, zero_add, h1, if_pos (by omega), hi]
  · refine ⟨-((j.succAbove i - j : ℕ) : ℂ)⁻¹, neg_ne_zero.2 (inv_ne_zero (Nat.cast_ne_zero.2
      (by omega))), h.congr_fderiv ?_⟩
    refine (Finset.sum_eq_single ((j : ℕ), j.succAbove i - (j : ℕ)) (fun x hx hx' => ?_) fun h' =>
      absurd (mem_antidiagonal.2 (by omega)) h').trans ?_
    · have h3 := mem_antidiagonal.1 hx
      rw [if_neg fun h2 => hx' (Prod.ext h2 (by omega)), zero_add]
      split_ifs
      · rw [h1, if_neg (by omega)]
      · rfl
    · dsimp only
      rw [if_pos rfl, if_neg (by omega), add_zero, h2, if_pos (by omega),
        Nat.add_sub_cancel' hij.le, hi]

/-- The divisor with given power sums: those of positive weight belong to `j` points of the plane,
the others to the inverses of the remaining points. -/
def ofPowerSums : C(WeightVector (chartWeight j), FormSpace (m + 1)) :=
  mk.comp ⟨productForm j, continuous_productForm j⟩

/-- The divisors move with the weights. -/
theorem ofPowerSums_smul (t : Unit → ℂˣ) (v : WeightVector (chartWeight j)) :
    ofPowerSums j (t • v) = t • ofPowerSums j v :=
  (congrArg mk (smul_productForm j t v)).symm.trans (smul_mk _ _).symm

/-- The product for the vector zero has one term. -/
theorem productForm_zero (i : Fin (m + 1)) : (productForm j 0).1 (j.succAbove i) = 0 := by
  rw [productForm_apply, leftFactor_zero, rightFactor_zero, mul_one, coeff_X_pow,
    if_neg fun h => Fin.succAbove_ne j i (Fin.ext h)]

/-- The fixed divisor has the power sums zero. -/
theorem ofPowerSums_eq_point_iff {v : WeightVector (chartWeight j)} :
    ofPowerSums j v = point j ↔ v = 0 := by
  refine (mk_eq_point_iff j).trans ⟨fun h => eq_zero_of_productForm j fun i =>
    h _ (Fin.succAbove_ne j i), ?_⟩
  rintro rfl i hi
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  exact productForm_zero j i

/-- The power sums of `j` points of the plane and of the inverses of the remaining points. -/
def powerSumVector (B B' : Multiset ℂ) : Fin (m + 1) → ℂ := fun i =>
  if j.succAbove i < j then powerSum (j - j.succAbove i) B else powerSum (j.succAbove i - j) B'

/-- The coordinates are the power sums. -/
theorem coordAt_powerSumVector (B B' : Multiset ℂ) {e : ℕ} (he : e ≤ m + 1) (hej : e ≠ j) :
    coordAt j e (powerSumVector j B B') =
      if e < j then powerSum (j - e) B else powerSum (e - j) B' := by
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := ⟨e, by omega⟩) (y := j)
    fun h => hej (congrArg Fin.val h)
  obtain rfl : (j.succAbove i : ℕ) = e := congrArg Fin.val hi
  exact coordAt_succAbove j i _

/-- **The divisor with the power sums of given points** consists of these points. -/
theorem ofPowerSums_powerSumVector {B B' : Multiset ℂ} {D : Sym (OnePoint ℂ) (m + 1)}
    (hB : Multiset.card B = j)
    (hD : D.1 = B.map (↑) + B'.map fun b : ℂ => sphereInv b) :
    ofPowerSums j (powerSumVector j B B') = ofPoints D := by
  have hB' : Multiset.card B' = m + 1 - j := by
    have h := D.2
    rw [hD, Multiset.card_add, Multiset.card_map, Multiset.card_map, hB] at h
    omega
  obtain ⟨c, hc, h⟩ := exists_prod_eq_rootPolynomial B'
  refine mk_eq_mk_of_smul (c := c) (funext fun e => ?_)
  have h1 : leftFactor j (powerSumVector j B B') * rightFactor j (powerSumVector j B B') =
      C c * rootPolynomial D.1 := by
    rw [leftFactor_eq_prod j hB fun l h1 h2 => ?_, rightFactor_eq_prod j hB' fun l h1 h2 => ?_, h,
      hD, rootPolynomial, rootPolynomial, Multiset.map_add, Multiset.prod_add, mul_left_comm]
    · simp only [Multiset.map_map]
      rfl
    · rw [coordAt_powerSumVector j B B' (by omega) (by omega), if_neg (by omega),
        Nat.add_sub_cancel_left]
    · rw [coordAt_powerSumVector j B B' (by omega) (by omega), if_pos (by omega),
        Nat.sub_sub_self h2]
  exact (congrArg (fun P : ℂ[X] => P.coeff e) h1).trans (coeff_C_mul _)

end GromovWitten.FormSpace
