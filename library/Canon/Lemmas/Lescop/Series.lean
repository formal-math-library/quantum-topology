/-
The homogeneous components of the series of exponential sums.
-/
import Canon.Lemmas.Lescop.PotentialFamily
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The series of exponential sums

An exponential sum `∑ c exp (v · u)` has the series whose component of degree `d` is the
polynomial `∑ c (v · u)^d / d!`.  Products of sums give products of series, and setting a variable
to zero or a linear change of variables commutes with the components.

## Main definitions

* `Lescop.linForm v`: the linear polynomial `v · u`.
* `Lescop.series`: the series, a ring homomorphism.
* `Lescop.component d p`: the component of degree `d`.
* `Lescop.killVar i`: setting the variable `i` to zero.
* `Lescop.squareFree S`: the exponent of the product of the variables in `S`.
-/

noncomputable section

namespace Lescop

open MvPolynomial

variable {ι : Type*} [Fintype ι]

/-- The linear polynomial `v · u`. -/
def linForm (v : ι → ℚ) : MvPolynomial ι ℚ := ∑ i, C (v i) * X i

theorem linForm_add (v w : ι → ℚ) : linForm (v + w) = linForm v + linForm w := by
  simp [linForm, add_mul, Finset.sum_add_distrib]

theorem linForm_smul (c : ℚ) (v : ι → ℚ) : linForm (c • v) = C c * linForm v := by
  simp [linForm, Finset.mul_sum, mul_assoc]

theorem linForm_neg (v : ι → ℚ) : linForm (-v) = -linForm v := by
  simp [linForm, Finset.sum_neg_distrib]

theorem linForm_zero : linForm (0 : ι → ℚ) = 0 := by simp [linForm]

theorem isHomogeneous_linForm (v : ι → ℚ) : (linForm v).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

/-- The exponential `exp (v · u)` as a monoid homomorphism in `v`. -/
def expHom : Multiplicative (ι → ℚ) →* PowerSeries (MvPolynomial ι ℚ) where
  toFun v := PowerSeries.rescale (linForm v.toAdd) (PowerSeries.exp _)
  map_one' := by
    simp [linForm_zero, PowerSeries.rescale_zero]
  map_mul' v w := by
    rw [toAdd_mul, linForm_add, PowerSeries.exp_mul_exp_eq_exp_add]

/-- The series of an exponential sum. -/
def series : AddMonoidAlgebra ℤ (ι → ℚ) →+* PowerSeries (MvPolynomial ι ℚ) :=
  (AddMonoidAlgebra.lift ℤ (PowerSeries (MvPolynomial ι ℚ)) (ι → ℚ) expHom).toRingHom

/-- The component of degree `d` of the series of an exponential sum. -/
def component (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) : MvPolynomial ι ℚ :=
  PowerSeries.coeff d (series p)

theorem component_zero_right (d : ℕ) : component d (0 : AddMonoidAlgebra ℤ (ι → ℚ)) = 0 := by
  simp [component]

theorem component_add (d : ℕ) (p q : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component d (p + q) = component d p + component d q := by
  simp [component]

theorem component_sub (d : ℕ) (p q : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component d (p - q) = component d p - component d q := by
  simp [component]

theorem component_single (d : ℕ) (v : ι → ℚ) (c : ℤ) :
    component d (AddMonoidAlgebra.single v c) =
      C ((c : ℚ) / (d.factorial : ℚ)) * linForm v ^ d := by
  have hc : (c : PowerSeries (MvPolynomial ι ℚ)) = PowerSeries.C ((c : MvPolynomial ι ℚ)) :=
    (map_intCast _ c).symm
  simp only [component, series, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AddMonoidAlgebra.lift_single, expHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    div_eq_mul_inv, map_mul, map_intCast]
  rw [Algebra.smul_def, eq_intCast, hc, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, algebraMap_eq, one_div]
  ring

theorem component_mul (d : ℕ) (p q : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component d (p * q) = ∑ k ∈ Finset.range (d + 1), component k p * component (d - k) q := by
  simp only [component, map_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem isHomogeneous_component (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    (component d p).IsHomogeneous d := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [component_zero_right]; exact isHomogeneous_zero _ _ _
  | add p q hp hq => rw [component_add]; exact hp.add hq
  | single v c =>
    rw [component_single]
    simpa using (isHomogeneous_C ι _).mul ((isHomogeneous_linForm v).pow d)

/-- Changes of exponents commute with the components. -/
theorem component_mapDomain {κ : Type*} [Fintype κ] (g : (ι → ℚ) → (κ → ℚ))
    (φ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) (h : ∀ v, linForm (g v) = φ (linForm v))
    (d : ℕ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component d (AddMonoidAlgebra.mapDomain g p) = φ (component d p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right, AddMonoidAlgebra.mapDomain_zero]
  | add p q hp hq => simp [component_add, AddMonoidAlgebra.mapDomain_add, hp, hq]
  | single v c => simp [AddMonoidAlgebra.mapDomain_single, component_single, h, algebraMap_eq]

/-! ### Brackets -/

theorem component_bracket (d : ℕ) (v : ι → ℚ) :
    component d (bracket v) =
      C (((1 / 2) ^ d - (-(1 / 2)) ^ d) / (d.factorial : ℚ)) * linForm v ^ d := by
  rw [bracket, component_sub, component_single, component_single, linForm_neg, linForm_smul,
    ← neg_mul, ← map_neg C, mul_pow, mul_pow, ← map_pow C, ← map_pow C, sub_div, map_sub,
    sub_mul, Int.cast_one, ← mul_assoc, ← mul_assoc, ← map_mul C, ← map_mul C]
  ring_nf

theorem component_zero_bracket (v : ι → ℚ) : component 0 (bracket v) = 0 := by
  simp [component_bracket]

theorem component_one_bracket (v : ι → ℚ) : component 1 (bracket v) = linForm v := by
  norm_num [component_bracket]

theorem component_two_bracket (v : ι → ℚ) : component 2 (bracket v) = 0 := by
  norm_num [component_bracket]

theorem component_three_bracket (v : ι → ℚ) :
    component 3 (bracket v) = C (1 / 24) * linForm v ^ 3 := by
  norm_num [component_bracket, Nat.factorial]

theorem component_bracket_mul_eq_zero (v : ι → ℚ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) {d k : ℕ}
    (hp : ∀ j < d, component j p = 0) (hk : k ≤ d) : component k (bracket v * p) = 0 := by
  rw [component_mul]
  refine Finset.sum_eq_zero fun j hj' => ?_
  rw [Finset.mem_range] at hj'
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [component_zero_bracket, zero_mul]
  · rw [hp _ (by omega), mul_zero]

theorem component_succ_bracket_mul (v : ι → ℚ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) {d : ℕ}
    (hp : ∀ j < d, component j p = 0) :
    component (d + 1) (bracket v * p) = linForm v * component d p := by
  rw [component_mul, Finset.sum_eq_single 1]
  · rw [component_one_bracket, Nat.add_sub_cancel]
  · intro j hj' hj
    rw [Finset.mem_range] at hj'
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [component_zero_bracket, zero_mul]
    · rw [hp _ (by omega), mul_zero]
  · simp

theorem component_add_three_bracket_mul (v : ι → ℚ) (p : AddMonoidAlgebra ℤ (ι → ℚ)) {d : ℕ}
    (hp : ∀ j < d, component j p = 0) :
    component (d + 3) (bracket v * p) =
      linForm v * component (d + 2) p + C (1 / 24) * linForm v ^ 3 * component d p := by
  rw [component_mul, show d + 3 + 1 = 4 + d by omega, Finset.sum_range_add,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    component_zero_bracket, component_one_bracket, component_two_bracket, component_three_bracket,
    Finset.sum_eq_zero fun j hj => by
      rw [hp _ (by have := Finset.mem_range.mp hj; omega), mul_zero]]
  rw [show d + 3 - 1 = d + 2 by omega, Nat.add_sub_cancel]
  ring

/-! ### Setting a variable to zero -/

variable [DecidableEq ι]

/-- Setting the variable `i` to zero. -/
def killVar (i : ι) : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial ι ℚ :=
  aeval fun j => if j = i then 0 else X j

theorem killVar_linForm (i : ι) (v : ι → ℚ) :
    killVar i (linForm v) = linForm (Function.update v i 0) := by
  simp only [linForm, map_sum, map_mul, killVar, aeval_C, aeval_X, algebraMap_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j i with rfl | h <;> simp [*]

theorem component_setZero (d : ℕ) (i : ι) (p : AddMonoidAlgebra ℤ (ι → ℚ)) :
    component d (setZero i p) = killVar i (component d p) :=
  component_mapDomain _ _ (fun v => (killVar_linForm i v).symm) d p

omit [Fintype ι] in
theorem coeff_killVar (i : ι) (f : MvPolynomial ι ℚ) (m : ι →₀ ℕ) :
    coeff m (killVar i f) = if m i = 0 then coeff m f else 0 := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add]; split_ifs <;> simp
  | monomial k c =>
    have h : killVar i (monomial k c) = if k i = 0 then monomial k c else 0 := by
      rw [killVar, aeval_monomial, algebraMap_eq]
      split_ifs with hk
      · rw [monomial_eq]
        congr 1
        refine Finsupp.prod_congr fun j hj => ?_
        have : j ≠ i := fun h => Finsupp.mem_support_iff.mp hj (h ▸ hk)
        simp [this]
      · rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hk) (by simp [hk]),
          mul_zero]
    rw [h]
    by_cases hk : k i = 0 <;> by_cases hm : m i = 0 <;> simp [hk, hm, coeff_monomial] <;>
      exact fun h => absurd (h ▸ hk) (by simp [hm])

/-- A polynomial of degree `d` with supported variables vanishes if it vanishes with each of more
than `d` variables set to zero. -/
theorem eq_zero_of_killVar {f : MvPolynomial ι ℚ} {d : ℕ} (hf : f.IsHomogeneous d)
    {J : Finset ι} (hd : d < J.card) (h : ∀ i ∈ J, killVar i f = 0) : f = 0 := by
  ext m
  rw [coeff_zero]
  by_cases hm : ∀ i ∈ J, m i ≠ 0
  · refine hf.coeff_eq_zero fun hdeg => ?_
    have h1 : J.card ≤ ∑ i ∈ J, m i := by
      simpa using Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (hm i hi)
    have h2 : ∑ i ∈ J, m i ≤ m.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  · push Not at hm
    obtain ⟨i, hi, hmi⟩ := hm
    simpa [coeff_killVar, hmi] using congrArg (coeff m) (h i hi)

/-! ### Square-free coefficients -/

/-- The exponent of the product of the variables in `S`. -/
def squareFree (S : Finset ι) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0

theorem squareFree_apply (S : Finset ι) (i : ι) : squareFree S i = if i ∈ S then 1 else 0 := rfl

theorem coeff_squareFree_killVar {i : ι} {S : Finset ι} (hi : i ∉ S) (f : MvPolynomial ι ℚ) :
    coeff (squareFree S) (killVar i f) = coeff (squareFree S) f := by
  simp [coeff_killVar, squareFree_apply, hi]

theorem coeff_squareFree_linForm_mul (v : ι → ℚ) (f : MvPolynomial ι ℚ) (S : Finset ι) :
    coeff (squareFree S) (linForm v * f) =
      ∑ j ∈ S, v j * coeff (squareFree (S.erase j)) f := by
  rw [linForm, Finset.sum_mul, coeff_sum, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_mul', if_pos (by simp [squareFree_apply, hj])]
    congr 2
    ext i
    simp only [Finsupp.tsub_apply, squareFree_apply, Finsupp.single_apply, Finset.mem_erase]
    rcases eq_or_ne j i with rfl | h
    · simp [hj]
    · simp [h, h.symm]
  · intro j _ hj
    rw [mul_assoc, coeff_C_mul, coeff_X_mul', if_neg (by simp [squareFree_apply, hj]), mul_zero]

omit [Fintype ι] in
/-- Each subset of size `k + 1` arises `k + 1` times as a subset of size `k` and a further
element. -/
theorem sum_erase_powersetCard {M : Type*} [AddCommMonoid M] (S : Finset ι) (k : ℕ)
    (φ : Finset ι → M) :
    ∑ j ∈ S, ∑ R ∈ (S.erase j).powersetCard k, φ (insert j R) =
      (k + 1) • ∑ R ∈ S.powersetCard (k + 1), φ R := by
  have h : ∑ j ∈ S, ∑ R ∈ (S.erase j).powersetCard k, φ (insert j R) =
      ∑ R ∈ S.powersetCard (k + 1), ∑ _j ∈ R, φ R := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨insert x.1 x.2, x.1⟩) (fun x => ⟨x.2, x.1.erase x.2⟩)
      ?_ ?_ ?_ ?_ fun _ _ => rfl
    · rintro ⟨j, R⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hx ⊢
      refine ⟨⟨Finset.insert_subset hx.1 hx.2.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hx.2.1.2, hx.2.2]
    · rintro ⟨R, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hx ⊢
      refine ⟨hx.1.1 hx.2, ⟨(Finset.erase_subset _ _).trans hx.1.1, Finset.notMem_erase _ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem hx.2, hx.1.2, Nat.add_sub_cancel]
    · rintro ⟨j, R⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hx
      simp [Finset.erase_insert hx.2.1.2]
    · rintro ⟨R, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx
      simp [Finset.insert_erase hx.2]
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hR).2]

theorem coeff_squareFree_linForm_pow_mul (v : ι → ℚ) (f : MvPolynomial ι ℚ) (k : ℕ)
    (S : Finset ι) :
    coeff (squareFree S) (linForm v ^ k * f) =
      (k.factorial : ℚ) *
        ∑ R ∈ S.powersetCard k, (∏ i ∈ R, v i) * coeff (squareFree (S \ R)) f := by
  induction k generalizing S with
  | zero => simp
  | succ k ih =>
    have key := sum_erase_powersetCard S k
      fun R => (∏ i ∈ R, v i) * coeff (squareFree (S \ R)) f
    rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at key
    rw [pow_succ', mul_assoc, coeff_squareFree_linForm_mul, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, mul_comm ((k : ℚ) + 1), mul_assoc, ← key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun R hR => ?_
    have hjR : j ∉ R := fun h => Finset.notMem_erase j S ((Finset.mem_powersetCard.mp hR).1 h)
    rw [Finset.prod_insert hjR, Finset.sdiff_insert, Finset.erase_sdiff_comm, mul_assoc]

end Lescop
