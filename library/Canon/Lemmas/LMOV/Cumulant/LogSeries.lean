/-
The coefficients of a logarithm as joint cumulants.
-/
import Canon.Lemmas.LMOV.Cumulant.Recursion
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Logarithms and cumulants

A finite set `S` whose elements carry variables of a series gives a monomial, and the mixed
derivative of the series along `S` at the origin is the coefficient of that monomial times the
factorials of its exponents.  These moments obey the rule of Leibniz over subsets, so those of `G`
are the cumulants of those of `exp G`.  With weights `w` on the variables the same holds for the
coefficients times `∏ m_s! w_s ^ m_s`.

## Main results

* `LMOV.Cumulant.moment_mul`: the rule of Leibniz.
* `LMOV.Cumulant.cumulant_moment_exp`: the moments of a series are the cumulants of those of its
  exponential.
* `LMOV.Cumulant.cumulant_symmetryFactor_mul_coeff_exp`: the same for weighted coefficients.
* `LMOV.Cumulant.exponentOf_fst_parts`: every monomial comes from the set of its parts.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Finset MvPowerSeries

namespace LMOV.Cumulant

variable {ι σ : Type*}

/-- The monomial of a set whose elements carry variables. -/
def exponentOf (f : ι → σ) (S : Finset ι) : σ →₀ ℕ :=
  ∑ x ∈ S, Finsupp.single (f x) 1

/-- The monomial of no element. -/
@[simp]
theorem exponentOf_empty (f : ι → σ) : exponentOf f ∅ = 0 :=
  sum_empty

/-- One more element. -/
theorem exponentOf_insert [DecidableEq ι] (f : ι → σ) {S : Finset ι} {a : ι} (ha : a ∉ S) :
    exponentOf f (insert a S) = exponentOf f S + Finsupp.single (f a) 1 := by
  rw [exponentOf, sum_insert ha, add_comm]
  rfl

/-- The parts of a monomial: as many copies of each variable as its exponent. -/
def parts (n : σ →₀ ℕ) : Finset (Σ _ : σ, ℕ) :=
  n.support.sigma fun s => range (n s)

/-- A monomial comes from its parts. -/
theorem exponentOf_fst_parts (n : σ →₀ ℕ) : exponentOf Sigma.fst (parts n) = n := by
  conv_rhs => rw [← Finsupp.sum_single n]
  rw [exponentOf, parts, sum_sigma, Finsupp.sum]
  refine sum_congr rfl fun s _ => ?_
  simp [Finsupp.smul_single]

/-- The parts of a monomial other than `1` are nonempty. -/
theorem parts_nonempty {n : σ →₀ ℕ} (h : n ≠ 0) : (parts n).Nonempty := by
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.2 h
  exact ⟨⟨s, 0⟩, mem_sigma.2 ⟨hs,
    mem_range.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hs))⟩⟩

variable {K : Type*} [CommRing K]

/-- The factor `∏ m_s! w_s ^ m_s` of the monomial with exponents `m`. -/
def symmetryFactor (w : σ → K) (m : σ →₀ ℕ) : K :=
  m.prod fun s k => (k.factorial : K) * w s ^ k

/-- The mixed derivative at the origin along the variables of a set. -/
def moment (f : ι → σ) (S : Finset ι) : MvPowerSeries σ K →ₗ[K] K :=
  ((exponentOf f S).prod fun _ k => k.factorial) • coeff (exponentOf f S)

/-- A moment is the coefficient times the factorials. -/
theorem moment_apply (f : ι → σ) (S : Finset ι) (F : MvPowerSeries σ K) :
    moment f S F =
      (((exponentOf f S).prod fun _ k => k.factorial : ℕ) : K) * coeff (exponentOf f S) F := by
  rw [moment, LinearMap.smul_apply, nsmul_eq_mul]

/-- The moment of the empty set is the constant term. -/
@[simp]
theorem moment_empty (f : ι → σ) (F : MvPowerSeries σ K) : moment f ∅ F = constantCoeff F := by
  simp [moment_apply]

variable [DecidableEq ι]

/-- One more element differentiates once more. -/
theorem moment_insert (f : ι → σ) {S : Finset ι} {a : ι} (ha : a ∉ S) (F : MvPowerSeries σ K) :
    moment f (insert a S) F = moment f S (pderiv K (f a) F) := by
  classical
  set μ := exponentOf f S
  set j := f a
  have h : ((μ + Finsupp.single j 1).prod fun _ k => k.factorial) =
      (μ j + 1) * μ.prod fun _ k => k.factorial := by
    rw [← Finsupp.mul_prod_erase' (μ + Finsupp.single j 1) j _ (fun _ => rfl),
      ← Finsupp.mul_prod_erase' μ j _ (fun _ => rfl), Finsupp.erase_add, Finsupp.erase_single,
      add_zero, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]
  rw [moment_apply, moment_apply, exponentOf_insert f ha, h, coeff_pderiv]
  push_cast
  ring

/-- **The rule of Leibniz** over the subsets. -/
theorem moment_mul (f : ι → σ) (S : Finset ι) (F G : MvPowerSeries σ K) :
    moment f S (F * G) = ∑ T ∈ S.powerset, moment f T F * moment f (S \ T) G := by
  induction S using Finset.induction_on generalizing F G with
  | empty => simp
  | insert a S ha ih =>
    rw [moment_insert f ha, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, mul_comm G,
      ih, ih, sum_powerset_insert ha]
    refine congrArg₂ _ (sum_congr rfl fun T hT => ?_) (sum_congr rfl fun T hT => ?_)
    · have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
      rw [insert_sdiff_of_notMem _ haT, moment_insert f fun h => ha (mem_sdiff.1 h).1]
    · have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
      rw [insert_sdiff_insert, sdiff_insert, erase_eq_of_notMem fun h => ha (mem_sdiff.1 h).1,
        moment_insert f haT]

/-- A power of a series without constant term has no moments of smaller sets. -/
theorem moment_pow_eq_zero (f : ι → σ) {G : MvPowerSeries σ K} (hG : constantCoeff G = 0)
    {S : Finset ι} {k : ℕ} (h : S.card < k) : moment f S (G ^ k) = 0 := by
  induction k generalizing S with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', moment_mul]
    refine sum_eq_zero fun T hT => ?_
    rcases T.eq_empty_or_nonempty with rfl | hne
    · rw [moment_empty, hG, zero_mul]
    · rw [mem_powerset] at hT
      have := hne.card_pos
      have := card_le_card hT
      rw [ih (by rw [card_sdiff_of_subset hT]; omega), mul_zero]

variable [Algebra ℚ K]

/-- Natural numbers other than `0` are units. -/
private theorem isUnit_natCast {m : ℕ} (h : m ≠ 0) : IsUnit (m : K) := by
  simpa using (IsUnit.mk0 (m : ℚ) (Nat.cast_ne_zero.2 h)).map (algebraMap ℚ K)

/-- The moments of an exponential from a truncated series. -/
theorem moment_exp_subst (f : ι → σ) {G : MvPowerSeries σ K} (hG : constantCoeff G = 0)
    {S : Finset ι} {N : ℕ} (h : S.card < N) :
    moment f S ((PowerSeries.exp K).subst G) =
      ∑ d ∈ range N, algebraMap ℚ K (1 / d.factorial) * moment f S (G ^ d) := by
  have hd : ∀ d, N ≤ d → coeff (exponentOf f S) (G ^ d) = 0 := fun d hd => by
    have h0 := moment_pow_eq_zero f hG (show S.card < d by omega)
    rw [moment_apply] at h0
    exact (isUnit_natCast (prod_ne_zero_iff.2 fun _ _ =>
      Nat.factorial_ne_zero _)).mul_right_eq_zero.1 h0
  rw [moment_apply, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hG),
    finsum_eq_sum_of_support_subset _ (s := range N)]
  · rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [PowerSeries.coeff_exp, smul_eq_mul, moment_apply]
    ring
  · intro d hd'
    by_contra hlt
    simp only [mem_coe, mem_range, not_lt] at hlt
    exact hd' (show _ • _ = 0 by rw [hd d hlt, smul_zero])

/-- **The moments of a series are the cumulants** of those of its exponential. -/
theorem cumulant_moment_exp (f : ι → σ) {G : MvPowerSeries σ K} (hG : constantCoeff G = 0)
    {S : Finset ι} (hS : S.Nonempty) :
    cumulant (fun B => moment f B ((PowerSeries.exp K).subst G)) S = moment f S G := by
  obtain ⟨a, haS⟩ := hS
  rw [← insert_erase haS]
  set Z := (PowerSeries.exp K).subst G with hZ
  have hV : moment f ∅ Z = 1 := by
    rw [hZ, moment_exp_subst f hG (show (∅ : Finset ι).card < 1 by simp)]
    simp
  refine (eq_cumulant (V := fun B => moment f B Z) (X := fun T => moment f (insert a T) G) hV
    (notMem_erase a S) fun U hU => ?_).symm
  have haU : a ∉ U := fun h => notMem_erase a S (hU h)
  have hcard : (insert a U).card < U.card + 2 := by rw [card_insert_of_notMem haU]; omega
  rw [hZ, moment_exp_subst f hG hcard, sum_range_succ']
  rw [pow_zero, show moment f (insert a U) (1 : MvPowerSeries σ K) = 0 by
    rw [moment_insert f haU, pderiv_one, map_zero], mul_zero, add_zero]
  rw [sum_congr rfl fun d _ => show _ = algebraMap ℚ K (1 / d.factorial) *
      moment f U (pderiv K (f a) G * G ^ d) by
    rw [moment_insert f haU, pderiv_pow, Nat.add_sub_cancel,
      show ((d + 1 : ℕ) : MvPowerSeries σ K) * G ^ d * pderiv K (f a) G =
        ((d + 1 : ℕ) : K) • (pderiv K (f a) G * G ^ d) by
        rw [MvPowerSeries.smul_eq_C_mul, map_natCast]; ring,
      map_smul, smul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul]
    congr 2
    rw [Nat.factorial_succ]
    push_cast
    field_simp]
  simp only [moment_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [← moment_insert f fun h => haU (mem_powerset.1 hT h),
    moment_exp_subst f hG (show (U \ T).card < U.card + 1 from
      Nat.lt_succ_of_le (card_le_card sdiff_subset)), mul_sum]
  exact sum_congr rfl fun d _ => by ring

omit [DecidableEq ι] [Algebra ℚ K] in
/-- The weighted factor of the monomial of a set. -/
theorem symmetryFactor_exponentOf (w : σ → K) (f : ι → σ) (S : Finset ι) :
    symmetryFactor w (exponentOf f S) =
      (∏ x ∈ S, w (f x)) * (((exponentOf f S).prod fun _ k => k.factorial : ℕ) : K) := by
  have h : (exponentOf f S).prod (fun s k => w s ^ k) = ∏ x ∈ S, w (f x) := by
    classical
    rw [exponentOf, ← Finsupp.prod_finsetSum_index (fun s => pow_zero _) fun s i j => pow_add _ _ _]
    simp
  rw [symmetryFactor, Finsupp.prod_mul, h, mul_comm, Nat.cast_finsuppProd]

/-- **Weighted coefficients**: those of a series are the cumulants of those of its exponential. -/
theorem cumulant_symmetryFactor_mul_coeff_exp (w : σ → K) (f : ι → σ) {G : MvPowerSeries σ K}
    (hG : constantCoeff G = 0) {S : Finset ι} (hS : S.Nonempty) :
    cumulant (fun B => symmetryFactor w (exponentOf f B) *
        coeff (exponentOf f B) ((PowerSeries.exp K).subst G)) S =
      symmetryFactor w (exponentOf f S) * coeff (exponentOf f S) G := by
  simp only [symmetryFactor_exponentOf, mul_assoc, ← moment_apply]
  rw [cumulant_prod_mul, cumulant_moment_exp f hG hS]

end LMOV.Cumulant
