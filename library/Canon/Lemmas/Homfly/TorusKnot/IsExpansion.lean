/-
The expansion coefficients form expansion data.
-/
import Canon.Lemmas.Homfly.TorusKnot.ExpansionData
import Canon.Lemmas.Homfly.TorusKnot.ExpansionFields
import Canon.Lemmas.Homfly.TorusKnot.ExpansionStructure
import Canon.Lemmas.Homfly.TorusKnot.Numerator
import Canon.Lemmas.Homfly.TorusKnot.TwoPointLinear

/-!
# The expansion of the connected invariants

Only the lowest order of the vertex meets the connected shift of one operator, whose first
coefficient is linear in `a`, so the annulus comes from a polynomial in `1 / s` that does not
depend on the exponent.

## Main results

* `Homfly.TorusKnot.expansionCoeff_two_point`: the annulus.
* `Homfly.TorusKnot.isExpansion`: the expansion coefficients satisfy `IsExpansion`.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction TopologicalRecursion

variable {f : ℂ}

/-- The lowest coefficient of an evaluated vertex. -/
theorem coeff_zero_evalScaled_vertexCoeffInt (l : ℂˣ) (lam : ℂ) (a : ℂ) (n : ℤ) :
    (evalScaled l lam (vertexCoeffInt a n)).coeff 0 =
      (l : ℂ) ^ (-n) * (residuePolynomial lam 0 0 n).eval a := by
  rw [eval_residuePolynomial, vertexCoeffInt]
  split_ifs with hn
  · lift n to ℕ using hn
    have h := congrArg (fun c => HahnSeries.coeff c 0) (evalScaled_vertexCoeff l lam a n)
    rw [mul_comm, HahnSeries.C_mul_eq_smul] at h
    simp only [HahnSeries.coeff_smul, smul_eq_mul] at h
    have e := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (vertexSeries lam a n) 0
    rw [Nat.cast_zero] at e
    rw [e, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_vertexSeries] at h
    rw [Int.toNat_natCast, pow_zero, pow_zero, mul_one, mul_one, ← h, zpow_neg, zpow_natCast,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ l.ne_zero), one_mul]
  · simp

/-- The first coefficient of the numerator of the annulus at a number other than `0`. -/
theorem eval_coeff_one_numerator (l : ℂˣ) (lam : ℂ) (m : ℤ) (k : ℕ+) {e : ℕ → ℂ}
    (he : ∀ (j : ℕ) (a : ℂ),
      (evalScaled l lam ((shiftPart a (framedProduct f) (toInts [k])).coeff j)).coeff 1 = a * e j)
    {a : ℂ} (ha : a ≠ 0) :
    ((numerator f l lam m [k]).coeff 1).eval a = a * ∑ j ∈
      Finset.range ((polyPart f [k]).natDegree + 1),
      e j * ((l : ℂ) ^ (-(m + j)) * (residuePolynomial lam 0 0 (m + j)).eval a) := by
  have hv : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by ext; simp
  set P := shiftPart a (framedProduct f) (toInts [k])
  have hdeg : P.natDegree ≤ (polyPart f [k]).natDegree := by
    have h := map_polyPart f (Polynomial.evalRingHom a) [k]
    rw [hv, Polynomial.coe_evalRingHom, Polynomial.eval_X, RingHom.id_apply] at h
    rw [show P = _ from h.symm]
    exact Polynomial.natDegree_map_le
  have hW : ∀ j, HasWeight 1 (P.coeff j) := fun j =>
    hasWeight_coeff_shiftPart f a (toInts [k]) j
  have hY : ∀ j, HasPowersFrom 1 (evalScaled l lam (P.coeff j)) := fun j =>
    hasPowersFrom_evalScaled l lam (hW j)
  have hX : HasPowersFrom 1 (evalScaled l lam (contract a m P)) :=
    hasPowersFrom_evalScaled l lam (hasWeight_contract a m hW)
  have hcontract : contract a m P =
      ∑ j ∈ Finset.range ((polyPart f [k]).natDegree + 1),
        vertexCoeffInt a (m + j) * P.coeff j :=
    Polynomial.sum_over_range' _ (fun j => by simp) _ (Nat.lt_succ_of_le hdeg)
  have hinv : HahnSeries.ofPowerSeries ℤ ℂ (invSinh a) =
      HahnSeries.single (1 : ℤ) a * (varsigma a)⁻¹ := by
    rw [inv_varsigma_eq ha, ← mul_assoc, HahnSeries.single_mul_single, mul_inv_cancel₀ ha]
    simp
  show (laurentMap (Polynomial.evalRingHom a) (numerator f l lam m [k])).coeff 1 = _
  rw [eval_numerator, hinv, ← mul_assoc, mul_comm (evalScaled l lam _), mul_assoc,
    HahnSeries.coeff_single_mul, sub_self, show (0 : ℤ) = 1 + -1 from rfl,
    hX.coeff_mul (hasPowersFrom_inv_varsigma a)]
  have h1 := coeff_neg_one_inv_varsigma_mul ha 1
  rw [map_one, mul_one, map_one] at h1
  rw [h1, mul_comm (HahnSeries.coeff _ 1), ← mul_assoc, mul_one_div, div_self ha, one_mul,
    hcontract, map_sum, HahnSeries.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (hasPowersFrom_evalScaled l lam (hasWeight_vertexCoeffInt a (m + j))).coeff_mul (hY j)
  rw [zero_add] at h
  rw [map_mul, h, he, coeff_zero_evalScaled_vertexCoeffInt]
  ring

/-- The annulus comes from a polynomial in `1 / s` that does not depend on the exponent. -/
theorem expansionCoeff_two_point (hb : IsInsertionBase f) (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) (k : ℕ+) :
    ∃ b : Polynomial ℂ, ∀ m : ℤ, expansionCoeff f l lam 0 m [k] =
      residue (fun s => b.eval s⁻¹ * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
  choose e he using exists_coeff_one_evalScaled_shiftPart f l lam k
  have he' : ∀ (j : ℕ) (a : ℂ),
      (evalScaled l lam ((shiftPart a (framedProduct f) (toInts [k])).coeff j)).coeff 1 =
        a * e j := he
  set N := (polyPart f [k]).natDegree + 1
  refine ⟨∑ j ∈ Finset.range N,
    Polynomial.C ((l : ℂ) ^ (((k : ℕ) : ℤ) - j) * e j) * Polynomial.X ^ j, fun m => ?_⟩
  have hpoly : (numerator f l lam m [k]).coeff 1 = Polynomial.X * ∑ j ∈ Finset.range N,
      Polynomial.C (e j * (l : ℂ) ^ (-(m + j))) *
        residuePolynomial lam 0 0 (m + j) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono
      fun a ha => ?_)
    show Polynomial.eval a _ = Polynomial.eval a _
    rw [eval_coeff_one_numerator l lam m k he' (Set.notMem_singleton_iff.1 ha)]
    simp [N, Polynomial.eval_finsetSum, mul_assoc]
  have hidx : 2 * ((0 : ℕ) : ℤ) + (([k] : List ℕ+).length : ℤ) = 1 := rfl
  have hd : ∀ p : Polynomial ℂ, (Polynomial.X * p).divX = p := fun p => by
    ext n
    rw [Polynomial.coeff_divX, Polynomial.coeff_X_mul]
  rw [expansionCoeff_eq l lam hb hf 0 m [k]
    (eval_zero_coeff_numerator f l lam 0 m [k] (Or.inr (by simp))), hidx, hpoly,
    hd, exponentSum_cons, exponentSum_nil, add_zero, Polynomial.eval_finsetSum,
    Finset.mul_sum]
  have hres : residue (fun s => (∑ j ∈ Finset.range N,
      Polynomial.C ((l : ℂ) ^ (((k : ℕ) : ℤ) - j) * e j) * Polynomial.X ^ j).eval s⁻¹ *
        vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 =
      ∑ j ∈ Finset.range N, (l : ℂ) ^ (((k : ℕ) : ℤ) - j) * e j *
        residue (fun s => structureTerm lam 0 0 j s *
          vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
    have hm : ∀ j : ℕ, MeromorphicAt (fun s => structureTerm lam 0 0 j s *
        vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := fun j =>
      ((meromorphicAt_structureTerm _ _ _ _ _).fun_mul (analyticAt_vPow _ _).meromorphicAt).fun_mul
        ((MeromorphicAt.id 0).fun_zpow _).fun_inv
    simp only [← residue_const_mul (hm _)]
    rw [← residue_sum _ fun j _ => (MeromorphicAt.const _ 0).fun_mul (hm j)]
    refine congrArg (fun F => residue F 0) (funext fun s => ?_)
    simp only [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [structureTerm]
    ring
  rw [hres]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_structureTerm_mul_vPow, Polynomial.eval_mul, Polynomial.eval_C,
    show (l : ℂ) ^ (((k : ℕ) : ℤ) - j) =
        (l : ℂ) ^ (m + ((k : ℕ) : ℤ)) * (l : ℂ) ^ (-(m + j)) by
      rw [← zpow_add₀ l.ne_zero]
      congr 1
      ring]
  ring

/-- **The expansion coefficients satisfy the structure, the initial conditions and the insertion
identity.** -/
theorem isExpansion (hb : IsInsertionBase f) (hf : f ≠ 0) (l : ℂˣ) (lam : ℂ) :
    IsExpansion f lam (expansionCoeff f l lam) (insertionCoeff f l lam) where
  exists_data g K h := exists_expansion_data l lam hb hf g K h
  one_point _ hm := expansionCoeff_one_point hf l lam hm
  one_point_nonpos _ hm := expansionCoeff_one_point_nonpos f l lam hm
  two_point := expansionCoeff_two_point hb hf l lam
  two_point_nonpos k _ hm := expansionCoeff_two_point_nonpos f l lam k hm
  stable_nonpos g K hs _ hm := expansionCoeff_stable_nonpos f l lam g K hs hm
  perm g m _ _ h := expansionCoeff_perm hf l lam g m h
  swap g i j K := expansionCoeff_swap hf l lam g i j K
  insertion g K hs m := insertionCoeff_insertion hb hf l lam g K hs m

end Homfly.TorusKnot
