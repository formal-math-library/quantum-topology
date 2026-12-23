/-
Macdonald's difference operator at the spectral points of partitions.
-/
import Canon.Lemmas.DAHA.TypeA.DeltaOperator
import Canon.Lemmas.DAHA.TypeA.Stable.MacdonaldFamily
import Mathlib.Tactic.FieldSimp

/-!
# Macdonald's operator at the spectral points

At the point `X_(j+1) = q^(-ν_j) t^j` of a partition `ν` the Macdonald operator with inverse
parameters has as value a combination of the values at the points with one `ν_j` raised by `1`.

## Main results

* `FurtherNotions.HilbertAction.map_eq_sum_div`: relations between fractions under a ring map.
* `FurtherNotions.HilbertAction.rowEval_macdonaldOperator`: the value of the operator.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open DAHA.TypeA Finset

/-- A ring map that kills no denominator keeps a relation between fractions. -/
theorem map_eq_sum_div {A F L ι : Type*} [CommRing A] [Field F] [Algebra A F] [IsFractionRing A F]
    [Field L] (χ : A →+* L) (s : Finset ι) (a : A) (num den : ι → A)
    (h : algebraMap A F a = ∑ i ∈ s, algebraMap A F (num i) / algebraMap A F (den i))
    (hχ : ∀ i ∈ s, χ (den i) ≠ 0) : χ a = ∑ i ∈ s, χ (num i) / χ (den i) := by
  classical
  have hden : ∀ i ∈ s, algebraMap A F (den i) ≠ 0 := fun i hi h0 => hχ i hi (by
    rw [(map_eq_zero_iff _ (IsFractionRing.injective A F)).1 h0, map_zero])
  have h1 : a * ∏ i ∈ s, den i = ∑ i ∈ s, num i * ∏ j ∈ s.erase i, den j :=
    IsFractionRing.injective A F (by
      rw [map_mul, h, sum_mul, map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [map_mul, map_prod, map_prod, ← mul_prod_erase s _ hi, ← mul_assoc,
        div_mul_cancel₀ _ (hden i hi)])
  have h2 := congrArg χ h1
  rw [map_mul, map_sum, map_prod] at h2
  refine mul_right_cancel₀ (prod_ne_zero_iff.2 hχ) (h2.trans ?_)
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, map_prod, ← mul_prod_erase s _ hi, ← mul_assoc, div_mul_cancel₀ _ (hχ i hi)]

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ}

/-- The coordinate `q^(-ν_j) t^j` of the spectral point of `ν`. -/
def spectralPoint (q v : Kˣ) (ν : ℕ → ℕ) (j : ℕ) : K :=
  ((q⁻¹ : Kˣ) : K) ^ ν j * ((v : K) ^ 2) ^ j

/-- Distinct coordinates of a spectral point differ. -/
theorem spectralPoint_sub_ne_zero (hgen : IndependentParameters q v) (ν : ℕ → ℕ) {j l : ℕ}
    (h : j ≠ l) : spectralPoint q v ν j - spectralPoint q v ν l ≠ 0 := by
  have h1 := hgen.sub_ne_zero (a := -(ν j : ℤ)) (b := ((2 * j : ℕ) : ℤ)) (c := -(ν l : ℤ))
    (d := ((2 * l : ℕ) : ℤ)) (Or.inr (by omega))
  simpa only [spectralPoint, zpow_neg, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val,
    pow_mul, ← inv_pow] using h1

/-- The substitution `X_(j+1) ↦ q⁻¹ X_(j+1)` raises `ν_j` by `1`. -/
theorem rowEval_scaleCoord (ν : ℕ → ℕ) (j : Fin (n + 1)) (f : Laurent K n) :
    rowEval q v ν (scaleCoord q⁻¹ j f) =
      rowEval q v (Function.update ν j (ν j + 1)) f := by
  refine DFunLike.congr_fun (f := (rowEval q v ν).comp (scaleCoord q⁻¹ j))
    (laurent_algHom_ext fun l => ?_) f
  have h : scaleCoord q⁻¹ j (mon (eps l) : Laurent K n) =
      ((q⁻¹ ^ (eps l j) : Kˣ) : K) • mon (eps l) := by
    simp [scaleCoord, mon]
  rw [AlgHom.comp_apply, h, map_smul, rowEval_mon_eps, rowEval_mon_eps, smul_eq_mul]
  rcases eq_or_ne j l with rfl | hjl
  · simp [eps, pow_succ', mul_assoc]
  · have hjl' : (l : ℕ) ≠ j := fun e => hjl (Fin.ext e.symm)
    simp [eps, hjl, Function.update_of_ne hjl']

/-- **The Macdonald operator at a spectral point**: the operator with inverse parameters has as
value at `ν` a combination of the values at the points where one `ν_j` is raised by `1`. -/
theorem rowEval_macdonaldOperator (hgen : IndependentParameters q v) (ν : ℕ → ℕ)
    {f : Laurent K n} (hf : ∀ i : Fin n, simpleSwap i f = f) :
    rowEval q v ν (macdonaldOperator n q⁻¹ v⁻¹ f) =
      ∑ j : Fin (n + 1), (∏ l ∈ univ.erase j,
        (((v : K) ^ 2)⁻¹ * spectralPoint q v ν j - spectralPoint q v ν l) /
          (spectralPoint q v ν j - spectralPoint q v ν l)) *
        rowEval q v (Function.update ν j (ν j + 1)) f := by
  have hx : ∀ j : Fin (n + 1), rowEval q v ν (mon (eps j) : Laurent K n) =
      spectralPoint q v ν j := fun j => rowEval_mon_eps q v ν j
  have h := map_eq_sum_div (F := Rational K n) (rowEval (n := n) q v ν : Laurent K n →+* K) univ
    (macdonaldOperator n q⁻¹ v⁻¹ f)
    (fun j => (∏ l ∈ univ.erase j, (algebraMap K _ (((v : K) ^ 2)⁻¹) * mon (eps j) -
      mon (eps l))) * scaleCoord q⁻¹ j f)
    (fun j => ∏ l ∈ univ.erase j, (mon (eps j) - mon (eps l)))
    (by
      refine (incl_macdonaldOperator hf).trans (sum_congr rfl fun j _ => ?_)
      rw [map_mul, map_prod, map_prod, mul_div_right_comm, ← prod_div_distrib]
      refine congrArg (· * _) (prod_congr rfl fun l _ => ?_)
      simp [pairFactor, const, rationalVar])
    (fun j _ => by
      rw [map_prod]
      refine prod_ne_zero_iff.2 fun l hl => ?_
      rw [map_sub, RingHom.coe_coe, hx, hx]
      exact spectralPoint_sub_ne_zero hgen ν fun e => ne_of_mem_erase hl (Fin.ext e.symm))
  refine h.trans (sum_congr rfl fun j _ => ?_)
  rw [map_mul, map_prod, map_prod, mul_div_right_comm, ← prod_div_distrib, RingHom.coe_coe,
    rowEval_scaleCoord]
  refine congrArg (· * _) (prod_congr rfl fun l _ => ?_)
  rw [map_sub, map_sub, map_mul, hx, hx, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

end FurtherNotions.HilbertAction

end
