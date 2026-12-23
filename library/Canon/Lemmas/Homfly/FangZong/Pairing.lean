/-
Gluing the vertex with the discs to the vertex with one leg along the edge.
-/
import Canon.Lemmas.GopakumarVafa.OneLegPairing
import Canon.Lemmas.TopologicalVertex.Continuation.ShiftedPairing
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Gluing along the edge of the conifold

With equal framings at both ends of the edge the sum over the partitions `μ` of `n`, with
`(-1)^ℓ(μ) / z_μ`, of the one-leg amplitude times a shifted pairing of `F` with the framed `p_μ`
loses its framing.  Summed with `q^n` it is `exp (-∑ x_k^2 q^k / k)` times the value of `F` at
`p_k = x_k (1 - q^k)`.

## Main results

* `Homfly.TorusKnot.sum_legAmplitude_smul_framing`: the framing drops out.
* `Homfly.TorusKnot.mk_sum_legAmplitude_mul_shiftedPairing`: the gluing.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction

namespace Homfly.TorusKnot

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The part of weight `n` of the exponential is the coefficient of its series. -/
theorem cauchyPart_eq_expCoeff (e : ℕ → LaurentSeries F) (n : ℕ) :
    cauchyPart e (SymmetricFunction.cycleTypes n) = TopologicalVertex.Continuation.expCoeff e n := by
  classical
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [cauchyPart, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq']
  split_ifs with h
  · rw [SymmetricFunction.mem_cycleTypes] at h
    have h3 := coeff_completeOfPowerSum_C_mul_X e μ
    rw [h] at h3
    exact h3.symm
  · refine (notMem_support_iff.1 fun hμ => h ?_).symm
    have h2 : TopologicalVertex.Continuation.expCoeff e n =
        aeval (fun j => C (e (j + 1)) * (X j : MvPolynomial ℕ (LaurentSeries F)))
          (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) n) := by
      rw [map_completeOfPowerSum, TopologicalVertex.Continuation.expCoeff]
      refine completeOfPowerSum_congr (fun j hj => ?_) _
      rw [aeval_X, Nat.sub_add_cancel hj]
    rw [h2] at hμ
    exact SymmetricFunction.mem_cycleTypes.2 (isWeightedHomogeneous_aeval
      (fun j => (isWeightedHomogeneous_X (LaurentSeries F) partWeight j).C_mul _)
      (isWeightedHomogeneous_completeOfPowerSum n) (mem_support_iff.1 hμ))

/-- The signed substitution reverses the values of the exponential. -/
theorem signedScale_expCoeff (e : ℕ → LaurentSeries F) (n : ℕ) :
    signedScale 1 (TopologicalVertex.Continuation.expCoeff e n) =
      TopologicalVertex.Continuation.expCoeff (fun k => -e k) n := by
  refine (ringHom_completeOfPowerSum (signedScale (1 : LaurentSeries F)).toRingHom _ n).trans
    (completeOfPowerSum_congr (fun k hk => ?_) _)
  simp [signedScale]

/-- **The framing drops out of the edge.** -/
theorem sum_legAmplitude_smul_framing (g : F) (e : ℕ → LaurentSeries F) (n : ℕ) :
    ∑ μ ∈ SymmetricFunction.cycleTypes n,
        ((-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹ *
          GopakumarVafa.legAmplitude g e μ) • framing g (monomial μ 1) =
      TopologicalVertex.Continuation.expCoeff (fun k => -e k) n := by
  classical
  set s := SymmetricFunction.cycleTypes n with hs
  have hz : ∀ μ, (cycleTypeCentralizer μ : LaurentSeries F) ≠ 0 := fun μ => by
    have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
    have : CharZero (LaurentSeries F) :=
      charZero_of_injective_ringHom (HahnSeries.C : F →+* LaurentSeries F).injective
    exact Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
  have hsupp : (framing g (cauchyPart e s)).support ⊆ s := by
    rw [cauchyPart, map_sum]
    refine MvPolynomial.support_sum.trans (biUnion_subset.2 fun μ hμ => ?_)
    rw [Algebra.smul_def, ← mul_one (algebraMap ℚ (LaurentSeries F) _ * _), ← smul_eq_mul,
      ← smul_monomial, map_smul]
    refine MvPolynomial.support_smul.trans ?_
    rw [hs, ← SymmetricFunction.mem_cycleTypes.1 hμ]
    exact GopakumarVafa.support_framing_monomial g μ
  have hS : signedScale 1 (framing g (cauchyPart e s)) =
      ∑ μ ∈ s, ((-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹ *
        GopakumarVafa.legAmplitude g e μ) • monomial μ 1 := by
    refine MvPolynomial.ext _ _ fun ν => ?_
    rw [GopakumarVafa.coeff_signedScale_one, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
    split_ifs with h
    · rw [← GopakumarVafa.centralizer_mul_coeff_framing_cauchyPart g e h]
      field_simp [hz ν]
      rw [hs]
    · rw [notMem_support_iff.1 fun hν => h (hsupp hν), mul_zero]
  have h : framing g (signedScale 1 (framing g (cauchyPart e s))) =
      signedScale 1 (cauchyPart e s) := by
    rw [signedScale_eq, omegaMap_framing, scaleMap_framing, framing_framing, add_neg_cancel,
      framing_zero, ← signedScale_eq]
  rw [hS, map_sum] at h
  simp only [map_smul] at h
  rw [h, hs, cauchyPart_eq_expCoeff, signedScale_expCoeff]

omit [Algebra ℚ F] in
/-- The value at `p_k = x_k + c_k q^k`, as a series in `q`. -/
theorem mk_eval_coeff_shiftBy (x c : ℕ → LaurentSeries F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    PowerSeries.mk (fun m =>
        eval (fun j => x (j + 1)) ((TopologicalVertex.Continuation.shiftBy c G).coeff m)) =
      eval₂ PowerSeries.C (fun j => PowerSeries.C (x (j + 1)) +
        PowerSeries.C (c (j + 1)) * PowerSeries.X ^ (j + 1)) G := by
  have h : ((Polynomial.coeToPowerSeries.ringHom (R := LaurentSeries F)).comp
      ((Polynomial.mapRingHom (eval fun j => x (j + 1))).comp
        (TopologicalVertex.Continuation.shiftBy c))) =
      eval₂Hom PowerSeries.C (fun j => PowerSeries.C (x (j + 1)) +
        PowerSeries.C (c (j + 1)) * PowerSeries.X ^ (j + 1)) := by
    refine ringHom_ext (fun a => ?_) fun j => ?_
    · simp [TopologicalVertex.Continuation.shiftBy_C]
    · simp [TopologicalVertex.Continuation.shiftBy_X]
  rw [← coe_eval₂Hom, ← h]
  ext m
  simp

omit [Algebra ℚ F] in
/-- Pairing `1` with a shifted function evaluates it. -/
theorem shiftedPairing_one (x y : ℕ → LaurentSeries F) (G : MvPolynomial ℕ (LaurentSeries F)) :
    TopologicalVertex.Continuation.shiftedPairing x y 1 G = eval (fun j => y (j + 1)) G := by
  rw [TopologicalVertex.Continuation.shiftedPairing, LinearMap.compl₁₂_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one,
    show (1 : MvPolynomial ℕ (LaurentSeries F)) = monomial 0 1 by simp,
    TopologicalVertex.Continuation.hallPairing_monomial, one_mul]
  rw [show cycleTypeCentralizer (0 : ℕ →₀ ℕ) = 1 by simp [cycleTypeCentralizer], Nat.cast_one,
    one_mul, ← constantCoeff_eq]
  refine RingHom.congr_fun (f := constantCoeff.comp
    (TopologicalVertex.Continuation.translate y).toRingHom) (g := eval fun j => y (j + 1))
    (ringHom_ext (fun a => ?_) fun j => ?_) G <;>
  simp [TopologicalVertex.Continuation.translate]

/-- **The two vertices glued along the edge**: a function `G` of the discs is evaluated at
`p_k = x_k (1 - q^k)`, times the factor without discs. -/
theorem mk_sum_legAmplitude_mul_shiftedPairing (g : F) (x : ℕ → LaurentSeries F)
    (G : MvPolynomial ℕ (LaurentSeries F)) :
    PowerSeries.mk (fun n => ∑ μ ∈ SymmetricFunction.cycleTypes n,
        (-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹ *
          GopakumarVafa.legAmplitude g x μ *
            TopologicalVertex.Continuation.shiftedPairing x x G (framing g (monomial μ 1))) =
      PowerSeries.mk (fun n => completeOfPowerSum (fun k => -(x k * x k)) n) *
        eval₂ PowerSeries.C
          (fun j => PowerSeries.C (x (j + 1)) * (1 - PowerSeries.X ^ (j + 1))) G := by
  have hfun : (fun j => PowerSeries.C (x (j + 1)) * (1 - PowerSeries.X ^ (j + 1)) :
      ℕ → PowerSeries (LaurentSeries F)) = fun j => PowerSeries.C (x (j + 1)) +
        PowerSeries.C (-x (j + 1)) * PowerSeries.X ^ (j + 1) :=
    funext fun j => by rw [map_neg]; ring
  rw [hfun, ← mk_eval_coeff_shiftBy x (fun k => -x k) G]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk, ← shiftedPairing_one x x]
  have h := congrArg (TopologicalVertex.Continuation.shiftedPairing x x G)
    (sum_legAmplitude_smul_framing g x n)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  rw [h, TopologicalVertex.Continuation.shiftedPairing_comm, ← mul_one
    (TopologicalVertex.Continuation.expCoeff (fun k => -x k) n),
    TopologicalVertex.Continuation.shiftedPairing_expCoeff_mul]
  simp only [neg_mul]

end Homfly.TorusKnot
