/-
Two framed vertices with one leg each, glued over the cycle types.
-/
import Canon.Lemmas.Homfly.TorusKnot.FramedValue
import Canon.Lemmas.Homfly.TorusKnot.FramingPairing
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.Lemmas.TopologicalVertex.Gluing.CharacterGluing

/-!
# Two framed legs glued along one edge

The amplitude at the cycle type `μ` of a leg with framing `f` and values `e k` of the power sums
is the evaluation at `e` of the framed monomial `p_μ`; at `e k = 1 / ς(k)` it is that of the
framed one-leg vertex.  The sum over the partitions of `n` of `(-1)^ℓ(μ) / z_μ` times two
amplitudes with the same framing does not depend on the framing and is the coefficient of `Q^n`
in `exp (-∑ e_k e'_k Q^k / k)`.  At `e = e' = 1 / ς` this is the partition function of the
resolved conifold in positive degrees.

## Main definitions

* `GopakumarVafa.legAmplitude`: the amplitude of one leg.

## Main results

* `GopakumarVafa.legAmplitude_eq_eval_framedProduct`: the amplitude as a framed product.
* `GopakumarVafa.sum_legAmplitude_mul_legAmplitude`: the gluing.
-/

noncomputable section

namespace GopakumarVafa

open Finset MvPolynomial SymmetricFunction Homfly.TorusKnot

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The amplitude of a leg of framing `f` at the cycle type `μ`: the framed monomial at `e`. -/
def legAmplitude (f : F) (e : ℕ → LaurentSeries F) (μ : ℕ →₀ ℕ) : LaurentSeries F :=
  eval (fun j => e (j + 1)) (framing f (monomial μ 1))

/-- The amplitude of a list of parts is the value of the framed product of the parts. -/
theorem legAmplitude_eq_eval_framedProduct {f : F} (hf : f ≠ 0) (e : ℕ → LaurentSeries F)
    {L : List ℕ+} {μ : ℕ →₀ ℕ}
    (hμ : (L.map fun w : ℕ+ => Finsupp.single ((w : ℕ) - 1) 1).sum = μ) :
    legAmplitude f e μ =
      eval (fun j => e (j + 1)) (framedProduct f (L.map fun w : ℕ+ => ((w : ℕ) : ℤ))) := by
  rw [legAmplitude, ← framing_prod_powerSum hf L]
  refine congrArg (eval _) (congrArg (framing f) ?_)
  subst hμ
  induction L with
  | nil => simp
  | cons w L ih =>
    have hp : specializePowerSum
        (fun k => (X (k - 1) : MvPolynomial ℕ (LaurentSeries F))) (powerSum ℚ (w : ℕ)) =
          X ((w : ℕ) - 1) := by
      have h := specializePowerSum_apply_powerSum
        (fun k => (X (k - 1) : MvPolynomial ℕ (LaurentSeries F))) ((w : ℕ) - 1)
      rwa [Nat.sub_add_cancel (show 1 ≤ (w : ℕ) from w.pos)] at h
    simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons]
    rw [← ih, hp, X, monomial_mul, mul_one]

/-- A framed monomial keeps its weight. -/
theorem support_framing_monomial (f : F) (μ : ℕ →₀ ℕ) :
    (framing f (monomial μ (1 : LaurentSeries F))).support ⊆
      cycleTypes (Finsupp.weight partWeight μ) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have : CharZero (LaurentSeries F) :=
    charZero_of_injective_ringHom (HahnSeries.C : F →+* LaurentSeries F).injective
  intro ν hν
  rw [mem_cycleTypes]
  set w := Finsupp.weight partWeight μ
  have h := congrArg (coeff ν) (scaleMap_framing (2 : LaurentSeries F) f (monomial μ 1))
  rw [coeff_scaleMap, scaleMap_monomial, mul_one,
    show (monomial μ ((2 : LaurentSeries F) ^ w) : MvPolynomial ℕ (LaurentSeries F)) =
      (2 : LaurentSeries F) ^ w • monomial μ 1 by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, coeff_smul, smul_eq_mul] at h
  have h2 : ((2 ^ Finsupp.weight partWeight ν : ℕ) : LaurentSeries F) = ((2 ^ w : ℕ) : _) := by
    push_cast
    exact mul_right_cancel₀ (mem_support_iff.1 hν) h
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h2)

/-- The coefficients of a framed exponential are the amplitudes over `z_μ`. -/
theorem centralizer_mul_coeff_framing_cauchyPart (f : F) (e : ℕ → LaurentSeries F) {n : ℕ}
    {μ : ℕ →₀ ℕ} (hμ : μ ∈ cycleTypes n) :
    (cycleTypeCentralizer μ : LaurentSeries F) *
        coeff μ (framing f (cauchyPart e (cycleTypes n))) =
      legAmplitude f e μ := by
  have h1 := hallPairing_framing_left f (monomial μ 1) (cauchyPart e (cycleTypes n))
  rw [hallPairing_monomial, one_mul, hallPairing_cauchyPart] at h1
  · exact h1.symm
  · rw [← mem_cycleTypes.1 hμ]
    exact support_framing_monomial f μ

/-- The signed substitution at `1` on a coefficient. -/
theorem coeff_signedScale_one {L : Type*} [CommRing L] (μ : ℕ →₀ ℕ) (G : MvPolynomial ℕ L) :
    coeff μ (signedScale 1 G) = (-1) ^ Finsupp.degree μ * coeff μ G := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial ν c =>
    rw [signedScale, aeval_monomial, MvPolynomial.algebraMap_eq]
    simp only [one_pow, map_one, one_mul]
    have hneg : ∀ (j k : ℕ), (-(X j : MvPolynomial ℕ L)) ^ k =
        C ((-1) ^ k) * X j ^ k := fun j k => by
      rw [neg_pow, map_pow, map_neg, map_one]
    simp only [hneg, Finsupp.prod_mul, ← map_finsuppProd]
    rw [show (ν.prod fun _ k => (-1 : L) ^ k) = (-1) ^ Finsupp.degree ν by
      rw [Finsupp.degree_apply, Finsupp.prod, prod_pow_eq_pow_sum]]
    rw [← mul_assoc, ← C.map_mul, ← monomial_eq, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

/-- **Gluing two legs with equal framings**: the framing drops out and the sum over the
partitions of `n` is the coefficient of `Q^n` of `exp (-∑ e_k e'_k Q^k / k)`. -/
theorem sum_legAmplitude_mul_legAmplitude (f : F) (e e' : ℕ → LaurentSeries F) (n : ℕ) :
    ∑ μ ∈ cycleTypes n, ((-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹) *
        (legAmplitude f e μ * legAmplitude f e' μ) =
      completeOfPowerSum (fun k => -(e k * e' k)) n := by
  classical
  have hz : ∀ μ, (cycleTypeCentralizer μ : LaurentSeries F) ≠ 0 := fun μ => by
    have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
    have : CharZero (LaurentSeries F) :=
      charZero_of_injective_ringHom (HahnSeries.C : F →+* LaurentSeries F).injective
    exact Nat.cast_ne_zero.2 (cycleTypeCentralizer_pos μ).ne'
  have hcoeff : ∀ (u : ℕ → LaurentSeries F) μ, coeff μ (cauchyPart u (cycleTypes n)) =
      if μ ∈ cycleTypes n then
        (cycleTypeCentralizer μ : LaurentSeries F)⁻¹ * μ.prod (fun j k => u (j + 1) ^ k) else 0 :=
    fun u μ => by
    rw [cauchyPart, coeff_sum]
    simp only [coeff_monomial, sum_ite_eq', Algebra.smul_def, map_inv₀, map_natCast]
  have hsupp : ∀ u : ℕ → LaurentSeries F, (cauchyPart u (cycleTypes n)).support ⊆ cycleTypes n :=
      fun u μ hμ => by
    by_contra h
    exact mem_support_iff.1 hμ (by rw [hcoeff, if_neg h])
  have hfram : ∀ u : ℕ → LaurentSeries F,
      (framing f (cauchyPart u (cycleTypes n))).support ⊆ cycleTypes n := fun u => by
    rw [cauchyPart, map_sum]
    refine (MvPolynomial.support_sum).trans (biUnion_subset.2 fun μ hμ => ?_)
    rw [Algebra.smul_def, ← mul_one (algebraMap ℚ (LaurentSeries F) _ * _), ← smul_eq_mul,
      ← smul_monomial, map_smul]
    refine MvPolynomial.support_smul.trans ?_
    rw [← mem_cycleTypes.1 hμ]
    exact support_framing_monomial f μ
  calc ∑ μ ∈ cycleTypes n,
        ((-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹) *
          (legAmplitude f e μ * legAmplitude f e' μ)
      = hallPairing (framing f (cauchyPart e (cycleTypes n)))
          (signedScale 1 (framing f (cauchyPart e' (cycleTypes n)))) := by
        rw [hallPairing_eq_sum _ _ (hfram e)]
        refine sum_congr rfl fun μ hμ => ?_
        rw [coeff_signedScale_one, ← centralizer_mul_coeff_framing_cauchyPart f e hμ,
          ← centralizer_mul_coeff_framing_cauchyPart f e' hμ]
        field_simp [hz μ]
    _ = hallPairing (cauchyPart e (cycleTypes n)) (signedScale 1 (cauchyPart e' (cycleTypes n))) :=
      hallPairing_framing_signedScale 1 f (cauchyPart e (cycleTypes n))
        (cauchyPart e' (cycleTypes n))
    _ = ∑ μ ∈ (cycleTypes n), (cycleTypeCentralizer μ : LaurentSeries F)⁻¹ *
          μ.prod fun j k => (-(e (j + 1) * e' (j + 1))) ^ k := by
        rw [hallPairing_eq_sum _ _ (hsupp e)]
        refine sum_congr rfl fun μ hμ => ?_
        rw [coeff_signedScale_one, hcoeff, hcoeff, if_pos hμ, if_pos hμ]
        have hp : (μ.prod fun j k => (-(e (j + 1) * e' (j + 1))) ^ k) =
            (-1) ^ Finsupp.degree μ * ((μ.prod fun j k => e (j + 1) ^ k) *
              μ.prod fun j k => e' (j + 1) ^ k) := by
          rw [Finsupp.degree_apply, Finsupp.prod, Finsupp.prod, Finsupp.prod,
            ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
          exact prod_congr rfl fun j _ => by rw [neg_pow, mul_pow]
        rw [hp]
        field_simp [hz μ]
    _ = completeOfPowerSum (fun k => -(e k * e' k)) n := by
        set p : ℕ → LaurentSeries F := fun k => -(e k * e' k) with hp
        have h : eval (fun _ => (1 : LaurentSeries F))
            (completeOfPowerSum (fun k => C (p k) * (X (k - 1) :
              MvPolynomial ℕ (LaurentSeries F))) n) = completeOfPowerSum p n := by
          rw [ringHom_completeOfPowerSum]
          simp
        have hsub : (completeOfPowerSum (fun k => C (p k) * (X (k - 1) :
            MvPolynomial ℕ (LaurentSeries F))) n).support ⊆ (cycleTypes n) := fun μ hμ => by
          have h2 : completeOfPowerSum (fun k => C (p k) * (X (k - 1) :
              MvPolynomial ℕ (LaurentSeries F))) n = aeval (fun j => C (p (j + 1)) *
              (X j : MvPolynomial ℕ (LaurentSeries F)))
              (completeOfPowerSum (fun j => (X (j - 1) : MvPolynomial ℕ ℚ)) n) := by
            rw [map_completeOfPowerSum]
            refine completeOfPowerSum_congr (fun j hj => ?_) _
            rw [aeval_X, Nat.sub_add_cancel hj]
          rw [h2] at hμ
          exact mem_cycleTypes.2 (isWeightedHomogeneous_aeval
            (fun j => (isWeightedHomogeneous_X (LaurentSeries F) partWeight j).C_mul _)
            (isWeightedHomogeneous_completeOfPowerSum n) (mem_support_iff.1 hμ))
        rw [← h, eval_eq, sum_subset hsub fun μ _ hμ => by
          rw [notMem_support_iff.1 hμ, zero_mul]]
        refine sum_congr rfl fun μ hμ => ?_
        have h3 := coeff_completeOfPowerSum_C_mul_X p μ
        rw [mem_cycleTypes.1 hμ] at h3
        rw [h3, Algebra.smul_def, map_inv₀, map_natCast]
        simp [hp]

/-- At `1 / ς(k)` on both legs the coefficient is that of `exp (-∑ Q^k / (k ς(k)^2))`. -/
theorem sum_legAmplitude_inv_varsigma_sq (f : F) (n : ℕ) :
    ∑ μ ∈ cycleTypes n, ((-1) ^ Finsupp.degree μ * (cycleTypeCentralizer μ : LaurentSeries F)⁻¹) *
        legAmplitude f (fun k => (varsigma (k : F))⁻¹) μ ^ 2 =
      completeOfPowerSum (fun k => -((varsigma (k : F))⁻¹) ^ 2) n := by
  simp only [sq]
  exact sum_legAmplitude_mul_legAmplitude f _ _ n

end GopakumarVafa
