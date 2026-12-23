/-
The value of the constant-map integral.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Canon.Lemmas.GopakumarVafa.ConstantMap
import Canon.Lemmas.GopakumarVafa.DiscVertex
import Canon.Lemmas.TopologicalVertex.OneLeg.ChernVanishing
import Canon.Lemmas.TopologicalVertex.OneLeg.StableFormula

/-!
# The value of the constant-map integral

At the framing `F = -1` the weights of the framed leg are proportional to `1, 1, -2`, so the stable
formula of the leg gives the one-part amplitude there as triple Hodge integrals, and the classes
above the genus vanish.  Hence the integral of `λ_(g-1)^3` over `M̄_g` is
`|B_2g| |B_(2g-2)| / (2g (2g-2) (2g-2)!)`.

## Main results

* `GopakumarVafa.sum_hodgeNumber_one_part`: the one-part amplitude of weights `1, 1, -2`.
* `GopakumarVafa.hodgeNumber_lambda_cube`: the value.
-/

noncomputable section

namespace GopakumarVafa

open Finset GromovWitten Homfly.TorusKnot TopologicalVertex TopologicalRecursion
open scoped Nat

/-- The disc series commute with a change of coefficients. -/
theorem map_discSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (τ : R) (d : ℕ) :
    PowerSeries.map f (discSeries τ d) = discSeries (f τ) d := by
  have hs : ∀ P : PowerSeries ℚ, PowerSeries.map f (PowerSeries.map (algebraMap ℚ R) P) =
      PowerSeries.map (algebraMap ℚ S) P := fun P => by
    rw [← RingHom.comp_apply, ← PowerSeries.map_comp,
      RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)]
  simp only [discSeries, map_mul, map_prod, ← PowerSeries.rescale_map, sinhc, sinhcInv, hs,
    map_add, map_mul, map_natCast]

/-- The one-part leg at `p_k = -1 / ς(k)` is minus that at `1 / ς(k)` and opposite framing. -/
theorem eval_neg_framedProduct_singleton {K : Type*} [Field K] [Algebra ℚ K] (f : K) (d : ℕ) :
    MvPolynomial.eval (fun j : ℕ => -(varsigma ((j + 1 : ℕ) : K))⁻¹) (framedProduct f [(d : ℤ)]) =
      -MvPolynomial.eval (fun j : ℕ => (varsigma ((j + 1 : ℕ) : K))⁻¹)
        (framedProduct (-f) [(d : ℤ)]) := by
  rw [framedProduct, framedProduct, Int.cast_natCast, vertexOp_apply_one, map_mul,
    MvPolynomial.eval_C, vertexCoeffInt, if_pos (Int.natCast_nonneg d), Int.toNat_natCast,
    vertexCoeff, SymmetricFunction.ringHom_completeOfPowerSum, framedProduct, framedProduct,
    Int.cast_natCast, vertexOp_apply_one, map_mul, MvPolynomial.eval_C, vertexCoeffInt,
    if_pos (Int.natCast_nonneg d), Int.toNat_natCast, vertexCoeff,
    SymmetricFunction.ringHom_completeOfPowerSum, neg_mul f, varsigma_neg (f * (d : K)), inv_neg,
    neg_mul, neg_neg]
  congr 1
  refine SymmetricFunction.completeOfPowerSum_congr (fun k hk => ?_) _
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Nat.sub_add_cancel hk, mul_neg,
    varsigma_neg, neg_mul]

/-- The evaluation of the leg with one part. -/
theorem evalScaled_framedProduct_singleton (F : ℂ) (d : ℕ) :
    evalScaled 1 0 (framedProduct F [(d : ℤ)]) =
      -MvPolynomial.eval (fun j : ℕ => (varsigma ((j + 1 : ℕ) : ℂ))⁻¹)
        (framedProduct (-F) [(d : ℤ)]) := by
  rw [← eval_neg_framedProduct_singleton, evalScaled]
  congr 2
  funext j
  simp [zero_pow j.succ_ne_zero, div_eq_mul_inv]

/-- **The one-part amplitude of weights `1, 1, -2`.** -/
theorem sum_hodgeNumber_one_part {g : ℕ} (hg : 1 ≤ g) {d : ℕ} (hd : 0 < d) :
    (∑ k ∈ range (3 * g + 2), (d : ℚ) ^ k * hodgeNumber g {k}
        (dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2))) *
      (d : ℚ) ^ 2 = (-1) ^ g * (discPoly (1 : ℚ) (2 * g)).eval (d : ℚ) := by
  have h : ∀ g i d, g < i → hodgeNumber g d (MvPolynomial.X i : MvPolynomial ℕ ℚ) = 0 :=
    fun _ _ d hi => hodgeNumber_X_eq_zero hi d
  have hF : (-1 : ℂ) ≠ 0 := by norm_num
  have hF1 : (-1 : ℂ) ≠ 1 := by norm_num
  obtain ⟨σ, hσ⟩ := exists_framedDeck (f := (-1 : ℂ)) hF hF1
  set w : Fin 1 → ℕ+ := fun _ => ⟨d, hd⟩
  have key := OneLeg.coeff_connectedCorrelator_framedLeg_stable h hF hF1 (σ := fun _ => σ) hσ
    (g := g) (n := 0) (by omega) w
  have hw : w = Fin.cons (⟨d, hd⟩ : ℕ+) (fun i : Fin 0 => i.elim0) :=
    funext fun i => by fin_cases i; rfl
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hL : (connectedCorrelator (framedLeg (-1)) w).coeff (2 * (g : ℤ) - 2 + (0 + 1 : ℕ)) =
      -((d : ℂ)⁻¹ * (∏ a ∈ Ico 1 d, ((d : ℂ) + a) / a) * (discPoly (1 : ℂ) (2 * g)).eval (d : ℂ)) := by
    rw [hw, coeff_connectedCorrelator_eq_mul]
    erw [orderedCorrelator_framedLeg hF]
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, ← mul_assoc,
      ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 (PNat.ne_zero _)),
      one_mul, List.ofFn_zero, cumulant, connectedPart]
    simp only [splits, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, dite_true, add_zero, PNat.mk_coe]
    rw [map_sub, map_zero, sub_zero, evalScaled_framedProduct_singleton,
      HahnSeries.coeff_neg, neg_neg,
      show 2 * (g : ℤ) - 2 + ((0 + 1 : ℕ) : ℤ) = ((2 * g : ℕ) : ℤ) - 1 by push_cast; ring,
      coeff_eval_framedProduct_singleton one_ne_zero hd]
    simp only [mul_one]
  have hdisc : OneLeg.discCoeff (-1) d = ∏ a ∈ Ico 1 d, ((d : ℂ) + a) / a := by
    rw [OneLeg.discCoeff, prod_div_distrib, ← Nat.cast_prod]
    congr 1
    · exact prod_congr rfl fun a _ => by ring
    · congr 1
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one.2 hd
      rw [Nat.add_sub_cancel, prod_Ico_id_eq_factorial]
  have hR : flagNumber g ![-1, -1, 1 - (-1 : ℂ)] (fun _ : Fin 1 => -1 / (d : ℂ)) =
      -∑ k ∈ range (3 * g + 2), (d : ℂ) ^ (k + 1) * hodgeNumber g {k}
        (dualHodgePolynomial g (1 : ℂ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2)) := by
    have e : flagNumber g (fun i => (-1 : ℂ) * ![1, 1, -2] i)
        (fun _ : Fin 1 => (-1 : ℂ) * (1 / (d : ℂ))) = _ :=
      flagNumber_smul g (![1, 1, -2] : Fin 3 → ℂ) (fun _ : Fin 1 => 1 / (d : ℂ))
        (c := -1) (by norm_num)
    rw [show (fun i => (-1 : ℂ) * ![1, 1, -2] i) = ![-1, -1, 1 - (-1 : ℂ)] by
        funext i; fin_cases i <;> norm_num,
      show (fun _ : Fin 1 => (-1 : ℂ) * (1 / (d : ℂ))) = fun _ => -1 / (d : ℂ) by
        funext; ring] at e
    rw [e, flagNumber, if_neg (by omega), if_neg (by omega), pow_one,
      ← Fin.sum_univ_eq_sum_range (fun k => (d : ℂ) ^ (k + 1) * hodgeNumber g {k} _)]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul, neg_one_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (3 * g + 1 + 1))) _ _ fun k => ?_
    simp [Fin.prod_univ_three]
  rw [hL, Fin.prod_univ_one] at key
  simp only [w, PNat.mk_coe] at key
  rw [hdisc, hR] at key
  have hP : (∏ a ∈ Ico 1 d, ((d : ℂ) + a) / a) ≠ 0 :=
    prod_ne_zero_iff.2 fun a ha => div_ne_zero
      (by exact_mod_cast (show d + a ≠ 0 by omega))
      (Nat.cast_ne_zero.2 (by have := (mem_Ico.1 ha).1; omega))
  have hsum : ∑ k ∈ range (3 * g + 2), (d : ℂ) ^ (k + 1) * hodgeNumber g {k}
      (dualHodgePolynomial g (1 : ℂ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2)) =
      (d : ℂ) * algebraMap ℚ ℂ (∑ k ∈ range (3 * g + 2), (d : ℚ) ^ k * hodgeNumber g {k}
        (dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2))) := by
    simp only [map_sum, map_mul, map_pow, map_natCast, map_hodgeNumber, map_dualHodgePolynomial,
      map_one, map_neg, map_ofNat, mul_sum, pow_succ]
    exact sum_congr rfl fun k _ => by ring
  have hpoly : (discPoly (1 : ℂ) (2 * g)).eval (d : ℂ) =
      algebraMap ℚ ℂ ((discPoly (1 : ℚ) (2 * g)).eval (d : ℚ)) := by
    rw [← coeff_discSeries, ← coeff_discSeries, ← PowerSeries.coeff_map, map_discSeries, map_one]
  rw [hsum, hpoly, add_zero] at key
  apply (algebraMap ℚ ℂ).injective
  rw [map_mul, map_mul, map_pow, map_natCast, map_pow, map_neg, map_one]
  have hs : ((-1 : ℂ) ^ g) * (-1) ^ g = 1 := by rw [← mul_pow]; simp
  refine mul_left_cancel₀ (mul_ne_zero hP (inv_ne_zero hd0)) ?_
  set S : ℂ := algebraMap ℚ ℂ (∑ k ∈ range (3 * g + 2), (d : ℚ) ^ k * hodgeNumber g {k}
    (dualHodgePolynomial g (1 : ℚ) * dualHodgePolynomial g 1 * dualHodgePolynomial g (-2)))
  set P : ℂ := ∏ a ∈ Ico 1 d, ((d : ℂ) + a) / a
  linear_combination ((-1 : ℂ) ^ g) * key + (P * S * d) * inv_mul_cancel₀ hd0 - (P * S * d) * hs

/-- **The constant-map integral** `∫ λ_(g-1)^3` over `M̄_g`. -/
theorem hodgeNumber_lambda_cube {g : ℕ} (hg : 2 ≤ g) :
    hodgeNumber g 0 (MvPolynomial.X (g - 1) ^ 3 : MvPolynomial ℕ ℚ) =
      |bernoulli (2 * g)| * |bernoulli (2 * g - 2)| /
        (2 * g * (2 * g - 2 : ℕ) * (2 * g - 2)! : ℚ) :=
  hodgeNumber_cube (fun d _ P hi => hodgeNumber_X_mul_eq_zero_of_single
      (fun _ _ d hi => hodgeNumber_X_eq_zero hi d) hi d P) hg
    fun _ hd => sum_hodgeNumber_one_part (by omega) hd

end GopakumarVafa
