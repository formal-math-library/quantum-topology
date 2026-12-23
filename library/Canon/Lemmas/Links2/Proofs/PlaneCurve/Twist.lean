import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Assembly.SeriesAlgebra
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Pattern.SchurExpansion
import Canon.Published2.FullCurl

/-!
# The twist of series and the framing operator

A twist of a plane curve multiplies the Schur functions in a series of symmetric functions by powers
of the variable `Q`. These are the framing factors for which the curl on one strand and the first
eigenvalue of the crossing are `1` and the other eigenvalue is `-Q`. So the twist extends the
framing operator on the symmetric functions with coefficients in `ℤ⟦Q⟧` to all series.

## Main definitions

* `Published2.Links.PlaneCurve.toSeries`: a symmetric function with coefficients in `ℤ⟦Q⟧` as a
  series of symmetric functions.

## Main results

* `Published2.Links.PlaneCurve.framingFactor_eq_pow`: the exponents of the twist are those of the
  framing factors.
* `Published2.Links.PlaneCurve.twistSeries_toSeries`: the twist is the framing operator.
* `Published2.Links.PlaneCurve.schurSeries_twistSeries`: on all series the twist multiplies the
  coefficient of each Schur function by its framing factor.
-/

open SkeinStructure.PlaneCurve Published2.FullCurl SymmetricFunction

noncomputable section

namespace Published2.Links.PlaneCurve

/-- **The exponent of the twist is that of the framing factor.** -/
theorem framingFactor_eq_pow {R : Type*} [CommRing R] (b : R) (μ : YoungDiagram) :
    framingFactor 1 1 b μ = b ^ twistExponent μ := by
  rw [framingFactor, one_pow, one_pow, one_mul, one_mul]
  rfl

/-- **The twist multiplies the coefficient of each Schur function in a series by the framing
factor.** -/
theorem schurSeries_twistSeries (μ : YoungDiagram) (G : PowerSeries (MvPolynomial ℕ ℤ)) :
    schurSeries μ (twistSeries G) = framingFactor 1 1 PowerSeries.X μ * schurSeries μ G := by
  rw [SkeinStructure.PlaneCurve.schurSeries_twistSeries, framingFactor_eq_pow]

/-- A symmetric function with coefficients in `ℤ⟦Q⟧`, as a series of symmetric functions. -/
def toSeries : MvPolynomial ℕ (PowerSeries ℤ) →+* PowerSeries (MvPolynomial ℕ ℤ) :=
  MvPolynomial.eval₂Hom (PowerSeries.map (Int.castRingHom _)) fun i => PowerSeries.C (.X i)

/-- The Schur functions with coefficients in `ℤ⟦Q⟧` are the constant series. -/
theorem toSeries_schur (μ : YoungDiagram) :
    toSeries (schur _ μ) = PowerSeries.C (schur ℤ μ) := by
  have h0 : PowerSeries.C (complete ℤ ((0 : ℕ) : ℤ)) = 1 := by simp [complete]
  have hX : ∀ j : ℕ, complete ℤ ((j + 1 : ℕ) : ℤ) = MvPolynomial.X j := fun j => by
    rw [complete, if_neg (by omega), if_neg (by omega)]
    simp
  refine (JacobiTrudi.map_schur toSeries (h := fun k => PowerSeries.C (complete ℤ (k : ℤ))) h0
    (fun j => ?_) μ le_rfl).trans (JacobiTrudi.map_schur PowerSeries.C h0
    (fun j => (congrArg PowerSeries.C (hX j)).symm) μ le_rfl).symm
  exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (congrArg PowerSeries.C (hX j)).symm

/-- The coefficients of the Schur functions in the series. -/
theorem schurSeries_toSeries (μ : YoungDiagram) (F : MvPolynomial ℕ (PowerSeries ℤ)) :
    schurSeries μ (toSeries F) = (schurBasis _).repr F μ := by
  classical
  obtain ⟨c, rfl⟩ := (schurBasis (PowerSeries ℤ)).repr.symm.surjective F
  rw [LinearEquiv.apply_symm_apply]
  induction c using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    exact PowerSeries.ext fun l => by simp [schurSeries]
  | add c d hc hd => rw [map_add, map_add, schurSeries_add, hc, hd, Finsupp.add_apply]
  | single ν a =>
    rw [Module.Basis.repr_symm_single, schurBasis_apply, MvPolynomial.smul_eq_C_mul, map_mul,
      toSeries_schur, toSeries, MvPolynomial.eval₂Hom_C, schurSeries_map_mul_C, ← schurBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

/-- The framing operator multiplies the coefficient of each Schur function by its framing
factor. -/
theorem coord_framingOperator {R : Type*} [CommRing R] (u a b : R) (μ : YoungDiagram) :
    (schurBasis R).coord μ ∘ₗ framingOperator u a b =
      framingFactor u a b μ • (schurBasis R).coord μ := by
  classical
  refine (schurBasis R).ext fun ν => ?_
  rw [LinearMap.comp_apply, framingOperator, Module.Basis.constr_basis, ← schurBasis_apply,
    map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · rw [smul_zero, smul_zero]

/-- **The twist is the framing operator.** -/
theorem twistSeries_toSeries (F : MvPolynomial ℕ (PowerSeries ℤ)) :
    twistSeries (toSeries F) = toSeries (framingOperator 1 1 PowerSeries.X F) :=
  ext_schurSeries fun μ => by
    rw [schurSeries_twistSeries, schurSeries_toSeries, schurSeries_toSeries]
    exact (LinearMap.congr_fun (coord_framingOperator 1 1 PowerSeries.X μ) F).symm

end Published2.Links.PlaneCurve

end
