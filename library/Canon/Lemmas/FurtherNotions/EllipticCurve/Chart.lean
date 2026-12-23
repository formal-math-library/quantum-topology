import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Smooth.StandardSmooth

/-!
# Affine charts of a Weierstrass curve

For a Weierstrass curve `W` over a ring `R` and `j : Fin 3`, the part of the curve where the `j`-th
homogeneous coordinate does not vanish is the spectrum of `ChartRing W j`.

## Main results

* `FurtherNotions.WeierstrassScheme.chartLift`: algebra maps out of the ring are solutions of the
  equation whose `j`-th coordinate is one.
* `FurtherNotions.WeierstrassScheme.smoothOfRelativeDimension_chart`: if the discriminant is a unit, the
  chart is smooth of relative dimension one.
* `FurtherNotions.WeierstrassScheme.isDomain_chartRing_one`,
  `FurtherNotions.WeierstrassScheme.isDomain_chartRing_two`: over a field the charts `Y ≠ 0` and `Z ≠ 0`
  are integral.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MvPolynomial
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

section Chart

variable {R : Type u} [CommRing R] (W : Projective R) (j : Fin 3)

/-- The relations `W(X, Y, Z) = 0` and `Xⱼ = 1`. -/
def chartRelation : Fin 2 → MvPolynomial (Fin 3) R := ![W.polynomial, X j - 1]

/-- The ring of functions on the part `Xⱼ ≠ 0` of a Weierstrass curve. -/
abbrev ChartRing : Type u := MvPolynomial (Fin 3) R ⧸ Ideal.span (Set.range (chartRelation W j))

/-- The homogeneous coordinates on the part `Xⱼ ≠ 0` of a Weierstrass curve, with `Xⱼ = 1`. -/
def chartCoord (i : Fin 3) : ChartRing W j := Ideal.Quotient.mk _ (X i)

@[simp]
theorem chartCoord_self : chartCoord W j j = 1 :=
  Ideal.Quotient.eq.2 (Ideal.subset_span ⟨1, rfl⟩)

theorem mk_eq_aeval (p : MvPolynomial (Fin 3) R) :
    (Ideal.Quotient.mk _ p : ChartRing W j) = aeval (chartCoord W j) p := by
  have : Ideal.Quotient.mkₐ R _ = aeval (R := R) (chartCoord W j) :=
    MvPolynomial.algHom_ext fun i => (aeval_X (R := R) (chartCoord W j) i).symm
  exact congrArg (fun f => f p) this

theorem equation_iff_aeval {B : Type*} [CommRing B] [Algebra R B] (P : Fin 3 → B) :
    (W⁄B).Equation P ↔ aeval P W.polynomial = 0 := by
  change eval P (Projective.map W (algebraMap R B)).polynomial = 0 ↔ _
  rw [Projective.map_polynomial, eval_map, aeval_def]

/-- The equation of a Weierstrass curve over an algebra. -/
theorem equation_algebra_iff {B : Type*} [CommRing B] [Algebra R B] (P : Fin 3 → B) :
    (W⁄B).Equation P ↔
      P 1 ^ 2 * P 2 + algebraMap R B W.a₁ * P 0 * P 1 * P 2 + algebraMap R B W.a₃ * P 1 * P 2 ^ 2 -
        (P 0 ^ 3 + algebraMap R B W.a₂ * P 0 ^ 2 * P 2 + algebraMap R B W.a₄ * P 0 * P 2 ^ 2 +
          algebraMap R B W.a₆ * P 2 ^ 3) = 0 :=
  Projective.equation_iff P

theorem equation_chartCoord : (W⁄(ChartRing W j)).Equation (chartCoord W j) := by
  rw [equation_iff_aeval, ← mk_eq_aeval]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩)

variable {W j} {B : Type*} [CommRing B] [Algebra R B]

/-- The homomorphism from the ring of functions on the part `Xⱼ ≠ 0` given by a solution `P` of the
equation with `Pⱼ = 1`. -/
def chartLift (P : Fin 3 → B) (hP : (W⁄B).Equation P) (hj : P j = 1) : ChartRing W j →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (aeval P) fun a ha => by
    have : Ideal.span (Set.range (chartRelation W j)) ≤ RingHom.ker (aeval (R := R) P) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (equation_iff_aeval W P).1 hP
      · simp [chartRelation, hj]
    exact this ha

@[simp]
theorem chartLift_chartCoord (P : Fin 3 → B) (hP : (W⁄B).Equation P) (hj : P j = 1) (i : Fin 3) :
    chartLift P hP hj (chartCoord W j i) = P i :=
  aeval_X (R := R) P i

/-- Homomorphisms out of the ring of functions on a chart are determined by their values on the
coordinates. -/
theorem chart_algHom_ext {f g : ChartRing W j →ₐ[R] B}
    (h : ∀ i, f (chartCoord W j i) = g (chartCoord W j i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

theorem equation_algHom (f : ChartRing W j →ₐ[R] B) :
    (W⁄B).Equation fun i => f (chartCoord W j i) :=
  (equation_chartCoord W j).baseChange f

end Chart

section Smooth

variable {R : Type u} [CommRing R] (W : Projective R)

open Algebra

/-- If the Jacobian of a presentation is inverted, the algebra becomes standard smooth. -/
theorem isStandardSmoothOfRelativeDimension_of_jacobian {R S T ι σ : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Finite ι] [Finite σ] (P : PreSubmersivePresentation R S ι σ) [IsLocalization.Away P.jacobian T]
    {n : ℕ} (hn : P.dimension = n) : IsStandardSmoothOfRelativeDimension n R T := by
  let Q := PreSubmersivePresentation.localizationAway T P.jacobian
  have hu : IsUnit (algebraMap S T P.jacobian) := IsLocalization.Away.algebraMap_isUnit _
  let Z : SubmersivePresentation R T (Unit ⊕ ι) (Unit ⊕ σ) :=
    { __ := Q.comp P
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
          PreSubmersivePresentation.localizationAway_jacobian]
        exact hu.mul hu }
  refine Z.isStandardSmoothOfRelativeDimension ?_
  refine (PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension Q P).trans ?_
  rw [hn, show Q.dimension = 0 from Presentation.localizationAway_dimension_zero P.jacobian,
    zero_add]

/-- The part of a chart where a partial derivative does not vanish is smooth. -/
theorem isStandardSmooth_away {j k : Fin 3} (h : k ≠ j) :
    IsStandardSmoothOfRelativeDimension 1 R
      (Localization.Away (aeval (chartCoord W j) (pderiv k W.polynomial))) := by
  let P : PreSubmersivePresentation R (ChartRing W j) (Fin 3) (Fin 2) :=
    .naive ![k, j] (by intro a b; fin_cases a <;> fin_cases b <;> simp [h, h.symm])
  have hP : P.jacobian = aeval (chartCoord W j) (pderiv k W.polynomial) := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    have h0 : P.jacobiMatrix 0 0 = pderiv k W.polynomial := P.jacobiMatrix_apply 0 0
    have h1 : P.jacobiMatrix 1 1 = 1 :=
      (P.jacobiMatrix_apply 1 1).trans (by
        change pderiv j (X j - 1) = 1
        rw [map_sub, pderiv_X_self, pderiv_one, sub_zero])
    have h2 : P.jacobiMatrix 0 1 = 0 :=
      (P.jacobiMatrix_apply 0 1).trans (by
        change pderiv k (X j - 1) = 0
        rw [map_sub, pderiv_X_of_ne h.symm, pderiv_one, sub_zero])
    rw [h0, h1, h2, zero_mul, sub_zero, mul_one]
    exact mk_eq_aeval W j _
  have : IsLocalization.Away P.jacobian
      (Localization.Away (aeval (chartCoord W j) (pderiv k W.polynomial))) := by
    rw [hP]; infer_instance
  refine isStandardSmoothOfRelativeDimension_of_jacobian P ?_
  simp [Presentation.dimension]

/-- On an elliptic curve over a field every point is nonsingular. -/
theorem nonsingular_of_equation {K : Type*} [Field K] (W : Projective K) [W.IsElliptic]
    {P : Fin 3 → K} (hP : W.Equation P) (h0 : P ≠ 0) : W.Nonsingular P := by
  by_cases hz : P 2 = 0
  · have hx : P 0 = 0 := Projective.X_eq_zero_of_Z_eq_zero hP hz
    have hy : P 1 ≠ 0 := fun hy => h0 (funext fun i => by fin_cases i <;> assumption)
    have h : P = P 1 • ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [hx, hz]
    rw [h, Projective.nonsingular_smul _ hy.isUnit]
    exact Projective.nonsingular_zero
  · rw [Projective.nonsingular_of_Z_ne_zero hz, ← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← Projective.equation_of_Z_ne_zero hz]
    exact hP

instance isElliptic_baseChange [W.IsElliptic] (B : Type*) [CommRing B] [Algebra R B] :
    (W⁄B).IsElliptic :=
  inferInstanceAs (Projective.map W (algebraMap R B)).IsElliptic

/-- On a chart of an elliptic curve the partial derivatives in the other coordinates generate the
unit ideal. -/
theorem span_pderiv_eq_top [W.IsElliptic] (j : Fin 3) :
    Ideal.span ((fun k => aeval (chartCoord W j) (pderiv k W.polynomial)) '' {k | k ≠ j}) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field m
  let π : ChartRing W j →ₐ[R] ChartRing W j ⧸ m := Ideal.Quotient.mkₐ R m
  have h0 : ∀ k ≠ j, eval (fun i => π (chartCoord W j i))
      (pderiv k (W⁄(ChartRing W j ⧸ m)).polynomial) = 0 := by
    intro k hk
    have : π (aeval (chartCoord W j) (pderiv k W.polynomial)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨k, hk, rfl⟩))
    change eval _ (pderiv k (Projective.map W (algebraMap R (ChartRing W j ⧸ m))).polynomial) = 0
    rw [Projective.map_polynomial, pderiv_map, eval_map]
    rw [← AlgHom.comp_apply, comp_aeval, aeval_def] at this
    exact this
  have hP := equation_algHom π
  have hj : π (chartCoord W j j) = 1 := by rw [chartCoord_self, map_one]
  have hns := (nonsingular_of_equation _ hP fun h => one_ne_zero (hj.symm.trans (congrFun h j))).2
  have hE := Projective.polynomial_relation (W' := W⁄(ChartRing W j ⧸ m))
    fun i => π (chartCoord W j i)
  rw [show eval _ _ = _ from hP, mul_zero] at hE
  simp only [Projective.polynomialX, Projective.polynomialY, Projective.polynomialZ] at hns hE
  have hE' := hE.symm
  rw [← Fin.sum_univ_three fun i => π (chartCoord W j i) * eval (fun i => π (chartCoord W j i))
      (pderiv i (W⁄(ChartRing W j ⧸ m)).polynomial),
    Finset.sum_eq_single j (fun k _ hk => by rw [h0 k hk, mul_zero]) (by simp), hj, one_mul] at hE'
  have hall : ∀ k, eval (fun i => π (chartCoord W j i))
      (pderiv k (W⁄(ChartRing W j ⧸ m)).polynomial) = 0 := fun k => by
    by_cases hk : k = j
    · rw [hk, hE']
    · exact h0 k hk
  simp [hall] at hns

/-- The charts of an elliptic curve are smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_chart [W.IsElliptic] (j : Fin 3) :
    SmoothOfRelativeDimension 1
      (Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing W j)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine ⟨_, span_pderiv_eq_top W j, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have := isStandardSmooth_away W hk
  rw [CommRingCat.hom_ofHom, ← IsScalarTower.algebraMap_eq]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2 this

end Smooth

section Domain

/-- A chart embeds in every algebra with coordinates that maps back to it. -/
theorem isDomain_chartRing_of_algebra {R : Type u} [CommRing R] (W : Projective R) {A : Type u}
    [CommRing A] [Algebra R A] [IsDomain A] {j : Fin 3} (P : Fin 3 → A) (hP : (W⁄A).Equation P)
    (hj : P j = 1) (g : A →+* ChartRing W j) (hg : ∀ i, g (P i) = chartCoord W j i)
    (hR : ∀ a, g (algebraMap R A a) = algebraMap R _ a) : IsDomain (ChartRing W j) := by
  let g' : A →ₐ[R] ChartRing W j := ⟨g, hR⟩
  have h : g'.comp (chartLift P hP hj) = AlgHom.id R _ := chart_algHom_ext fun i => by
    rw [AlgHom.comp_apply, chartLift_chartCoord]
    exact hg i
  have hinj : Function.Injective (chartLift P hP hj) := fun a b hab => by
    have ha := congrArg (fun f => f a) h
    have hb := congrArg (fun f => f b) h
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at ha hb
    rw [← ha, ← hb, hab]
  exact hinj.isDomain (chartLift P hP hj).toRingHom

/-- The universal point of the affine part of a Weierstrass curve satisfies the equation. -/
theorem equation_coordinateRing {R : Type u} [CommRing R] (W : Projective R) :
    (W⁄W.toAffine.CoordinateRing).Equation
      ![AdjoinRoot.mk _ (Polynomial.C Polynomial.X), AdjoinRoot.root _, 1] := by
  have : AdjoinRoot.mk W.toAffine.polynomial (Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C W.a₁ * Polynomial.X + Polynomial.C W.a₃) * Polynomial.X -
      Polynomial.C (Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
        Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆)) = 0 := AdjoinRoot.mk_self
  simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at this
  have hR (a : R) : algebraMap R W.toAffine.CoordinateRing a = AdjoinRoot.of _ (.C a) := rfl
  rw [equation_algebra_iff]
  simp only [hR, AdjoinRoot.mk_C, Projective.fin3_def_ext]
  linear_combination this

/-- The affine part `Z ≠ 0` of a Weierstrass curve over a domain is integral. -/
instance isDomain_chartRing_two {R : Type u} [CommRing R] [IsDomain R] (W : Projective R) :
    IsDomain (ChartRing W 2) := by
  have hW := (equation_algebra_iff W _).1 (equation_chartCoord W 2)
  let g : W.toAffine.CoordinateRing →+* ChartRing W 2 :=
    AdjoinRoot.lift (Polynomial.aeval (R := R) (chartCoord W 2 0)).toRingHom (chartCoord W 2 1) (by
      simp only [chartCoord_self] at hW
      simp only [WeierstrassCurve.Affine.polynomial, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      linear_combination hW)
  refine isDomain_chartRing_of_algebra W _ (equation_coordinateRing W) rfl g ?_ ?_
  · intro i
    fin_cases i <;> simp [g]
  · intro a
    change g (AdjoinRoot.of _ (Polynomial.C a)) = _
    simp [g]

/-- The coordinate `Y / Z` is not zero on the affine part of a Weierstrass curve. -/
theorem chartCoord_two_one_ne_zero {R : Type u} [CommRing R] [Nontrivial R] (W : Projective R) :
    chartCoord W 2 1 ≠ 0 := by
  intro h
  have h0 := (chartLift_chartCoord (j := 2) _ (equation_coordinateRing W) rfl 1).symm
  rw [h, map_zero] at h0
  refine WeierstrassCurve.Affine.CoordinateRing.YClass_ne_zero (W' := W.toAffine) 0 ?_
  rw [WeierstrassCurve.Affine.CoordinateRing.YClass, Polynomial.C_0, sub_zero]
  exact h0

/-- The equation of a Weierstrass curve in the coordinates `X / Y` and `Z / Y`, as a polynomial in
`X / Y`. -/
def infinityPolynomial {R : Type*} [CommRing R] (W : Projective R) : Polynomial (Polynomial R) :=
  Cubic.toPoly ⟨1, .C W.a₂ * .X, .C W.a₄ * .X ^ 2 - .C W.a₁ * .X,
    .C W.a₆ * .X ^ 3 - .C W.a₃ * .X ^ 2 - .X⟩

theorem irreducible_infinityPolynomial {R : Type*} [CommRing R] [IsDomain R] (W : Projective R) :
    Irreducible (infinityPolynomial W) := by
  have hd : (infinityPolynomial W).degree = 3 := Cubic.degree_of_a_ne_zero' one_ne_zero
  have hm : (infinityPolynomial W).Monic := Cubic.monic_of_a_eq_one'
  refine Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {Polynomial.X})
    ((Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X) ?_ ?_ ?_ ?_
    hm.isPrimitive
  · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
    exact Polynomial.not_isUnit_X ∘ isUnit_of_dvd_one
  · intro n hn
    rw [hd] at hn
    have hn' : n < 3 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton, infinityPolynomial]
    interval_cases n
    · rw [Cubic.coeff_eq_d]
      exact ⟨.C W.a₆ * .X ^ 2 - .C W.a₃ * .X - 1, by ring⟩
    · rw [Cubic.coeff_eq_c]
      exact ⟨.C W.a₄ * .X - .C W.a₁, by ring⟩
    · rw [Cubic.coeff_eq_b]
      exact ⟨.C W.a₂, by ring⟩
  · rw [hd]; decide
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, infinityPolynomial, Cubic.coeff_eq_d,
      Polynomial.X_pow_dvd_iff]
    intro h
    have := h 1 one_lt_two
    simp [Polynomial.coeff_X_pow] at this

/-- The part `Y ≠ 0` of a Weierstrass curve over a field is integral. -/
instance isDomain_chartRing_one {K : Type u} [Field K] (W : Projective K) :
    IsDomain (ChartRing W 1) := by
  have hW := (equation_algebra_iff W _).1 (equation_chartCoord W 1)
  have : IsDomain (AdjoinRoot (infinityPolynomial W)) :=
    AdjoinRoot.isDomain_of_prime (irreducible_infinityPolynomial W).prime
  let g : AdjoinRoot (infinityPolynomial W) →+* ChartRing W 1 :=
    AdjoinRoot.lift (Polynomial.aeval (R := K) (chartCoord W 1 2)).toRingHom (chartCoord W 1 0) (by
      simp only [chartCoord_self] at hW
      simp only [infinityPolynomial, Cubic.toPoly, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        Polynomial.eval₂_one, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
        Polynomial.aeval_X, Polynomial.aeval_C, map_one, map_sub]
      linear_combination -hW)
  refine isDomain_chartRing_of_algebra W (A := AdjoinRoot (infinityPolynomial W))
    ![AdjoinRoot.root _, 1, AdjoinRoot.of _ .X] ?_ rfl g ?_ ?_
  · have : AdjoinRoot.mk (infinityPolynomial W) (Cubic.toPoly ⟨1, .C W.a₂ * .X,
        .C W.a₄ * .X ^ 2 - .C W.a₁ * .X, .C W.a₆ * .X ^ 3 - .C W.a₃ * .X ^ 2 - .X⟩) = 0 :=
      AdjoinRoot.mk_self
    simp only [Cubic.toPoly, map_add, map_sub, map_mul, map_pow, map_one, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C] at this
    have hR (a : K) : algebraMap K (AdjoinRoot (infinityPolynomial W)) a = AdjoinRoot.of _ (.C a) :=
      rfl
    rw [equation_algebra_iff]
    simp only [hR, Projective.fin3_def_ext]
    linear_combination -this
  · intro i
    fin_cases i <;> simp [g]
  · intro a
    change g (AdjoinRoot.of _ (Polynomial.C a)) = _
    simp [g]

end Domain

end FurtherNotions.WeierstrassScheme
