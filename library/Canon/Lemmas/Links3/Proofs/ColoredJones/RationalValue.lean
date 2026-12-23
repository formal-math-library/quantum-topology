import Canon.Lemmas.Checks.ColouredJones.PrintedFormulas
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.VolumeConjecture.Modularity.Proofs.StatementAssembly

/-!
# The values of the coloured Jones polynomials at the rational numbers

For a knot `K` in the 3-sphere and a rational number `x` with denominator `N`, some proofs use the
value `VolumeConjecture.ModularityAux.jonesValue K x` of the coloured Jones polynomial of `K` in
colour `N` at the root of unity `q = exp (2πix)`. For every braid word that presents `K`, it is the
official value `ColoredJones.coloredJonesPolynomialAt` of the word at `r = exp (2πix/4)`, where
`q = r⁴`, and every knot is presented by a braid word.

## Main results

* `Published3.Links.RationalValue.jonesValue_eq_coloredJonesPolynomialAt`: a knot with a given braid
  word.
* `Published3.Links.RationalValue.exists_forall_jonesValue_eq`: any knot.
-/

open Complex LaurentPolynomial VolumeConjecture.ModularityAux
open scoped Manifold Real

namespace Published3.Links.RationalValue

/-- The value at `r = z ≠ 0` of the element of `ℚ(r)` that a Laurent polynomial with integer
coefficients gives at `T = r` is the value of the Laurent polynomial at `T = z`. -/
theorem eval_eval₂_X (P : ℤ[T;T⁻¹]) (z : ℂ) (hz : z ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) z
        (eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) P) =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 z hz) P := by
  obtain ⟨n, g, hg⟩ := exists_T_pow P
  have h (S : Type) [CommRing S] (u : Sˣ) : eval₂ (Int.castRingHom S) u P * (u : S) ^ n =
      Polynomial.eval₂ (Int.castRingHom S) (u : S) g := by
    rw [← eval₂_toLaurent, hg, map_mul, eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val]
  have hX := h (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)
  have hz' := h ℂ (Units.mk0 z hz)
  rw [Units.val_mk0] at hX hz'
  have hg' : Polynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) RatFunc.X g =
      algebraMap _ _ (g.map (Int.castRingHom ℚ)) := by
    refine RingHom.congr_fun (f := Polynomial.eval₂RingHom (Int.castRingHom (RatFunc ℚ)) RatFunc.X)
      (g := (algebraMap _ _).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))) ?_ g
    refine Polynomial.ringHom_ext (fun a => ?_) ?_ <;> simp
  generalize eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) P = x at *
  rw [hg', ← RatFunc.algebraMap_X, ← map_pow] at hX
  have hden := (RatFunc.denom_dvd (pow_ne_zero n Polynomial.X_ne_zero)).2
    ⟨g.map (Int.castRingHom ℚ), by
      rw [← hX, mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero n
        Polynomial.X_ne_zero))]⟩
  have hne : Polynomial.eval₂ (algebraMap ℚ ℂ) z x.denom ≠ 0 := fun h0 => pow_ne_zero n hz <| by
    simpa using Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) z hden h0
  have key := congrArg (RatFunc.eval (algebraMap ℚ ℂ) z) hX
  rw [RatFunc.eval_mul _ _ hne (by rw [RatFunc.denom_algebraMap]; simp),
    RatFunc.eval_algebraMap, RatFunc.eval_algebraMap] at key
  refine mul_right_cancel₀ (pow_ne_zero n hz) (Eq.trans ?_ hz'.symm)
  simpa [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp _) (Int.castRingHom ℂ)]
    using key

/-- **Values at rational numbers.** If a braid word presents the knot `K`, then the value of `K` at
a rational number `x` is the official value of the word at `r = exp (2πix/4)`, in the colour that is
the denominator of `x`. -/
theorem jonesValue_eq_coloredJonesPolynomialAt
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K) (x : ℚ) :
    jonesValue K x =
      ColoredJones.coloredJonesPolynomialAt x.den m w (exp (2 * π * I * x / 4)) := by
  rw [ColoredJones.coloredJonesPolynomialAt,
    Checks.ColouredJones.coloredJonesPolynomial_eq_eval₂_ofLink h hK x.den_nz,
    eval_eval₂_X _ _ (exp_ne_zero _), jonesValue]

/-- Every knot is presented by a braid word that gives its values at all rational numbers. -/
theorem exists_forall_jonesValue_eq
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀ ∧ K₀.toSphere.IsotopicB K ∧
        ∀ x : ℚ, jonesValue K x =
          ColoredJones.coloredJonesPolynomialAt x.den m w (exp (2 * π * I * x / 4)) :=
  let ⟨m, w, K₀, h, hK, _⟩ := ColoredJones.exists_isClosure_invert_ofLink K
  ⟨m, w, K₀, h, hK, jonesValue_eq_coloredJonesPolynomialAt h hK⟩

end Published3.Links.RationalValue
