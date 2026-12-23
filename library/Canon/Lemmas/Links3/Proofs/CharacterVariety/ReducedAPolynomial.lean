/-
The A-polynomial of a knot without the factor of the abelian representations.
-/
import Canon.Lemmas.Links3.Proofs.CharacterVariety.APolynomial
import Canon.Published3.Knot.ReducedAPolynomial

/-!
# The reduced A-polynomial

`Canon.CharacterVariety.IsReducedKnotAPolynomial S B` divides the factor `L - 1` out of an
A-polynomial with complex coefficients, `Published3.IsReducedAPolynomial K A` out of one with
integer coefficients. The quotients are the same, because `L - 1` is monic.

## Main results

* `Published3.Links.ReducedAPolynomial.isReducedKnotAPolynomial_iff`: for every knot.
* `Published3.Links.ReducedAPolynomial.isReducedKnotAPolynomial_iff_exists_tube`: for every subset
  of the 3-sphere, by official A-polynomials of groups.
-/

open MvPolynomial Metric
open scoped Manifold Polynomial

namespace Published3.Links.ReducedAPolynomial

/-- The factor `l - 1` is written as `X - 1` over the polynomials in the second variable. -/
theorem toIterated_factor_mul (A : MvPolynomial (Fin 2) ℤ) :
    APolynomial.toIterated (map (Int.castRingHom ℂ) ((X 0 - 1) * A)) =
      (Polynomial.X - 1) * APolynomial.toIterated (map (Int.castRingHom ℂ) A) := by
  simp [APolynomial.toIterated]

/-- The factor `L - 1` is divided out before or after the integer coefficients are read as complex
ones. -/
theorem exists_factor_iff {P : MvPolynomial (Fin 2) ℤ → Prop} {B : ℂ[X][X]} :
    (∃ A, P A ∧ APolynomial.toIterated (map (Int.castRingHom ℂ) A) = (Polynomial.X - 1) * B) ↔
      ∃ A, P ((X 0 - 1) * A) ∧ APolynomial.toIterated (map (Int.castRingHom ℂ) A) = B := by
  have h0 : (Polynomial.X - 1 : ℂ[X][X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℂ[X])).ne_zero
  constructor
  · rintro ⟨A, hA, hB⟩
    have h1 : (Polynomial.X - Polynomial.C 1 : ℤ[X][X]) ∣ APolynomial.toIterated A := by
      rw [← Polynomial.map_dvd_map (Polynomial.mapRingHom (Int.castRingHom ℂ))
        (Polynomial.map_injective _ Int.cast_injective) (Polynomial.monic_X_sub_C 1),
        ← APolynomials.toIterated_map, hB]
      simp
    obtain ⟨Q, hQ⟩ := h1
    have h2 : A = (X 0 - 1) * APolynomial.toIterated.symm Q := by
      apply APolynomial.toIterated.injective
      rw [hQ, map_mul, RingEquiv.apply_symm_apply]
      simp [APolynomial.toIterated]
    refine ⟨APolynomial.toIterated.symm Q, h2 ▸ hA, mul_left_cancel₀ h0 ?_⟩
    rw [← toIterated_factor_mul, ← h2, hB]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨_, hA, toIterated_factor_mul A⟩

/-- **Reduced A-polynomial of a knot.**  The polynomial `B` is an A-polynomial of a knot in the
3-sphere without the factor `L - 1` in the sense of the proofs exactly when it is an official one
with integer coefficients, read as a polynomial in the first variable. -/
theorem isReducedKnotAPolynomial_iff
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {B : ℂ[X][X]} :
    Canon.CharacterVariety.IsReducedKnotAPolynomial K.carrier B ↔
      ∃ A : MvPolynomial (Fin 2) ℤ, IsReducedAPolynomial K A ∧
        APolynomial.toIterated (map (Int.castRingHom ℂ) A) = B :=
  (APolynomials.isKnotAPolynomial_iff K).trans exists_factor_iff

open Canon Canon.SphereThree in
/-- **Reduced A-polynomial of a tame knot.**  The notion of the proofs makes sense for every subset
`S` of the 3-sphere.  It says that `S` is the core of a solid torus such that `B`, multiplied by `L
- 1`, is an official A-polynomial with integer coefficients of the group of the complement with the
longitude and the meridian of the solid torus. -/
theorem isReducedKnotAPolynomial_iff_exists_tube {S : Set SphereThree} {B : ℂ[X][X]} :
    Canon.CharacterVariety.IsReducedKnotAPolynomial S B ↔
      ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
        IsSeifertFramed τ ∧ tubeCore τ = S ∧ ∃ A : MvPolynomial (Fin 2) ℤ,
          IsAPolynomial _ hτ.longitudeClass hτ.meridianClass ((X 0 - 1) * A) ∧
            APolynomial.toIterated (map (Int.castRingHom ℂ) A) = B :=
  APolynomials.isKnotAPolynomial_iff_exists_tube.trans <| exists_congr fun _ => exists_congr
    fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right
      fun _ => exists_factor_iff

end Published3.Links.ReducedAPolynomial
