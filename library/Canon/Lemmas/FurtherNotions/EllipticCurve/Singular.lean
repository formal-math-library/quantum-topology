import Canon.Lemmas.FurtherNotions.EllipticCurve.Points

/-!
# Singular Weierstrass curves are not smooth

At a singular point of a Weierstrass curve the tangent vector in the direction of `Y` does not
extend to second order.

## Main results

* `FurtherNotions.WeierstrassScheme.not_smooth_structureMap`: a Weierstrass curve with a singular point
  is not smooth.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

variable {R : Type u} [CommRing R] (W : Projective R)

/-- A Weierstrass curve with a singular point is not smooth. -/
theorem not_smooth_structureMap [Nontrivial R] {x y : R} (h : W.toAffine.Equation x y)
    (hs : ¬ W.toAffine.Nonsingular x y) : ¬ Smooth (structureMap W) := by
  intro _
  have hsm : Smooth (chart W 1 ≫ structureMap W) := inferInstance
  rw [chart_structureMap, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
  have : Algebra.Smooth R (ChartRing W 2) := RingHom.smooth_algebraMap.1 hsm
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hs
  obtain ⟨hx, hy⟩ : _ ∧ _ := by simpa [h] using hs
  rw [WeierstrassCurve.Affine.equation_iff'] at h
  let B := AdjoinRoot (.X ^ 3 : Polynomial R)
  let t : B := AdjoinRoot.root _
  have ht3 : t ^ 3 = 0 := by
    have := AdjoinRoot.mk_self (f := (.X ^ 3 : Polynomial R))
    rwa [map_pow, AdjoinRoot.mk_X] at this
  have ht2 : t ^ 2 ≠ 0 := by
    intro h0
    have : AdjoinRoot.mk (.X ^ 3 : Polynomial R) (.X ^ 2) = 0 := by
      rwa [map_pow, AdjoinRoot.mk_X]
    rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at this
    exact one_ne_zero ((Polynomial.coeff_X_pow_self 2).symm.trans (this 2 (by decide)))
  let I : Ideal B := Ideal.span {t ^ 2}
  have hI : IsNilpotent I := ⟨2, by
    rw [Ideal.span_singleton_pow, ← pow_mul, show t ^ (2 * 2) = t ^ 3 * t by ring, ht3, zero_mul]
    exact Ideal.span_singleton_eq_bot.2 rfl⟩
  let t' : B ⧸ I := Ideal.Quotient.mk I t
  have ht' : t' ^ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  let P : Fin 3 → B ⧸ I := ![algebraMap R _ x, algebraMap R _ y + t', 1]
  have hP : (W⁄(B ⧸ I)).Equation P := by
    have h' := congrArg (algebraMap R (B ⧸ I)) h
    have hy' := congrArg (algebraMap R (B ⧸ I)) hy
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h' hy'
    rw [equation_algebra_iff]
    simp only [P, Matrix.cons_val]
    linear_combination h' + t' * hy' + ht'
  obtain ⟨f, hf⟩ :=
    Algebra.FormallySmooth.exists_lift (A := ChartRing W 2) I hI (chartLift P hP rfl)
  have hfP (i : Fin 3) : Ideal.Quotient.mk I (f (chartCoord W 2 i)) = P i :=
    (congrArg (fun f => f (chartCoord W 2 i)) hf).trans (chartLift_chartCoord P hP rfl i)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (hfP 0))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
    (Ideal.Quotient.eq.1 ((hfP 1).trans (map_add (Ideal.Quotient.mk I) (algebraMap R B y) t).symm))
  have he := (equation_algebra_iff W _).1 (equation_algHom f)
  have h' := congrArg (algebraMap R B) h
  have hx' := congrArg (algebraMap R B) hx
  have hy' := congrArg (algebraMap R B) hy
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at h' hx' hy'
  rw [chartCoord_self, map_one, sub_eq_iff_eq_add'.1 ha.symm, sub_eq_iff_eq_add'.1 hb.symm] at he
  refine ht2 ?_
  linear_combination he - h' - a * t ^ 2 * hx' - (t + b * t ^ 2) * hy' -
    (2 * b + b ^ 2 * t + algebraMap R B W.a₁ * (a + a * b * t) -
      (3 * algebraMap R B x + algebraMap R B W.a₂) * a ^ 2 * t - a ^ 3 * t ^ 3) * ht3

end FurtherNotions.WeierstrassScheme
