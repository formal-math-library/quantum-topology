/-
The spherical subalgebra of the rank-one double affine Hecke algebra with five parameters.
-/
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.PreservesPolynomials
import Canon.Lemmas.FurtherNotions.RankOneDAHA.RationalFunctions

/-!
# The spherical subalgebra with five parameters

For parameters `(t₁, t₂, t₃, t₄)` with `t₃ + t₃⁻¹` invertible the element
`e = (T₁ + t₃⁻¹) / (t₃ + t₃⁻¹)` of the image `H` of the rank-one double affine Hecke algebra
gives the spherical subalgebra `e H e`. It commutes with `X + X⁻¹`, maps the Laurent polynomials
onto the symmetric ones, and `e H e` acts on these.

## Main definitions

* `FurtherNotions.RankOneDAHA.sphericalIdempotent q t₃ t₄ h`: the element `e`.
* `FurtherNotions.RankOneDAHA.sphericalSubalgebra q t₁ t₂ t₃ t₄ h`: the subalgebra `e H e`.

## Main results

* `FurtherNotions.RankOneDAHA.sphericalSubalgebra_one_one`: at `t₃ = t₄ = 1` it is the spherical
  algebra of the library.
* `FurtherNotions.RankOneDAHA.commute_sphericalIdempotent`: the element `e` commutes with `X + X⁻¹`.
* `FurtherNotions.RankOneDAHA.exists_rationalAction_eq`: the polynomial representation.
* `FurtherNotions.RankOneDAHA.exists_symmetric_rationalAction_eq`: the symmetric one.
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

variable {R : Type*} [CommRing R] [IsDomain R] (q t₁ t₂ t₃ t₄ : Rˣ)
  (h : IsUnit ((t₃ : R) + ↑t₃⁻¹))

/-- The element `(T₁ + t₃⁻¹) / (t₃ + t₃⁻¹)`. -/
def sphericalIdempotent : DifferenceAlgebra R q :=
  ((h.unit⁻¹ : Rˣ) : R) •
    (demazureLusztigOperator q t₃ t₄ + algebraMap R (DifferenceAlgebra R q) ↑t₃⁻¹)

/-- It lies in the image of the double affine Hecke algebra. -/
theorem sphericalIdempotent_mem : sphericalIdempotent q t₃ t₄ h ∈ dahaImage q t₁ t₂ t₃ t₄ :=
  Subalgebra.smul_mem _
    (add_mem (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ _)) _

/-- The spherical subalgebra `e H e` of the image `H` of the rank-one double affine Hecke algebra
with parameters `q, t₁, t₂, t₃, t₄`, for `e = (T₁ + t₃⁻¹) / (t₃ + t₃⁻¹)`. -/
def sphericalSubalgebra : NonUnitalSubalgebra R (DifferenceAlgebra R q) where
  carrier := {x | ∃ a ∈ dahaImage q t₁ t₂ t₃ t₄,
    x = sphericalIdempotent q t₃ t₄ h * a * sphericalIdempotent q t₃ t₄ h}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, by simp [mul_add, add_mul]⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨r • a, Subalgebra.smul_mem _ ha r, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have he := sphericalIdempotent_mem q t₁ t₂ t₃ t₄ h
    exact ⟨a * (sphericalIdempotent q t₃ t₄ h * sphericalIdempotent q t₃ t₄ h) * b,
      mul_mem (mul_mem ha (mul_mem he he)) hb, by simp only [mul_assoc]⟩

/-- The quadratic relation of `T₁`: its inverse is `T₁ - (t₃ - t₃⁻¹)`. -/
theorem demazureLusztigOperator_mul_sub :
    demazureLusztigOperator q t₃ t₄ * (demazureLusztigOperator q t₃ t₄ -
        algebraMap R (DifferenceAlgebra R q) (t₃ - ↑t₃⁻¹)) = 1 ∧
      (demazureLusztigOperator q t₃ t₄ - algebraMap R (DifferenceAlgebra R q) (t₃ - ↑t₃⁻¹)) *
        demazureLusztigOperator q t₃ t₄ = 1 := by
  have hg : toDifferenceAlgebra q (s q) * toDifferenceAlgebra q (s q) =
      (1 : DifferenceAlgebra R q) := by rw [← map_mul, s_mul_s, map_one]
  have h := demazureLusztig_mul t₃ hg
    (coefficient_involution q ((t₃ : R) - ↑t₃⁻¹) ((t₄ : R) - ↑t₄⁻¹))
  have e : ∀ (A : Type _) [Ring A] (a b c d : A), a + b * c * d = a - -b * c * d :=
    fun A _ a b c d => by noncomm_ring
  have eT : demazureLusztigOperator q t₃ t₄ = (t₃ : R) • toDifferenceAlgebra q (s q) -
      toDifferenceAlgebra q (evalX q (-(((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1))) *
        overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero *
        (1 - toDifferenceAlgebra q (s q)) := by
    rw [map_neg, map_neg]
    exact e _ _ _ _ _
  rw [eT]
  exact h

/-- The element `e` is idempotent. -/
theorem sphericalIdempotent_mul_self :
    sphericalIdempotent q t₃ t₄ h * sphericalIdempotent q t₃ t₄ h =
      sphericalIdempotent q t₃ t₄ h := by
  have hq := (demazureLusztigOperator_mul_sub q t₃ t₄).1
  rw [sphericalIdempotent]
  generalize demazureLusztigOperator q t₃ t₄ = D at hq
  have hc : ((h.unit⁻¹ : Rˣ) : R) * ((t₃ : R) + ↑t₃⁻¹) = 1 := h.val_inv_mul
  rw [mul_sub, ← Algebra.commutes, sub_eq_iff_eq_add, map_sub, sub_mul, ← Algebra.smul_def,
    ← Algebra.smul_def] at hq
  rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, hq, ← Algebra.commutes, ← Algebra.smul_def,
    ← map_mul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have ht := t₃.mul_inv
  generalize (1 : DifferenceAlgebra R q) = o
  match_scalars
  · linear_combination ((h.unit⁻¹ : Rˣ) : R) * ↑t₃⁻¹ * hc -
      ((h.unit⁻¹ : Rˣ) : R) * ↑h.unit⁻¹ * ht
  · linear_combination ((h.unit⁻¹ : Rˣ) : R) * hc

omit [IsDomain R] in
/-- An operator of Demazure–Lusztig type plus `t⁻¹` is fixed by the reflection from the left. -/
theorem mul_demazureLusztig_add {A : Type*} [Ring A] [Algebra R A] (t : Rˣ) {g c : A}
    (hg : g * g = 1) (hc : g * c * g + c = -algebraMap R A (t - ↑t⁻¹)) :
    g * ((t : R) • g - c * (1 - g) + algebraMap R A ↑t⁻¹) =
      (t : R) • g - c * (1 - g) + algebraMap R A ↑t⁻¹ := by
  have h1 : g * c = -algebraMap R A (t - ↑t⁻¹) * g - c * g := by
    rw [← hc, ← sub_mul, add_sub_cancel_right, mul_assoc, hg, mul_one]
  rw [mul_add, mul_sub, mul_smul_comm, hg, ← mul_assoc, h1, map_sub, Algebra.smul_def,
    Algebra.smul_def, ← Algebra.commutes]
  generalize algebraMap R A (t : R) = a
  generalize algebraMap R A ↑t⁻¹ = b
  have h2 : ∀ x : A, x * g * (1 - g) = x * g - x := fun x => by
    rw [mul_sub, mul_one, mul_assoc, hg, mul_one]
  rw [sub_mul, h2, h2]
  noncomm_ring

/-- The idempotent is fixed by `s` from the left. -/
theorem s_mul_sphericalIdempotent : toDifferenceAlgebra q (s q) * sphericalIdempotent q t₃ t₄ h =
    sphericalIdempotent q t₃ t₄ h := by
  have hg : toDifferenceAlgebra q (s q) * toDifferenceAlgebra q (s q) =
      (1 : DifferenceAlgebra R q) := by rw [← map_mul, s_mul_s, map_one]
  have h1 := mul_demazureLusztig_add t₃ hg
    (coefficient_involution q ((t₃ : R) - ↑t₃⁻¹) ((t₄ : R) - ↑t₄⁻¹))
  have e : ∀ (A : Type _) [Ring A] (a b c d : A), a + b * c * d = a - -b * c * d :=
    fun A _ a b c d => by noncomm_ring
  have eT : demazureLusztigOperator q t₃ t₄ = (t₃ : R) • toDifferenceAlgebra q (s q) -
      toDifferenceAlgebra q (evalX q (-(((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1))) *
        overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero *
        (1 - toDifferenceAlgebra q (s q)) := by
    rw [map_neg, map_neg]
    exact e _ _ _ _ _
  rw [sphericalIdempotent, eT, mul_smul_comm, h1]

/-- The idempotent fixes `1 + s` from the left. -/
theorem sphericalIdempotent_mul_one_add_s :
    sphericalIdempotent q t₃ t₄ h * (1 + toDifferenceAlgebra q (s q)) =
      1 + toDifferenceAlgebra q (s q) := by
  have hg : toDifferenceAlgebra q (s q) * (1 + toDifferenceAlgebra q (s q)) =
      1 + toDifferenceAlgebra q (s q) := by
    rw [mul_add, mul_one, ← map_mul, s_mul_s, map_one, add_comm]
  rw [sphericalIdempotent, smul_mul_assoc, add_mul, demazureLusztigOperator, add_mul,
    smul_mul_assoc, hg, mul_assoc _ (1 - _), sub_mul, one_mul, hg, sub_self, mul_zero, add_zero,
    ← Algebra.smul_def, ← add_smul, smul_smul]
  exact (congrArg (· • (1 + toDifferenceAlgebra q (s q))) h.val_inv_mul).trans (one_smul R _)

/-- At `t₃ = t₄ = 1` the idempotent is `(1 + s) / 2`. -/
theorem sphericalIdempotent_one_one [Algebra ℚ R] (h : IsUnit (((1 : Rˣ) : R) + ↑(1 : Rˣ)⁻¹)) :
    sphericalIdempotent q 1 1 h = toDifferenceAlgebra q (symmetrizer q) := by
  have h1 : (h.unit : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [IsUnit.unit_spec, inv_one, Units.val_one, ← map_one (algebraMap ℚ R), ← map_add, ← map_mul]
    norm_num
  have h2 : ((h.unit⁻¹ : Rˣ) : R) = algebraMap ℚ R (1 / 2) := by
    rw [← mul_one ((h.unit⁻¹ : Rˣ) : R), ← h1, Units.inv_mul_cancel_left]
  rw [sphericalIdempotent, demazureLusztigOperator_one_one, h2, symmetrizer]
  simp [add_comm]

/-- At `t₃ = t₄ = 1` the spherical subalgebra is that of the deformed algebra. -/
theorem sphericalSubalgebra_one_one [Algebra ℚ R] (h : IsUnit (((1 : Rˣ) : R) + ↑(1 : Rˣ)⁻¹)) :
    sphericalSubalgebra q t₁ t₂ 1 1 h = sphericalAlgebra q t₁ t₂ := by
  refine SetLike.ext fun x => ?_
  show (∃ a ∈ dahaImage q t₁ t₂ 1 1, _) ↔ ∃ a ∈ deformedAlgebra q t₁ t₂, _
  rw [sphericalIdempotent_one_one]
  rfl

/-- The operator `T₁` on polynomials, for `f(X) - f(X⁻¹) = (1 - X²) d(X)`. -/
theorem rationalAction_demazureLusztigOperator {f d : R[T;T⁻¹]}
    (hd : f - invert f = (T 0 - T 2) * d) :
    rationalAction q (demazureLusztigOperator q t₃ t₄) (ofPolynomial R f) =
      ofPolynomial R ((t₃ : R) • invert f +
        (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1) * d) := by
  rw [demazureLusztigOperator, map_add, map_smul, map_mul, map_mul, map_sub, map_one,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.sub_apply, Module.End.one_apply, rationalAction_s, ← map_sub, hd,
    rationalAction_overPolynomial, rationalAction_evalX, ← map_mul, ← map_smul, ← map_add]

/-- The operator `T₀` on polynomials, for `f(X) - f(q⁻² X⁻¹) = (q⁻¹ X⁻¹ - q X) d(X)`. -/
theorem rationalAction_affineHeckeOperator {f d : R[T;T⁻¹]}
    (hd : f - polynomialReflection q f = (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) * d) :
    rationalAction q (affineHeckeOperator q t₁ t₂) (ofPolynomial R f) =
      ofPolynomial R ((t₁ : R) • polynomialReflection q f -
        (((q : R) * (t₁ - ↑t₁⁻¹)) • T 1 + ((t₂ : R) - ↑t₂⁻¹) • T 0) * d) := by
  have hr : rationalAction q (toDifferenceAlgebra q (s q * Y q)) (ofPolynomial R f) =
      ofPolynomial R (polynomialReflection q f) := by
    rw [map_mul, map_mul, Module.End.mul_apply, rationalAction_Y, rationalAction_s]
    rfl
  have hu : rationalAction q (overPolynomial q (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)
      (operatorDenominator_ne_zero q)) (ofPolynomial R
        ((((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) * d)) = ofPolynomial R d :=
    rationalAction_overPolynomial q (operatorDenominator_ne_zero q) d
  rw [affineHeckeOperator]
  generalize toDifferenceAlgebra q (s q * Y q) = g at hr
  rw [map_sub, map_smul, map_mul, map_mul, map_sub, map_one,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.sub_apply, Module.End.one_apply, hr, ← map_sub, hd, hu, rationalAction_evalX,
    ← map_mul, ← map_smul, ← map_sub]

/-- The image of the double affine Hecke algebra preserves the Laurent polynomials: this is its
polynomial representation. -/
theorem exists_rationalAction_eq {a : DifferenceAlgebra R q} (ha : a ∈ dahaImage q t₁ t₂ t₃ t₄)
    (f : R[T;T⁻¹]) : ∃ g, rationalAction q a (ofPolynomial R f) = ofPolynomial R g := by
  induction ha using Algebra.adjoin_induction generalizing f with
  | mem a ha =>
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨T 1 * f, by rw [X, ← evalX_T, rationalAction_evalX, ← map_mul]⟩
    · exact ⟨T (-1) * f, by rw [Xinv, ← evalX_T, rationalAction_evalX, ← map_mul]⟩
    · obtain ⟨d, hd⟩ := dvd_sub_invert f
      exact ⟨_, rationalAction_demazureLusztigOperator q t₃ t₄ hd⟩
    · obtain ⟨d, hd⟩ := denominator_dvd_sub_polynomialReflection q f
      exact ⟨_, rationalAction_affineHeckeOperator q t₁ t₂ hd⟩
  | algebraMap r => exact ⟨r • f, by rw [AlgHom.commutes, map_smul]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha f
    obtain ⟨g', hg'⟩ := hb f
    exact ⟨g + g', by rw [map_add, LinearMap.add_apply, hg, hg', map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := hb f
    obtain ⟨g', hg'⟩ := ha g
    exact ⟨g', by rw [map_mul, Module.End.mul_apply, hg, hg']⟩

/-- The idempotent maps every Laurent polynomial to a symmetric one and fixes the symmetric ones. -/
theorem rationalAction_sphericalIdempotent (f : R[T;T⁻¹]) :
    (∃ g, invert g = g ∧ rationalAction q (sphericalIdempotent q t₃ t₄ h) (ofPolynomial R f) =
      ofPolynomial R g) ∧
    (invert f = f → rationalAction q (sphericalIdempotent q t₃ t₄ h) (ofPolynomial R f) =
      ofPolynomial R f) := by
  obtain ⟨d, hd⟩ := dvd_sub_invert f
  have he : rationalAction q (sphericalIdempotent q t₃ t₄ h) (ofPolynomial R f) =
      ofPolynomial R (((h.unit⁻¹ : Rˣ) : R) • ((t₃ : R) • invert f +
        (((t₃ : R) - ↑t₃⁻¹) • T 0 + ((t₄ : R) - ↑t₄⁻¹) • T 1) * d + ((t₃⁻¹ : Rˣ) : R) • f)) := by
    rw [sphericalIdempotent, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
      rationalAction_demazureLusztigOperator q t₃ t₄ hd, AlgHom.commutes,
      map_smul (ofPolynomial R) ((h.unit⁻¹ : Rˣ) : R), map_add _ (_ + _), map_smul _ _ f]
    rfl
  have hTT : (T 2 : R[T;T⁻¹]) * T (-2) = 1 := by rw [← T_add]; simp
  have hdi : invert d = T 2 * d := by
    have h1 := congrArg invert hd
    have h2 : invert (invert f) = f := invert.left_inv f
    rw [map_sub, map_mul, map_sub, invert_T, invert_T, h2, neg_zero, T_zero] at h1
    refine mul_left_cancel₀ (T_zero_sub_T_two_ne_zero (R := R)) ?_
    rw [T_zero] at hd ⊢
    linear_combination T 2 * h1 + T 2 * hd - invert d * hTT
  refine ⟨⟨_, ?_, he⟩, fun hf => ?_⟩
  · have h2 : invert (invert f) = f := invert.left_inv f
    have hT1 : (T (-1) : R[T;T⁻¹]) * T 2 = T 1 := by rw [← T_add]; norm_num
    rw [map_smul]
    congr 1
    simp only [map_add, map_mul, invert_T, invert_C, h2, hdi, smul_eq_C_mul, T_zero, mul_one,
      map_sub] at hd ⊢
    linear_combination (C (t₃ : R) - C ((t₃⁻¹ : Rˣ) : R)) * hd +
      (C (t₄ : R) - C ((t₄⁻¹ : Rˣ) : R)) * d * hT1
  · have hd0 : d = 0 := by
      rw [hf, sub_self] at hd
      exact (mul_eq_zero.1 hd.symm).resolve_left T_zero_sub_T_two_ne_zero
    rw [he, hd0, hf, mul_zero, add_zero, ← add_smul, smul_smul]
    exact congrArg _ ((congrArg (· • f) h.val_inv_mul).trans (one_smul R f))

/-- The idempotent commutes with `X + X⁻¹`. -/
theorem commute_sphericalIdempotent :
    Commute (toDifferenceAlgebra q (X q) + toDifferenceAlgebra q (Xinv q))
      (sphericalIdempotent q t₃ t₄ h) := by
  let E := (toDifferenceAlgebra (R := R) q).comp (evalX q)
  have hp : toDifferenceAlgebra q (X q) + toDifferenceAlgebra q (Xinv q) = E (T 1 + T (-1)) := by
    rw [map_add]
    exact (congrArg₂ (· + ·) (congrArg _ (evalX_T q 1)) (congrArg _ (evalX_T q (-1)))).symm
  have hs : Commute (E (T 1 + T (-1))) (toDifferenceAlgebra q (s q)) := by
    have h1 := evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (T 1 + T (-1) : R[T;T⁻¹])
    rw [map_add, invert_T, invert_T, neg_neg, add_comm (T (-1))] at h1
    exact (map_mul (toDifferenceAlgebra q) _ _).symm.trans
      ((congrArg _ h1).trans (map_mul (toDifferenceAlgebra q) _ _))
  have hE : ∀ f, Commute (E (T 1 + T (-1))) (E f) := fun f => (Commute.all _ f).map E
  obtain ⟨hud, hdu⟩ :=
    toDifferenceAlgebra_evalX_mul_overPolynomial q (T 0 - T 2 : R[T;T⁻¹]) T_zero_sub_T_two_ne_zero
  have hu : Commute (E (T 1 + T (-1))) (overPolynomial q (T 0 - T 2) T_zero_sub_T_two_ne_zero) :=
    Commute.units_inv_right (u := ⟨_, _, hdu, hud⟩) (hE _)
  rw [hp]
  exact (((hs.smul_right _).add_right (((hE _).mul_right hu).mul_right
    ((Commute.one_right _).sub_right hs))).add_right (Algebra.commutes _ _).symm).smul_right _

/-- The spherical subalgebra acts on the symmetric Laurent polynomials: this is its symmetric
polynomial representation. -/
theorem exists_symmetric_rationalAction_eq {a : DifferenceAlgebra R q}
    (ha : a ∈ sphericalSubalgebra q t₁ t₂ t₃ t₄ h) {f : R[T;T⁻¹]} (hf : invert f = f) :
    ∃ g, invert g = g ∧ rationalAction q a (ofPolynomial R f) = ofPolynomial R g := by
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨g, hg⟩ := exists_rationalAction_eq q t₁ t₂ t₃ t₄ hb f
  obtain ⟨g', hg', e⟩ := (rationalAction_sphericalIdempotent q t₃ t₄ h g).1
  exact ⟨g', hg', by rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    (rationalAction_sphericalIdempotent q t₃ t₄ h f).2 hf, hg, e]⟩

end FurtherNotions.RankOneDAHA

end
