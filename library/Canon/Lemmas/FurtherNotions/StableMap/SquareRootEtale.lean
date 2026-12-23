import Canon.Lemmas.FurtherNotions.StableMap.SquareRoot
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Étale square roots

## Main results

* `FurtherNotions.StableMap.SqrtAlgebra.etale`: adjoining a square root of a unit is étale if two is a
  unit.
* `FurtherNotions.StableMap.SqrtAlgebra.etale_map`: the extension of an étale map is étale.
-/

open CategoryTheory AlgebraicGeometry Polynomial
open scoped QuadraticAlgebra

universe u

namespace FurtherNotions.StableMap.SqrtAlgebra

variable {k P Q : Type u} [CommRing k] [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q]

/-- Adjoining a square root of a unit is étale if two is a unit. -/
theorem etale (h2 : IsUnit (2 : P)) {c : P} (hc : IsUnit c) :
    Algebra.Etale P (SqrtAlgebra P c) := by
  obtain ⟨t, ht⟩ := h2.exists_right_inv
  obtain ⟨v, hv⟩ := hc.exists_right_inv
  let S : StandardEtalePair P :=
    { f := X ^ 2 - C c
      monic_f := monic_X_pow_sub_C c two_ne_zero
      g := 1
      cond := ⟨C (t * v) * X, -C v, 0, by
        have ht' : 2 * C t = (1 : P[X]) := by rw [← C_ofNat, ← C_mul, ht, C_1]
        have hv' : C c * C v = 1 := by rw [← C_mul, hv, C_1]
        rw [derivative_sub, derivative_X_pow, derivative_C, C_mul, pow_zero, Nat.cast_ofNat,
          C_ofNat]
        linear_combination C v * X ^ 2 * ht' + hv'⟩ }
  have hω : S.HasMap (ω : SqrtAlgebra P c) := ⟨by
    simp [S, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap], by simp [S]⟩
  have hX : S.X * S.X = c • 1 + (0 : P) • S.X := by
    have h : aeval S.X (X ^ 2 - C c) = 0 := S.hasMap_X.1
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, pow_two] at h
    rw [h, zero_smul, add_zero, Algebra.smul_def, mul_one]
  exact .of_equiv (AlgEquiv.ofAlgHom (S.lift ω hω) (QuadraticAlgebra.lift ⟨S.X, hX⟩)
    (QuadraticAlgebra.algHom_ext (by simp)) (S.hom_ext (by simp)))

/-- The extension of an étale map is étale. -/
theorem etale_map (f : P →ₐ[k] Q) (hf : f.toRingHom.Etale) {b : P} {c u : Q}
    (h : f b = c * u ^ 2) (hu : IsUnit u) : (map f h).toRingHom.Etale := by
  have hf' : Etale (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 hf
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 (MorphismProperty.of_isPullback
    (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_map f h hu)).flip hf')

end FurtherNotions.StableMap.SqrtAlgebra
