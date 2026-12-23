import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.IsTensorProduct

/-!
# Localisations of integral closures

If the elements of an algebra become integral when multiplied by powers of a unit `h`, the algebra
is the localisation of the integral closure at `h`. We show that this holds for base changes of
integral algebras over a localisation.

## Main results

* `isLocalization_away_integralClosure`, `exists_isIntegral_pow_smul`
-/

open TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If the elements of `B` are integral over `S` up to powers of a unit `h` from `S`, then `B` is a
localisation of the integral closure. -/
theorem isLocalization_away_integralClosure {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    {h : S} (hu : IsUnit (algebraMap S B h)) (hB : ∀ b : B, ∃ m : ℕ, IsIntegral S (h ^ m • b)) :
    IsLocalization.Away (algebraMap S (integralClosure S B) h) B where
  map_units := by
    rintro ⟨_, m, rfl⟩
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    exact hu.pow m
  surj b := by
    obtain ⟨m, hm⟩ := hB b
    refine ⟨⟨⟨_, hm⟩, ⟨_, m, rfl⟩⟩, ?_⟩
    rw [map_pow, ← IsScalarTower.algebraMap_apply, ← map_pow, mul_comm, ← Algebra.smul_def]
    rfl
  exists_of_eq h := ⟨1, by rw [Subtype.ext h]⟩

/-- Let `E` be integral over the localisation of `S` at `h`. Then elements of a base change of `E`
become integral over the new base when multiplied by a power of `h`. -/
theorem exists_isIntegral_pow_smul {S S' E B : Type*} (R : Type*) [CommRing S] [CommRing S']
    [CommRing E] [CommRing B] [CommRing R] [Algebra S S'] [Algebra S E] [Algebra S B] [Algebra S' B]
    [Algebra E B] [IsScalarTower S S' B] [IsScalarTower S E B] [Algebra.IsPushout S S' E B]
    [Algebra S R] [Algebra R E] [IsScalarTower S R E] [Algebra.IsIntegral R E] (h : S)
    [IsLocalization.Away h R] (b : B) : ∃ m : ℕ, IsIntegral S' (h ^ m • b) := by
  obtain ⟨b, rfl⟩ := (Algebra.IsPushout.equiv S S' E B).surjective b
  have key (s : S) {b : B} (hb : IsIntegral S' b) : IsIntegral S' (s • b) := by
    rw [← algebraMap_smul S' s b]
    exact hb.smul _
  induction b with
  | zero => exact ⟨0, by simpa using isIntegral_zero⟩
  | add x y hx hy =>
    obtain ⟨m, hx⟩ := hx
    obtain ⟨n, hy⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [map_add, smul_add]
    refine .add ?_ ?_
    · rw [add_comm, pow_add, mul_smul]
      exact key _ hx
    · rw [pow_add, mul_smul]
      exact key _ hy
  | tmul s e =>
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers h) e (Algebra.IsIntegral.isIntegral (R := R) e)
    have hm' := (hm.map (IsScalarTower.toAlgHom S E B)).tower_top (A := S')
    refine ⟨m, ?_⟩
    rw [Algebra.IsPushout.equiv_tmul, ← mul_smul_comm]
    refine .mul isIntegral_algebraMap ?_
    exact (map_smul (IsScalarTower.toAlgHom S E B) (h ^ m) e) ▸ hm'

end ComparisonTheorems.GeometricCanonicalBasis
