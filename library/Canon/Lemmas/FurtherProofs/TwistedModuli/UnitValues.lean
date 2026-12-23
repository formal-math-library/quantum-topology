/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicGeometry.FactorialUnits
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions

/-!
# Values of invertible functions

An invertible function on an open part of the spectrum of a factorial ring is a quotient of two
elements of the ring, so its values are quotients of theirs.

## Main results

* `TwistedModuli.exists_eval_eq_of_isUnit`
-/

open AlgebraicGeometry CategoryTheory Scheme.ValuedPoints StatementNotions StatementNotions.SchemePoints

namespace TwistedModuli

variable {R : Type} [CommRing R] [Algebra ℂ R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- The values of an invertible function on an open subset of the spectrum of a factorial ring are
quotients of the values of two elements of the ring without zeros there. -/
theorem exists_eval_eq_of_isUnit {Y : (Spec (.of R)).Opens} {U : Y.toScheme.Opens}
    {u : Γ(Y.toScheme, U)} (hu : IsUnit u) : ∃ P Q : R,
      ∀ (p : analyticPoints (Over.mk (Y.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))))
        (χ : R →ₐ[ℂ] ℂ), p.1 ≫ Y.ι = Spec.map (CommRingCat.ofHom χ.toRingHom) →
          p ∈ pointsIn U → χ P ≠ 0 ∧ χ Q ≠ 0 ∧ χ Q * evalOrZero u p = χ P := by
  let φ : R ≃+* Γ(Spec (.of R), ⊤) :=
    (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv
  have := φ.toMulEquiv.uniqueFactorizationMonoid inferInstance
  obtain ⟨P, Q, hP, hQ, h⟩ := exists_mul_eq_of_isUnit (X := Spec (.of R)) (W := Y.ι ''ᵁ U) hu
  refine ⟨φ.symm P, φ.symm Q, fun p χ hp hpU => ?_⟩
  have key (a : Γ(Spec (.of R), ⊤)) : evalHom p hpU
      ((Spec (.of R)).presheaf.map (homOfLE (le_top : Y.ι ''ᵁ U ≤ ⊤)).op a) = χ (φ.symm a) := by
    have h1 : Y.ι.appLE ⊤ U le_top ≫ (toHom p).appLE U ⊤ (le_preimage hpU) ≫
        (Scheme.ΓSpecIso (.of ℂ)).hom =
          (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom χ.toRingHom := by
      have h2 : ∀ (f : Spec (.of ℂ) ⟶ Spec (.of R)) (hf : ⊤ ≤ f ⁻¹ᵁ ⊤),
          f = Spec.map (CommRingCat.ofHom χ.toRingHom) → f.appLE ⊤ ⊤ hf ≫
            (Scheme.ΓSpecIso (.of ℂ)).hom =
              (Scheme.ΓSpecIso (.of R)).hom ≫ CommRingCat.ofHom χ.toRingHom := by
        rintro _ hf rfl
        rw [← Scheme.ΓSpecIso_naturality]
        exact congrArg (· ≫ _) (Scheme.Hom.appLE_eq_app _)
      rw [← h2 _ le_top hp, ← Category.assoc]
      exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
    exact (congrArg (evalHom p hpU) (ConcreteCategory.congr_hom
      (Scheme.Opens.ι_appLE Y ⊤ U le_top) a)).symm.trans (ConcreteCategory.congr_hom h1 a)
  have hunit {a : Γ(Spec (.of R), ⊤)} (ha : Y.ι ''ᵁ U ≤ (Spec (.of R)).basicOpen a) :
      χ (φ.symm a) ≠ 0 := by
    have h1 := ((Spec (.of R)).toRingedSpace.isUnit_res_basicOpen a).map
      ((Spec (.of R)).presheaf.map (homOfLE ha).op).hom
    rw [← key]
    exact (((congrArg IsUnit (presheaf_map_map (X := Spec (.of R)) le_top ha a)).mp h1).map
      (evalHom p hpU)).ne_zero
  refine ⟨hunit hP, hunit hQ, ?_⟩
  rw [← key, ← key, ← h, evalOrZero_of_mem _ hpU]
  exact (map_mul _ _ _).symm

end TwistedModuli
