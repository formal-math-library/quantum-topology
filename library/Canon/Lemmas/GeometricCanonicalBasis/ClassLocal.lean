import Canon.Lemmas.GeometricCanonicalBasis.LineClass
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.UnitEnd

/-!
# Cohomology classes of degree zero

A cohomology class of degree zero vanishes if it vanishes near every point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

/-- A morphism of sheaves is zero if it is zero near every point. -/
theorem AdicSheaf.eq_zero_of_forall_exists {F G : AdicSheaf ℓ X} {f : F ⟶ G}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      (AdicSheaf.pullback ℓ j).map f = 0) : f = 0 := by
  suffices h' : IsZero (image f) by
    rw [← image.fac f, h'.eq_of_tgt (factorThruImage f) 0, zero_comp]
  refine isZero_of_forall_exists fun x => ?_
  obtain ⟨U, j, hj, hx, hf⟩ := h x
  refine ⟨U, j, hj, hx, IsZero.of_mono_eq_zero ((AdicSheaf.pullback ℓ j).map (image.ι f)) ?_⟩
  rw [← cancel_epi ((AdicSheaf.pullback ℓ j).map (factorThruImage f)), ← Functor.map_comp,
    image.fac, hf, comp_zero]

/-- A cohomology class of degree zero vanishes if it vanishes near every point. -/
theorem AdicComplex.eq_zero_of_forall_exists {b : ShiftedHom (constant ℓ X) (constant ℓ X) (0 : ℤ)}
    (h : ∀ x : X, ∃ (U : Scheme.{u}) (j : U ⟶ X), IsOpenImmersion j ∧ x ∈ Set.range j ∧
      pullbackClass j b = 0) : b = 0 := by
  obtain ⟨f, hf⟩ := (bijective_singleFunctor_map _ _).2
    (b ≫ (shiftFunctorZero (AdicComplex ℓ X) ℤ).hom.app (constant ℓ X))
  suffices hf' : f = 0 by
    rw [← cancel_mono ((shiftFunctorZero (AdicComplex ℓ X) ℤ).hom.app _), zero_comp]
    exact hf.symm.trans ((congrArg _ hf').trans (Functor.map_zero _ _ _))
  refine AdicSheaf.eq_zero_of_forall_exists fun x => ?_
  obtain ⟨U, j, hj, hx, hb⟩ := h x
  refine ⟨U, j, hj, hx, (bijective_singleFunctor_map _ _).1 ?_⟩
  have hb' : (pullback ℓ j).map b = 0 := by
    rw [pullbackClass, ← cancel_epi (pullbackConstantIso ℓ j).hom, Iso.hom_inv_id_assoc] at hb
    rw [← cancel_mono (((pullback ℓ j).commShiftIso (0 : ℤ)).hom.app _ ≫
      (shiftFunctor _ (0 : ℤ)).map (pullbackConstantIso ℓ j).hom)]
    simpa [ShiftedHom.map] using hb
  have h₁ : (pullback ℓ j).map ((DerivedCategory.Plus.singleFunctor _ 0).map f) = 0 := by
    refine (congrArg _ hf).trans (((pullback ℓ j).map_comp b _).trans ?_)
    rw [hb', zero_comp]
    rfl
  have h₂ := ((pullbackSingleIso ℓ j 0).hom.naturality f).symm.trans
    ((congrArg (· ≫ _) h₁).trans zero_comp)
  refine (cancel_epi ((pullbackSingleIso ℓ j 0).hom.app _)).1 (h₂.trans ?_)
  rw [Functor.map_zero, comp_zero]

end ComparisonTheorems.GeometricCanonicalBasis
