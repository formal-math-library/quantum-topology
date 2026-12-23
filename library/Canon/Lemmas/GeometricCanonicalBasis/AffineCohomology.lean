import Canon.Lemmas.GeometricCanonicalBasis.LineConstant
import Canon.Lemmas.GeometricCanonicalBasis.PointAdic

/-!
# The cohomology of affine spaces

By invariance for lines, the cohomology of an affine space over an algebraically closed field with
coefficients in the constant sheaf is that of a point.

## Main results

* `exists_eq_smul_constant`: the endomorphisms of the constant sheaf of a point.
* `hom_constant_affineSpace`: the cohomology of affine spaces.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

set_option backward.isDefEq.respectTransparency.types false in
/-- The endomorphisms of the constant sheaf on the spectrum of a field are the scalars. -/
theorem exists_eq_smul_constant
    (f : AdicComplex.constant ℓ (Spec (.of k)) ⟶ AdicComplex.constant ℓ (Spec (.of k))) :
    ∃ a : PadicAlgCl ℓ, f = a • 𝟙 _ := by
  let T := Scheme.ProEt.mk (𝟙 (Spec (.of k)))
  have hT : IsTerminal T := MorphismProperty.Over.mkIdTerminal _ _
  let S := DerivedCategory.Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0
  have : (S ⋙ DerivedCategory.Plus.ι).Full :=
    inferInstanceAs (DerivedCategory.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0).Full
  have : S.Full := .of_comp_faithful S DerivedCategory.Plus.ι
  obtain ⟨g, rfl⟩ := S.map_surjective f
  let e := unitHomEquivTerminal hT (SheafOfModules.unit (coefficientSheaf ℓ (Spec (.of k))))
  let a : PadicAlgCl ℓ := (e g).down.1 (default : Spec (.of k))
  have h : g = a • 𝟙 _ := by
    refine e.injective (ULift.down_injective
      ((bijective_eval_adicFunctions ℓ (U := Spec (.of k))).1 ?_))
    exact (mul_one a).symm
  refine ⟨a, ?_⟩
  have : (S ⋙ DerivedCategory.Plus.ι).Linear (PadicAlgCl ℓ) :=
    inferInstanceAs ((DerivedCategory.singleFunctor (AdicSheaf ℓ (Spec (.of k))) 0).Linear _)
  refine DerivedCategory.Plus.ι.map_injective ?_
  rw [h]
  exact ((S ⋙ DerivedCategory.Plus.ι).map_smul _ _).trans
    (congrArg (a • ·) ((S ⋙ DerivedCategory.Plus.ι).map_id _))

/-- The cohomology of an affine space is one-dimensional in degree zero and vanishes in the other
degrees. -/
theorem hom_constant_affineSpace [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) (E : Type u) [Finite E] :
    (∀ n : ℤ, n ≠ 0 → ∀ f : AdicComplex.constant ℓ 𝔸(E; Spec (.of k)) ⟶
      (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)))⟦n⟧, f = 0) ∧
    Module.finrank (PadicAlgCl ℓ) (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)) ⟶
      (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)))⟦(0 : ℤ)⟧) = 1 := by
  let p := 𝔸(E; Spec (.of k)) ↘ Spec (.of k)
  let e (n : ℤ) : (AdicComplex.constant ℓ (Spec (.of k)) ⟶
      (AdicComplex.constant ℓ (Spec (.of k)))⟦n⟧) ≃ₗ[PadicAlgCl ℓ]
      (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)) ⟶
        (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)))⟦n⟧) :=
    (LinearEquiv.ofBijective ((AdicComplex.pullback ℓ p).mapLinearMap _)
      (isFullyFaithfulAt_affineSpace (hasLineInvariance_constant hℓ (𝟙 _) n) _)).trans
        (Linear.homCongr _ (AdicComplex.pullbackConstantIso ℓ p)
          (((AdicComplex.pullback ℓ p).commShiftIso n).app _ ≪≫
            (shiftFunctor _ n).mapIso (AdicComplex.pullbackConstantIso ℓ p)))
  refine ⟨fun n hn f => ?_, ?_⟩
  · rw [← (e n).apply_symm_apply f, constant_hom_shift_eq_zero ℓ hn ((e n).symm f), map_zero]
  · rw [← (e 0).finrank_eq, ← (Linear.homCongr _ (Iso.refl (AdicComplex.constant ℓ (Spec (.of k))))
      ((shiftFunctorZero _ ℤ).symm.app (AdicComplex.constant ℓ (Spec (.of k))))).finrank_eq]
    refine finrank_eq_one (𝟙 _) (fun h => ?_) fun f => ?_
    · exact not_isZero_unit ((Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ 0)
        ((IsZero.iff_id_eq_zero _).2 h)).of_iso (homologySingleIso _ 0).symm)
    · obtain ⟨a, rfl⟩ := exists_eq_smul_constant f
      exact ⟨a, rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
