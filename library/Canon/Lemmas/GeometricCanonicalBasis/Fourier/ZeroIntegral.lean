import Canon.Lemmas.GeometricCanonicalBasis.Fourier.CoreflectionFunctor
import Canon.Lemmas.GeometricCanonicalBasis.Fourier.StoutFibre
import Canon.Lemmas.GeometricCanonicalBasis.FrameFunctor

/-!
# The coreflection onto the complexes with zero integral

The complexes on the affine line over `X` whose direct image with compact support on `X` is zero
form a coreflective subcategory. The direct image along the zero section, followed by the
coreflection, has a left inverse and is full on morphisms of degree `n` between two complexes
without morphisms of degree `n - 1`.

## Main results

* `ConstructibleComplex.exists_coreflection`: the coreflection.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- Shifts commute with shifts. -/
@[implicit_reducible]
def commShiftShiftFunctor {C A : Type*} [Category* C] [AddCommMonoid A] [HasShift C A] (n : A) :
    (shiftFunctor C n).CommShift A where
  commShiftIso a := (shiftFunctorComm C n a).symm
  commShiftIso_zero := by
    ext X
    rw [Iso.symm_hom, Functor.CommShift.isoZero_hom_app,
      ← cancel_epi ((shiftFunctorComm C n 0).hom.app X), Iso.hom_inv_id_app,
      shiftFunctorComm_zero_hom_app]
    simp [← Functor.map_comp_assoc]
  commShiftIso_add a b := by
    ext X
    rw [Iso.symm_hom, Functor.CommShift.isoAdd_hom_app,
      ← cancel_epi ((shiftFunctorComm C n (a + b)).hom.app X), Iso.hom_inv_id_app]
    have := shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app n a b X
    rw [reassoc_of% this]
    simp [← Functor.map_comp_assoc]

instance {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y)
    [KeepsConstructible F] [F.Full] : (restrictConstructible F).Full :=
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ F) _).Full

namespace ConstructibleComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]
  {X : Scheme.{u}} [IsOfFiniteType k X] [NoetherianSpace X] [NoetherianSpace (AffineLine X)]

variable (ℓ k X) in
/-- The coreflection `R` onto the complexes with zero integral, and a left inverse `T` of the
composition of the direct image along the zero section with `R`. -/
theorem exists_coreflection :
    ∃ (R : ConstructibleComplex ℓ (AffineLine X) ⥤ (zeroIntegral ℓ k X).FullSubcategory)
      (_ : (zeroIntegral ℓ k X).ι ⊣ R) (_ : R.CommShift ℤ) (_ : R.Additive)
      (_ : R.Linear (PadicAlgCl ℓ))
      (T : (zeroIntegral ℓ k X).FullSubcategory ⥤ ConstructibleComplex ℓ X)
      (_ : T.CommShift ℤ) (_ : T.Additive) (_ : T.Linear (PadicAlgCl ℓ)),
      IsFullFrom (restrictConstructible (AdicComplex.pushforward ℓ (lineZero X)) ⋙ R) ∧ Nonempty
        ((restrictConstructible (AdicComplex.pushforward ℓ (lineZero X)) ⋙ R) ⋙ T ≅ 𝟭 _) := by
  have := isLeftAdjoint_kernel_ι (lineAdj ℓ k X)
  let adj := Adjunction.ofIsLeftAdjoint (zeroIntegral ℓ k X).ι
  let _ := adj.rightAdjointCommShift ℤ
  let _ := commShiftShiftFunctor (C := ConstructibleComplex ℓ X) (-1 : ℤ)
  obtain ⟨h₁⟩ := nonempty_pushforward_lowerShriek_iso (ℓ := ℓ) (k := k) (s := lineZero X)
    (q := AffineLine X ↘ X) (AffineSpace.homOfVector_over _ _)
  obtain ⟨h₂⟩ := nonempty_leftInverse_coreflection (lineAdj ℓ k X) adj
    (i := restrictConstructible (AdicComplex.pushforward ℓ (lineZero X)))
    (e := pullback ℓ (affinePoint (𝟙 X) 1))
    (fun N ↦ .of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (isZero_pullback_pushforward_of_disjoint _ _ disjoint_range_lineZero.symm N.obj)) h₁
    (lineUpperSectionIso k (AffineSpace.homOfVector_over _ _))
  exact ⟨(zeroIntegral ℓ k X).ι.rightAdjoint, adj, inferInstance, adj.right_adjoint_additive,
    linear_rightAdjoint _ adj, (zeroIntegral ℓ k X).ι ⋙ pullback ℓ (affinePoint (𝟙 X) 1) ⋙
      shiftFunctor _ (-1 : ℤ), inferInstance, inferInstance, inferInstance,
    isFullFrom_coreflection (lineAdj ℓ k X) adj (restrictConstructibleAdjunction
      (AdicComplex.pullbackPushforwardAdjunction ℓ (lineZero X))) h₁
        (lineUpperSectionIso k (AffineSpace.homOfVector_over _ _)), ⟨h₂⟩⟩

end ConstructibleComplex

end ComparisonTheorems.GeometricCanonicalBasis
