import Canon.Lemmas.GeometricCanonicalBasis.Generation.Trivialisation
import Canon.FurtherNotions.GeometricCanonicalBasis.Perverse
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The normalisation of an integral scheme in an algebraic closure of its function field

Let `U` be a nonempty affine open subscheme of an integral scheme `Z`. There is a surjective
integral morphism to `Z` such that the inverse image of `U` is the spectrum of the integral closure
of the ring of functions on `U` in an algebraic closure of its field of fractions. Lisse sheaves are
free on this spectrum.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Lisse sheaves are free on the integral closure of a domain in an algebraic closure of its field
of fractions. -/
theorem AdicSheaf.IsLisse.exists_iso_free {ℓ : ℕ} [Fact ℓ.Prime] {A : Type u} [CommRing A]
    [IsDomain A] {F : AdicSheaf ℓ (Spec (.of (integralClosure A (AlgebraicClosure
      (FractionRing A)))))} (hF : F.IsLisse) :
    ∃ (I : Type (u + 1)) (_ : Finite I), Nonempty (F ≅ SheafOfModules.free I) := by
  let Ω := AlgebraicClosure (FractionRing A)
  have : Algebra.IsAlgebraic A Ω := IsFractionRing.comap_isAlgebraic_iff.2
    (inferInstance : Algebra.IsAlgebraic (FractionRing A) Ω)
  have : FaithfulSMul A Ω := .trans A (FractionRing A) Ω
  have : IsFractionRing (integralClosure A Ω) Ω :=
    integralClosure.isFractionRing_of_algebraic fun x hx ↦
      FaithfulSMul.algebraMap_injective A Ω (hx.trans (map_zero _).symm)
  have : WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap (integralClosure A Ω) Ω))) :=
    (weaklyEtale_SpecMap_iff _ _).2
      (ComparisonTheorems.GeometricCanonicalBasis.WeaklyEtale.of_isLocalization (nonZeroDivisors _))
  obtain ⟨J, V, hV, h⟩ := hF
  exact ComparisonTheorems.GeometricCanonicalBasis.exists_iso_free Ω hV h

variable {Z : Scheme.{u}} [IsIntegral Z] {U : Z.Opens} (hU : IsAffineOpen U) [Nonempty U]

include hU in
/-- There is a surjective integral morphism to an integral scheme that over an affine open subscheme
is the integral closure in an algebraic closure of the field of fractions. -/
theorem exists_integral_cover [QuasiSeparatedSpace Z] :
    ∃ (Z' : Scheme.{u}) (p : Z' ⟶ Z)
      (j : Spec (.of (integralClosure Γ(Z, U) (AlgebraicClosure (FractionRing Γ(Z, U))))) ⟶ Z'),
      IsIntegralHom p ∧ Surjective p ∧ IsOpenImmersion j ∧ Set.range j = p ⁻¹' U := by
  let A := Γ(Z, U)
  let Ω := AlgebraicClosure (FractionRing A)
  let ψ : A ⟶ .of Ω := CommRingCat.ofHom (algebraMap A Ω)
  let x : Spec (.of Ω) ⟶ Z := Spec.map ψ ≫ hU.fromSpec
  have hx : x ⁻¹ᵁ U = ⊤ := by
    simp [x]
  have : QuasiCompact x := inferInstance
  have : QuasiSeparated x := inferInstance
  have : FaithfulSMul A Ω := .trans A (FractionRing A) Ω
  have : IsDominant (Spec.map ψ) := by
    refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical ψ.hom).2 ?_⟩
    exact ((RingHom.injective_iff_ker_eq_bot _).1
      (FaithfulSMul.algebraMap_injective A Ω)).le.trans bot_le
  have : IsDominant hU.fromSpec := by
    rw [isDominant_iff, DenseRange, hU.range_fromSpec]
    exact U.2.dense (Set.nonempty_coe_sort.1 ‹_›)
  have : IsDominant x.fromNormalization := by
    have : IsDominant (x.toNormalization ≫ x.fromNormalization) := by
      rw [Scheme.Hom.toNormalization_fromNormalization]
      infer_instance
    exact .of_comp x.toNormalization _
  let : Algebra A Γ(Spec (.of Ω), x ⁻¹ᵁ U) := (x.app U).hom.toAlgebra
  let e₀ : Γ(Spec (.of Ω), x ⁻¹ᵁ U) ≅ .of Ω :=
    (Spec (.of Ω)).presheaf.mapIso (eqToIso hx.symm).op ≪≫ Scheme.ΓSpecIso (.of Ω)
  have he₀ : x.app U ≫ e₀.hom = ψ := by
    have h₁ : x.appLE U ⊤ hx.ge = (Scheme.ΓSpecIso A).inv ≫ (Spec.map ψ).appTop := by
      simp [x, IsAffineOpen.fromSpec_app_self, Scheme.Hom.appLE]
      rfl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  let e : Γ(Spec (.of Ω), x ⁻¹ᵁ U) ≃ₐ[A] Ω :=
    AlgEquiv.ofRingEquiv (f := e₀.commRingCatIsoToRingEquiv) fun a ↦ congrArg (fun g ↦ g.hom a) he₀
  let e' : Γ(x.normalization, x.fromNormalization ⁻¹ᵁ U) ≅ .of (integralClosure A Ω) :=
    x.normalizationObjIso hU ≪≫ e.mapIntegralClosure.toRingEquiv.toCommRingCatIso
  have hU' := hU.preimage x.fromNormalization
  refine ⟨x.normalization, x.fromNormalization, Spec.map e'.hom ≫ hU'.fromSpec, inferInstance,
    inferInstance, inferInstance, ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (Spec.map e'.hom).surjective.range_eq,
    Set.image_univ, hU'.range_fromSpec]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
