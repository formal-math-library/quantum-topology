import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.RootsOfUnity
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.AffineBaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence

/-!
# Integral base change

The direct image of the constant sheaf along an integral morphism of schemes over an algebraically
closed field commutes with arbitrary base change.

## Main results

* `AdicComplex.isIso_baseChange_constant_of_isIntegralHom`: integral base change.
-/

universe u

open CategoryTheory AlgebraicGeometry StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis.AdicComplex

attribute [local instance] HasDerivedCategory.standard ULift.algebra'

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {g : X' ⟶ X}

/-- **Integral base change** for the constant sheaf. -/
theorem isIso_baseChange_constant_of_isIntegralHom {k : Type u} [Field k] [IsAlgClosed k]
    [NeZero (ℓ : k)] (p : X ⟶ Spec (.of k)) [IsIntegralHom f] (h : IsPullback g' f' f g) :
    IsIso ((baseChange h.w).app (constant ℓ Y)) := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨J⟩ := exists_unitsResolution (ULift.{u} ℤ)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  refine isIso_baseChange_constant_of_isTorsionEquiv p J h fun V U v hv q hq ↦ ?_
  have := hv.isAffine_left
  have := hv.isAffine_right
  have := isAffine_proEtBaseChange f hv.isAffine_right
  have hU : IsPullback (proEtBaseChangeFst f U) ((proEtBaseChange f).obj U).hom U.hom f :=
    .of_hasPullback U.hom f
  have : IsIntegralHom (proEtBaseChangeFst f U) := MorphismProperty.of_isPullback hU.flip ‹_›
  let φ := (proEtBaseChangeFst f U).appTop
  let ψ := (v.left ≫ proEtBaseChangeFst g U).appTop
  refine isTorsionEquiv_intAlgebra_map_of_isPushout J (isPushout_appTop_of_isPullback hq) ?_
  let := φ.hom.toAlgebra
  let := ψ.hom.toAlgebra
  have := hv.isGermHom.hasEtaleSections_left
  have := hv.isGermHom.hasEtaleSections_right
  have : IsLocalHom (algebraMap Γ(U.left, ⊤) Γ(V.left, ⊤)) := hv.isGermHom.isLocalHom
  have : Algebra.IsIntegral Γ(U.left, ⊤) Γ(((proEtBaseChange f).obj U).left, ⊤) :=
    ⟨IsIntegralHom.isIntegral_app (proEtBaseChangeFst f U) ⊤ (isAffineOpen_top _)⟩
  let ι := ((Scheme.ΓSpecIso (.of k)).inv ≫
    Scheme.Hom.appTop (((proEtBaseChange f).obj U).hom ≫ f ≫ p)).hom
  exact isTorsionEquiv_includeLeft_of_isIntegral ⟨ζ, (mem_primitiveRoots (NeZero.pos ℓ)).2 hζ⟩
    hv.isGermHom.exists_map_eq J ι

end ComparisonTheorems.GeometricCanonicalBasis.AdicComplex
