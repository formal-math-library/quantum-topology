import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.TensorPullback
import Canon.Lemmas.GeometricCanonicalBasis.UnitSummand

/-!
# The morphism of the projection formula

Let `p` be a morphism of schemes and `A` the direct image `p_* ℚ̄_ℓ`. For a complex `R` of sheaves
all of whose inverse images are K-flat, the counit gives a morphism `A ⊗ R ⟶ p_* p^* R`. It is
natural in `R`, and it is invertible if `R` is a finite direct sum of shifts of the constant sheaf.

## Main definitions and results

* `derivedCounit`, `isUniversalFor_derivedCounit`: the counit of the derived direct image in the
  unbounded derived category, and its universal property.
* `IsUniversallyKFlat`: complexes all of whose inverse images are K-flat.
* `IsProjectionHom`: the morphism of the projection formula.
* `IsProjectionHom.naturality`, `IsProjectionHom.isIso`: it is natural, and it is invertible for
  sums of shifts of the constant sheaf.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive AdicSheaf.pullbackMonoidal

section Universal

variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {S : ObjectProperty A} {M M' : A}
  {K K' : B} {v : L.obj M ⟶ K} {v' : L.obj M' ⟶ K}

/-- A morphism between two universal ones is an isomorphism. -/
theorem IsUniversalFor.isIso (hv : IsUniversalFor L S v) (hv' : IsUniversalFor L S v') (hM : S M)
    (hM' : S M') {τ : M ⟶ M'} (h : L.map τ ≫ v' = v) : IsIso τ := by
  obtain ⟨σ, hσ⟩ := (hv hM').2 v'
  have hσ' : L.map σ ≫ v = v' := hσ
  refine ⟨σ, (hv hM).1 ?_, (hv' hM').1 ?_⟩ <;>
    simp only [L.map_comp, Category.assoc, L.map_id, Category.id_comp, hσ', h]

/-- The composition of a universal morphism with an isomorphism is universal. -/
theorem IsUniversalFor.comp_iso (hv : IsUniversalFor L S v) (e : K ≅ K') :
    IsUniversalFor L S (v ≫ e.hom) := by
  intro N hN
  convert (e.homToEquiv (Z := L.obj N)).bijective.comp (hv hN) using 1
  funext g
  exact (Category.assoc _ _ _).symm

end Universal

variable {ℓ : ℕ} [Fact ℓ.Prime] {P S : Scheme.{u}} (p : P ⟶ S)

/-- The counit of the derived direct image, in the unbounded derived category. -/
def derivedCounit (K : AdicComplex ℓ P) : (AdicSheaf.pullback ℓ p).mapDerivedCategory.obj
    ((AdicComplex.pushforward ℓ p).obj K).obj ⟶ K.obj :=
  Plus.ι.map ((AdicComplex.pullbackPushforwardAdjunction ℓ p).counit.app K)

/-- The counit of the derived direct image is natural. -/
theorem derivedCounit_naturality {K K' : AdicComplex ℓ P} (f : K ⟶ K') :
    (AdicSheaf.pullback ℓ p).mapDerivedCategory.map
        (Plus.ι.map ((AdicComplex.pushforward ℓ p).map f)) ≫ derivedCounit p K' =
      derivedCounit p K ≫ Plus.ι.map f :=
  congrArg Plus.ι.map ((AdicComplex.pullbackPushforwardAdjunction ℓ p).counit.naturality f)

/-- The derived direct image represents the morphisms from inverse images of complexes that are
bounded below. -/
theorem isUniversalFor_derivedCounit (K : AdicComplex ℓ P) :
    IsUniversalFor (AdicSheaf.pullback ℓ p).mapDerivedCategory TStructure.t.plus
      (derivedCounit p K) := by
  intro N hN
  let N' : AdicComplex ℓ S := ⟨N, hN⟩
  have h₁ : Function.Bijective (Plus.ι.map : (N' ⟶ (AdicComplex.pushforward ℓ p).obj K) → _) :=
    TStructure.t.plus.fullyFaithfulι.map_bijective _ _
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  have h₂ := ((AdicComplex.pullbackPushforwardAdjunction ℓ p).homEquiv N' K).symm.bijective
  have h₃ : Function.Bijective (Plus.ι.map : ((AdicComplex.pullback ℓ p).obj N' ⟶ K) → _) :=
    TStructure.t.plus.fullyFaithfulι.map_bijective _ _
  refine (congrArg Function.Bijective (funext fun g ↦ ?_)).mp (h₃.comp h₂)
  exact congrArg Plus.ι.map ((AdicComplex.pullbackPushforwardAdjunction ℓ p).homEquiv_counit _ _ g)

variable (ℓ P) in
/-- The constant sheaf is the unit for the tensor product of complexes. -/
def constantIsoUnit : (AdicComplex.constant ℓ P).obj ≅
    DerivedCategory.Q.obj (tensorUnit (AdicSheaf ℓ P) (ComplexShape.up ℤ)) :=
  (singleFunctorIsoCompQ _ 0).app _

/-- The morphism from the inverse image of the direct image of the constant sheaf to the unit. -/
def constantCounit : (AdicSheaf.pullback ℓ p).mapDerivedCategory.obj
    ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)).obj ⟶
      DerivedCategory.Q.obj (tensorUnit (AdicSheaf ℓ P) (ComplexShape.up ℤ)) :=
  derivedCounit p _ ≫ (constantIsoUnit ℓ P).hom

/-- The direct image of the constant sheaf represents the morphisms from inverse images to the
unit. -/
theorem isUniversalFor_constantCounit :
    IsUniversalFor (AdicSheaf.pullback ℓ p).mapDerivedCategory TStructure.t.plus
      (constantCounit (ℓ := ℓ) p) :=
  (isUniversalFor_derivedCounit p _).comp_iso (constantIsoUnit ℓ P)

/-- A complex of sheaves is universally K-flat if all its inverse images are K-flat. -/
structure IsUniversallyKFlat (R : CochainComplex (AdicSheaf ℓ S) ℤ) : Prop where
  isKFlat : R.IsKFlat
  pullback {Y : Scheme.{u}} (f : Y ⟶ S) :
    CochainComplex.IsKFlat (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj R)

variable {R R' : CochainComplex (AdicSheaf ℓ S) ℤ}

/-- The summands of finite direct sums of shifts of the unit are universally K-flat. -/
theorem IsUnitSummand.isUniversallyKFlat (h : IsUnitSummand R) : IsUniversallyKFlat R :=
  ⟨h.isKFlat, fun f ↦ (h.map (AdicSheaf.pullback ℓ f)).isKFlat⟩

variable (hR : IsUniversallyKFlat R) {hR' : IsUniversallyKFlat R'} {K K' : AdicComplex ℓ S}
  (e : DerivedCategory.Q.obj R ≅ K.obj) {e' : DerivedCategory.Q.obj R' ≅ K'.obj}

/-- The derived tensor product of the direct image of the constant sheaf and a universally K-flat
complex. -/
abbrev projectionSource : DerivedCategory (AdicSheaf ℓ S) :=
  (derivedTensor hR.isKFlat).obj ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P)).obj

/-- The morphism of the projection formula is adjoint to the arrow given by the counit. -/
def IsProjectionHom (τ : projectionSource p hR ⟶
    ((AdicComplex.pushforward ℓ p).obj ((AdicComplex.pullback ℓ p).obj K)).obj) : Prop :=
  (AdicSheaf.pullback ℓ p).mapDerivedCategory.map τ ≫ derivedCounit p _ =
    projectionArrow hR.isKFlat (AdicSheaf.pullback ℓ p) (hR.pullback p) (constantCounit p) ≫
      (pullbackObjIso p e).hom

variable {p hR e}

/-- The comparison of the inverse image of a complex with the inverse images of the terms is
natural. -/
theorem pullbackObjIso_naturality {φ : R ⟶ R'} {f : K ⟶ K'}
    (h : DerivedCategory.Q.map φ ≫ e'.hom = e.hom ≫ Plus.ι.map f) :
    DerivedCategory.Q.map (((AdicSheaf.pullback ℓ p).mapHomologicalComplex (.up ℤ)).map φ) ≫
        (pullbackObjIso p e').hom =
      (pullbackObjIso p e).hom ≫ Plus.ι.map ((AdicComplex.pullback ℓ p).map f) := by
  have h₁ := (AdicSheaf.pullback ℓ p).mapDerivedCategoryFactors.inv.naturality φ
  have h₂ := congrArg (AdicSheaf.pullback ℓ p).mapDerivedCategory.map h
  rw [Functor.map_comp, Functor.map_comp] at h₂
  exact (Category.assoc _ _ _).symm.trans ((h₁ =≫ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- The morphism of the projection formula exists if its source is bounded below. -/
theorem exists_isProjectionHom (h : TStructure.t.plus (projectionSource p hR)) :
    ∃ τ, IsProjectionHom p hR e τ :=
  (isUniversalFor_derivedCounit p _ h).2 _

variable {τ τ'}

/-- The morphism of the projection formula is natural. -/
theorem IsProjectionHom.naturality (hτ : IsProjectionHom p hR e τ)
    (hτ' : IsProjectionHom p hR' e' τ') (h : TStructure.t.plus (projectionSource p hR))
    {φ : R ⟶ R'} {f : K ⟶ K'} (hf : DerivedCategory.Q.map φ ≫ e'.hom = e.hom ≫ Plus.ι.map f) :
    (derivedTensorMap φ).app _ ≫ τ' =
      τ ≫ Plus.ι.map ((AdicComplex.pushforward ℓ p).map ((AdicComplex.pullback ℓ p).map f)) := by
  refine (isUniversalFor_derivedCounit p _ h).1 ?_
  have h₁ := projectionArrow_naturality (hP := hR.isKFlat) hR'.isKFlat (AdicSheaf.pullback ℓ p)
    (hR'.pullback p) (hP' := hR.pullback p) (constantCounit (ℓ := ℓ) p) φ
  have h₂ := pullbackObjIso_naturality (p := p) hf
  have h₃ := derivedCounit_naturality p ((AdicComplex.pullback ℓ p).map f)
  rw [IsProjectionHom] at hτ hτ'
  simp only [Functor.map_comp, Category.assoc, hτ', h₃]
  rw [reassoc_of% h₁, h₂, reassoc_of% hτ]

/-- The morphism of the projection formula is invertible for sums of shifts of the constant
sheaf. -/
theorem IsProjectionHom.isIso (hτ : IsProjectionHom p hR e τ)
    (h : TStructure.t.plus (projectionSource p hR)) (hR₀ : IsUnitSummand R) : IsIso τ :=
  ((hR₀.isUniversalFor _ _ (fun N n hN ↦ TStructure.t.plus.le_shift n N hN)
    (isUniversalFor_constantCounit p)).comp_iso (pullbackObjIso p e)).isIso
      (isUniversalFor_derivedCounit p _) h ((AdicComplex.pushforward ℓ p).obj _).property hτ

end ComparisonTheorems.GeometricCanonicalBasis
