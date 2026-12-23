import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Cohomology
import Canon.Lemmas.GeometricCanonicalBasis.Duality.RootCover
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence
import Canon.Lemmas.StatementNotions.EtaleCohomology.RestrictScalars

/-!
# Constant sheaves on products

Let `k` be an algebraically closed field in which `ℓ` is invertible and let `B` be a `k`-algebra. If
`A` and `A ⊗ B` have the same cohomology of roots of unity for every `k`-algebra `A`, then the
constant sheaf `ℚ̄_ℓ` of a scheme over `k` is the derived direct image of the constant sheaf of its
product with the spectrum of `B`.

## Main results

* `AdicComplex.isIso_constantUnit_of_isPullback`: the direct image of the constant sheaf.
* `AdicComplex.isIso_constantUnit_of_isPullback_away`: products with the covering of the punctured
  line by all roots of the coordinate of orders `ℓ ^ n`.
-/

universe u

open CategoryTheory AlgebraicGeometry TensorProduct Algebra.TensorProduct StatementNotions
  StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] ULift.algebra'

variable {ℓ : ℕ} [Fact ℓ.Prime] (J : UnitsResolution.{u, u} (ULift.{u} ℤ)) {k : Type u} [Field k]
  {B : Type u} [CommRing B] [Algebra k B]

/-- Let `B` be a `k`-algebra such that `A → A ⊗ B` is an equivalence for every `k`-algebra `A`. Then
so is the homomorphism of functions for the projection from a product with the spectrum of `B`. -/
theorem isEquivAt_appTop_of_isPullback
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A],
      (J.restrictScalars k).IsTorsionEquiv ℓ (includeLeft : A →ₐ[k] A ⊗[k] B))
    {U V : Scheme.{u}} [IsAffine U] {v : V ⟶ U} {q : V ⟶ Spec (.of B)} {p : U ⟶ Spec (.of k)}
    (sq : IsPullback v q p (Spec.map (CommRingCat.ofHom (algebraMap k B)))) (n : ℤ) :
    (tateComplex ℓ J.toFlasqueComplex).IsEquivAt n (intAlgebra.map v.appTop) := by
  let φ : CommRingCat.of k ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  let : Algebra k Γ(U, ⊤) := φ.hom.toAlgebra
  have hp : U.isoSpec.inv ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k Γ(U, ⊤))) := by
    change _ = Spec.map φ
    rw [Iso.inv_comp_eq, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality,
      Scheme.isoSpec_Spec_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  let i : Γ(U, ⊤) ⟶ CommRingCat.of (Γ(U, ⊤) ⊗[k] B) :=
    CommRingCat.ofHom includeLeftRingHom
  have sq' : IsPullback (Spec.map i ≫ U.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom (includeRight : B →ₐ[k] Γ(U, ⊤) ⊗[k] B).toRingHom))
      p (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
    .of_iso (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct k Γ(U, ⊤) B)) (Iso.refl _) U.isoSpec.symm (Iso.refl _)
      (Iso.refl _) (Category.id_comp _).symm (by simp) (by simpa using hp.symm) (by simp)
  let e := sq.isoIsPullback _ _ sq'
  let e' : CommRingCat.of (Γ(U, ⊤) ⊗[k] B) ≅ Γ(V, ⊤) :=
    (Scheme.ΓSpecIso _).symm ≪≫ Scheme.Γ.mapIso e.op
  have hv : v.appTop = i ≫ e'.hom := by
    have h₁ : e.hom ≫ Spec.map i ≫ U.isoSpec.inv = v := sq.isoIsPullback_hom_fst _ _ sq'
    have h₂ : U.isoSpec.inv.appTop = (Scheme.ΓSpecIso _).inv := by
      rw [← cancel_mono (Scheme.ΓSpecIso _).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
        ← Scheme.Hom.comp_appTop, Scheme.toSpecΓ_isoSpec_inv, Scheme.Hom.id_appTop]
    rw [← h₁, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, h₂,
      ← (Scheme.ΓSpecIso_inv_naturality i : i ≫ _ = _ ≫ (Spec.map i).appTop)]
    rfl
  rw [hv, Functor.map_comp]
  refine .of_iso (f := intAlgebra.map i) ?_ (Iso.refl _) (intAlgebra.mapIso e')
    (Category.id_comp _)
  exact isEquivAt_tateComplex ℓ (fun n (A : CommAlgCat.{u} (ULift.{u} ℤ)) x ↦
    let := A.algebra
    J.exists_nsmul_eq (R := A) (Fact.out : ℓ.Prime).ne_zero x)
    (FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1 (h Γ(U, ⊤))) n

attribute [local instance] HasDerivedCategory.standard

/-- Let `k` be algebraically closed and let `B` be a `k`-algebra such that `A → A ⊗ B` is an
equivalence for every `k`-algebra `A`. Then the constant sheaf of a scheme over `k` is the derived
direct image of the constant sheaf of its product with the spectrum of `B`. -/
theorem AdicComplex.isIso_constantUnit_of_isPullback [IsAlgClosed k] [NeZero (ℓ : k)]
    (h : ∀ (A : Type u) [CommRing A] [Algebra k A],
      (J.restrictScalars k).IsTorsionEquiv ℓ (includeLeft : A →ₐ[k] A ⊗[k] B))
    {X Y : Scheme.{u}} {v : Y ⟶ X} {q : Y ⟶ Spec (.of B)} {p : X ⟶ Spec (.of k)}
    (sq : IsPullback v q p (Spec.map (CommRingCat.ofHom (algebraMap k B)))) :
    IsIso (constantUnit ℓ v) := by
  refine isIso_of_forall_isIso_sections _ fun U hU ↦ ?_
  have sq' : IsPullback (proEtBaseChangeFst v U) (((proEtBaseChange v).obj U).hom ≫ q)
      (U.hom ≫ p) (Spec.map (CommRingCat.ofHom (algebraMap k B))) :=
    (IsPullback.of_hasPullback _ _).paste_vert sq
  have : IsAffineHom (proEtBaseChangeFst v U) :=
    MorphismProperty.of_isPullback sq'.flip inferInstance
  have hV : IsAffine ((proEtBaseChange v).obj U).left :=
    isAffine_of_isAffineHom (proEtBaseChangeFst v U)
  have h₁ : IsIso (sectionsMap (constantUnit ℓ v) (𝟙 ((proEtBaseChange v).obj U))) :=
    isIso_sectionsMap_constantUnit hU hV p fun n ↦ by
      have h₂ : (𝟙 ((proEtBaseChange v).obj U) : _ ⟶ _).left ≫ proEtBaseChangeFst v U =
        proEtBaseChangeFst v U := Category.id_comp _
      rw [h₂]
      exact isEquivAt_appTop_of_isPullback J h sq' n
  exact (isIso_comp_right_iff _ ((restrictSections v (𝟙 _)).app _)).1 h₁

/-- The constant sheaf of a scheme over `k` is the derived direct image of the constant sheaf of its
product with the covering of the punctured line by the roots of the coordinate of orders `ℓ ^ n`. -/
theorem AdicComplex.isIso_constantUnit_of_isPullback_away [IsAlgClosed k] [NeZero (ℓ : k)]
    {X Y : Scheme.{u}} {v : Y ⟶ X}
    {q : Y ⟶ Spec (.of (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ))))} {p : X ⟶ Spec (.of k)}
    (sq : IsPullback v q p (Spec.map (CommRingCat.ofHom (algebraMap k _)))) :
    IsIso (constantUnit ℓ v) := by
  have := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.{0, u}.symm
  obtain ⟨J⟩ := exists_unitsResolution (ULift.{u} ℤ)
  exact isIso_constantUnit_of_isPullback J
    (fun A _ _ ↦ (J.restrictScalars k).isTorsionEquiv_includeLeft_away (NeZero.ne _) A) sq

end ComparisonTheorems.GeometricCanonicalBasis
