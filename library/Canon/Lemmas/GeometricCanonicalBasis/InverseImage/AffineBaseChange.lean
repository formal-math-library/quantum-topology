import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AcyclicModules
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Cohomology
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Complexes

/-!
# Base change along affine morphisms

Let `f : Y ⟶ X` be an affine morphism of schemes over an algebraically closed field. The base change
map of a cartesian square with `f` is invertible at the constant sheaf if the cohomology of roots of
unity of the rings of functions does not change.

## Main results

* `AdicComplex.isIso_baseChange_constant_of_isTorsionEquiv`: the base change map.
* `isTorsionEquiv_intAlgebra_map_of_isPushout`: the rings of functions as tensor products.
-/

universe u v

open CategoryTheory AlgebraicGeometry StatementNotions StatementNotions.EtaleCohomology TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] ULift.algebra' in
/-- The cohomology of roots of unity of the two rings on one side of a cocartesian square, over the
map to the tensor product. -/
theorem isTorsionEquiv_intAlgebra_map_of_isPushout {N : ℕ}
    (J : UnitsResolution.{u, v} (ULift.{u} ℤ)) {A B C D : CommRingCat.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {g' : B ⟶ D} {f' : C ⟶ D} (h : IsPushout f g g' f')
    (hJ : letI := f.hom.toAlgebra; letI := g.hom.toAlgebra
      J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : B →ₐ[ULift.{u} ℤ] B ⊗[A] C)) :
    J.IsTorsionEquiv N (intAlgebra.map g').hom := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  have h₀ := CommRingCat.isPushout_tensorProduct A B C
  let e := (h₀.isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  let e' : (B ⊗[A] C) ≃ₐ[ULift.{u} ℤ] D :=
    { e with commutes' n := (congrArg e (map_intCast (Algebra.TensorProduct.includeLeftRingHom
        (R := A) (A := B) (B := C)) n.down)).trans (map_intCast e n.down) }
  have h₁ : (intAlgebra.map g').hom = (e' : (B ⊗[A] C) →ₐ[ULift.{u} ℤ] D).comp
      Algebra.TensorProduct.includeLeft :=
    AlgHom.ext fun b ↦ (ConcreteCategory.congr_hom (h₀.inl_isoIsPushout_hom _ _ h) b).symm
  rw [h₁]
  exact (FlasqueComplex.isTorsionEquiv_algEquiv e').comp hJ

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'}
  {g : X' ⟶ X}

set_option backward.isDefEq.respectTransparency false in
/-- The inverse images of two objects of the pro-étale sites along the two sides of a cartesian
square. -/
theorem exists_isPullback_proEtBaseChange (h : IsPullback g' f' f g) {U : X.ProEt} {V : X'.ProEt}
    (v : V ⟶ (proEtBaseChange g).obj U) :
    ∃ v' : (proEtBaseChange f').obj V ⟶ (proEtBaseChange g').obj ((proEtBaseChange f).obj U),
      IsPullback (v'.left ≫ proEtBaseChangeFst g' ((proEtBaseChange f).obj U))
        (proEtBaseChangeFst f' V) (proEtBaseChangeFst f U) (v.left ≫ proEtBaseChangeFst g U) := by
  let V' := (proEtBaseChange f').obj V
  let U' := (proEtBaseChange f).obj U
  have hV : IsPullback (proEtBaseChangeFst f' V) V'.hom V.hom f' := .of_hasPullback V.hom f'
  have hU : IsPullback (proEtBaseChangeFst f U) U'.hom U.hom f := .of_hasPullback U.hom f
  have hv := comp_proEtBaseChangeFst_hom g v
  let q : V'.left ⟶ U'.left := hU.lift (proEtBaseChangeFst f' V ≫ v.left ≫ proEtBaseChangeFst g U)
    (V'.hom ≫ g') (by rw [Category.assoc, hv, reassoc_of% hV.w, Category.assoc, h.w])
  have hq : q ≫ U'.hom = V'.hom ≫ g' := hU.lift_snd _ _ _
  refine ⟨proEtLift g' q hq, ?_⟩
  rw [proEtLift_fst]
  have h₁ := hV.flip.paste_horiz h
  rw [← hq, ← hv] at h₁
  exact .of_right h₁ (hU.lift_fst _ _ _) hU.flip

namespace AdicComplex

/-- The base change map of the constant sheaf is adjoint to the direct image of `constantUnit`. -/
theorem homEquiv_symm_pushforwardSquareIso (w : g' ≫ f = f' ≫ g) :
    ((pullbackPushforwardAdjunction ℓ g).homEquiv _ _).symm
        ((pushforward ℓ f).map (constantUnit ℓ g') ≫
          (pushforwardSquareIso w).hom.app (constant ℓ Y')) =
      (baseChange w).app (constant ℓ Y) ≫
        (pushforward ℓ f').map (pullbackConstantIso ℓ g').hom := by
  have h₁ := unit_app_comp_map_mate_app (pullbackPushforwardAdjunction ℓ g')
    (pullbackPushforwardAdjunction ℓ g) (pushforwardSquareIso w).hom (constant ℓ Y)
  have h₂ := (pushforwardSquareIso (ℓ := ℓ) w).hom.naturality (pullbackConstantIso ℓ g').hom
  have h₃ : constantUnit ℓ g' = (pullbackPushforwardAdjunction ℓ g').unit.app _ ≫
    (pushforward ℓ g').map (pullbackConstantIso ℓ g').hom := Adjunction.homEquiv_unit _ _ _ _
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    baseChange_eq, h₃, Functor.map_comp]
  simp only [Functor.comp_map] at h₂
  rw [h₁, Category.assoc, Category.assoc, h₂]

/-- The base change map of a cartesian square with an affine morphism is invertible at the constant
sheaf if the cohomology of roots of unity of the rings of functions does not change. -/
theorem isIso_baseChange_constant_of_isTorsionEquiv {k : Type u} [Field k] [IsAlgClosed k]
    [NeZero (ℓ : k)] (p : X ⟶ Spec (.of k)) (J : UnitsResolution.{u, u} (ULift.{u} ℤ))
    [IsAffineHom f] (h : IsPullback g' f' f g)
    (hJ : ∀ ⦃V : X'.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange g).obj U), IsGermPair g v →
      ∀ q, IsPullback q (proEtBaseChangeFst f' V) (proEtBaseChangeFst f U)
        (v.left ≫ proEtBaseChangeFst g U) → J.IsTorsionEquiv ℓ (intAlgebra.map q.appTop).hom) :
    IsIso ((baseChange h.w).app (constant ℓ Y)) := by
  have : IsAffineHom f' := MorphismProperty.of_isPullback h ‹_›
  rw [← isIso_comp_right_iff _ ((pushforward ℓ f').map (pullbackConstantIso ℓ g').hom),
    ← homEquiv_symm_pushforwardSquareIso]
  refine isIso_homEquiv_symm_of_isGermPair _ fun V U v hv ↦ ?_
  obtain ⟨v', hv'⟩ := exists_isPullback_proEtBaseChange h v
  refine (isIso_sectionsMap_square_iff h.w (constantUnit ℓ g') v (u := 𝟙 _) (v' := v') (u' := 𝟙 _)
    ?_).2 ?_
  · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (hv'.w.trans
      (congrArg (· ≫ _) (Category.id_comp _).symm))
  · exact isIso_sectionsMap_constantUnit (isAffine_proEtBaseChange f hv.isAffine_right)
      (isAffine_proEtBaseChange f' hv.isAffine_left) (f ≫ p) (isEquivAt_tateComplex ℓ
        (R := intAlgebra.obj Γ(((proEtBaseChange f).obj U).left, ⊤))
        (S := intAlgebra.obj Γ(((proEtBaseChange f').obj V).left, ⊤))
        (fun _ A x ↦ J.exists_nsmul_eq (R := A) (Fact.out : ℓ.Prime).ne_zero x) (hJ v hv _ hv'))

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
