import Canon.Lemmas.GeometricCanonicalBasis.DirectSummand
import Canon.Lemmas.GeometricCanonicalBasis.ExtendByZeroExchange
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.FiniteFibres
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.Trace
import Canon.Lemmas.GeometricCanonicalBasis.Line.PointDegrees
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero
import Canon.Lemmas.GeometricCanonicalBasis.UniversalBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single

/-!
# Direct images and finite étale coverings

Let `W` be a connected affine scheme that is open in `T`. A sheaf `F` on `W` is a direct summand of
the derived direct image of its inverse image along a finite étale covering `W' ⟶ W`. So we may
study the derived direct image of the extension by zero of `F` along `T ⟶ S` after passing to a
scheme that is integral over `T` and contains `W'`.

## Main results

* `AdicComplex.isLE_pushforward_of_isFinite`: degrees of direct images along finite étale coverings.
* `nonempty_retract_pushforward`: sheaves are direct summands.
* `isLisse_pushforward_of_finite_etale`: extensions by zero with lisse direct images.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}

/-- The direct image of a complex along a finite étale covering of a connected affine scheme lies in
the same degrees. -/
theorem AdicComplex.isLE_pushforward_of_isFinite (f : Y ⟶ X) [IsFinite f] [Etale f] [IsAffine X]
    [PreconnectedSpace X] (K : AdicComplex ℓ Y) (n : ℤ) [K.IsLE n] :
    ((pushforward ℓ f).obj K).IsLE n := by
  have : IsAffine Y := isAffine_of_isAffineHom f
  let _ := f.appTop.hom.toAlgebra
  have : Algebra.Etale Γ(X, ⊤) Γ(Y, ⊤) := HasRingHomProperty.appTop @Etale f inferInstance
  have : Module.Finite Γ(X, ⊤) Γ(Y, ⊤) := f.finite_appTop
  have : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    X.isoSpec.hom.surjective.denseRange.preconnectedSpace X.isoSpec.hom.continuous
  obtain ⟨T, _, _, m, _, _, ⟨e⟩⟩ := exists_tensorProduct_algEquiv_fun Γ(X, ⊤) Γ(Y, ⊤)
  let b : Spec (.of T) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) T)) ≫ X.isoSpec.inv
  let q : Spec (.of (T ⊗[Γ(X, ⊤)] Γ(Y, ⊤))) ⟶ Spec (.of T) :=
    Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[Γ(X, ⊤)] Γ(Y, ⊤))))
  let a : Spec (.of (T ⊗[Γ(X, ⊤)] Γ(Y, ⊤))) ⟶ Y := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : _ →ₐ[Γ(X, ⊤)] T ⊗[Γ(X, ⊤)] _).toRingHom) ≫ Y.isoSpec.inv
  have sq : IsPullback a q f b :=
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct Γ(X, ⊤) T Γ(Y, ⊤))).flip.paste_horiz
        (.of_horiz_isIso ⟨(Scheme.isoSpec_inv_naturality f).symm⟩)
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) T))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, ⊤) T))) :=
    ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  have := isIso_baseChange_of_weaklyEtale sq K
  let P : ObjectProperty (AdicComplex ℓ (Spec (.of T))) := fun K ↦ K.IsLE n
  have : P.IsClosedUnderIsomorphisms := ⟨fun e h ↦
    have : Plus.IsLE _ n := h
    Plus.TStructure.t.isLE_of_iso e n⟩
  have : P.ContainsZero := ⟨_, isZero_zero _, Plus.TStructure.t.isLE_of_isZero (isZero_zero _) n⟩
  have : P.IsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ Plus.TStructure.t.isLE₂ T hT n h₁ h₃
  let s := (e : T ⊗[Γ(X, ⊤)] Γ(Y, ⊤) →+* (Fin m → T))
  have hs : Function.Surjective s := e.surjective
  let τ (i : Fin m) : Spec (.of T) ⟶ Spec (.of (T ⊗[Γ(X, ⊤)] Γ(Y, ⊤))) :=
    Spec.map (CommRingCat.ofHom ((Pi.evalRingHom _ i).comp s))
  have (i : Fin m) : IsClosedImmersion (τ i) :=
    IsClosedImmersion.spec_of_surjective _ ((Function.surjective_eval i).comp hs)
  have h : ((pushforward ℓ q).obj ((pullback ℓ a).obj K)).IsLE n := by
    refine prop_pushforward_of_sections (P := P) (τ := τ) (fun i ↦ ?_) (disjoint_range_comap hs)
      (exists_mem_range_comap hs ?_) fun i ↦ ?_
    · exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext fun v ↦ congrFun (e.commutes v) i))).trans (Spec.map_id _))
    · rw [(RingHom.injective_iff_ker_eq_bot s).1 e.injective]
      exact bot_le
    · exact isLE_pullback (τ i) (isLE_pullback a ‹K.IsLE n›)
  refine (plus_isLE_iff _ n).2 fun i hi ↦ isZero_of_isZero_pullback ℓ (f := b) ?_
  exact (((plus_isLE_iff _ n).1 h i hi).of_iso ((Plus.homologyFunctor _ i).mapIso
    (asIso ((baseChange sq.w).app K)))).of_iso ((pullbackHomologyIso ℓ b i).app _).symm

/-- A sheaf on a connected affine scheme is a direct summand of the derived direct image of its
inverse image along a finite étale covering. -/
theorem nonempty_retract_pushforward (f : Y ⟶ X) [IsFinite f] [Etale f] [IsAffine X]
    [PreconnectedSpace X] [Nonempty Y] (F : AdicSheaf ℓ X) :
    Nonempty (Retract ((Plus.singleFunctor _ 0).obj F) ((AdicComplex.pushforward ℓ f).obj
      ((Plus.singleFunctor _ 0).obj ((AdicSheaf.pullback ℓ f).obj F)))) := by
  have := isSplitMono_unit f F
  have := (AdicSheaf.pullbackPushforwardAdjunction ℓ f).rightAdjoint_preservesLimits
  let G := (AdicSheaf.pullback ℓ f).obj F
  have h : IsIso ((AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.app G) := by
    refine FurtherNotions.WebsterWilliamson.isIso_toRightDerivedPlusSingle_of_isZero _ fun n hn ↦ ?_
    obtain hn | hn := hn.lt_or_gt
    · exact (plus_isGE_iff _ 0).1 (isGE_rightDerivedFunctorPlus_obj _ _ 0) n hn
    · exact (plus_isLE_iff _ 0).1 (AdicComplex.isLE_pushforward_of_isFinite f _ 0) n hn
  let r : Retract F ((AdicSheaf.pushforward ℓ f).obj G) :=
    { i := (AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F
      r := retraction ((AdicSheaf.pullbackPushforwardAdjunction ℓ f).unit.app F) }
  exact ⟨(r.map (Plus.singleFunctor _ 0)).trans (.ofIso (@asIso _ _ _ _ _ h))⟩

open AdicComplex in
/-- Let `F` be a sheaf on a connected affine scheme `W` that is open in `T`, and let `p : Y ⟶ T` be
an integral morphism that is a finite étale covering over `W`. The derived direct image of the
extension by zero of `F` along `f : T ⟶ S` is lisse if the one of the inverse image of `F` along
`p ≫ f` is. -/
theorem isLisse_pushforward_of_finite_etale {T S W W' Y B : Scheme.{u}} (f : T ⟶ S)
    [IrreducibleSpace S] (s : S ⟶ B) {j : W ⟶ T} [IsOpenImmersion j] [QuasiCompact j] [IsAffine W]
    [PreconnectedSpace W] {v : W' ⟶ W} [IsFinite v] [Etale v] [Nonempty W'] {p : Y ⟶ T}
    [IsIntegralHom p] {i : W' ⟶ Y} [IsOpenImmersion i] [QuasiCompact i] (sq : IsPullback i v p j)
    {F : AdicSheaf ℓ W}
    (hF : CommutesWithIntegral B ((extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F)))
    (h : ((pushforward ℓ (p ≫ f)).obj ((extendByZero ℓ i).obj
      ((Plus.singleFunctor _ 0).obj ((AdicSheaf.pullback ℓ v).obj F)))).IsLisse) :
    ((pushforward ℓ f).obj ((extendByZero ℓ j).obj ((Plus.singleFunctor _ 0).obj F))).IsLisse := by
  let M := (Plus.singleFunctor _ 0).obj ((AdicSheaf.pullback ℓ v).obj F)
  have := isIso_extendByZeroBaseChange sq.flip ((Plus.singleFunctor _ 0).obj F)
  have e : (AdicComplex.pullback ℓ p).obj ((extendByZero ℓ j).obj
      ((Plus.singleFunctor _ 0).obj F)) ≅ (extendByZero ℓ i).obj M :=
    (asIso ((extendByZeroBaseChange sq.flip.w).app _)).symm ≪≫
      (extendByZero ℓ i).mapIso ((pullbackSingleIso ℓ v 0).app F)
  have hM : CommutesWithBaseChange p ((extendByZero ℓ i).obj M) :=
    ObjectProperty.prop_of_iso (CommutesWithBaseChange p) e (hF.commutesWithBaseChange p p (f ≫ s))
  have := isIso_exchange_of_isIso_baseChange sq fun sq' ↦ hM.isIso sq'
  obtain ⟨r⟩ := nonempty_retract_pushforward v F
  refine ObjectProperty.prop_of_retract IsLisse (r.map (extendByZero ℓ j ⋙ pushforward ℓ f)) ?_
  exact ObjectProperty.prop_of_iso IsLisse ((pushforwardComp ℓ p f).symm.app _ ≪≫
    (pushforward ℓ f).mapIso (asIso ((exchange sq).app M)).symm) h

end ComparisonTheorems.GeometricCanonicalBasis
