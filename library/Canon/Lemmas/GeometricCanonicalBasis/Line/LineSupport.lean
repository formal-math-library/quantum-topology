import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Smooth
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Smooth
import Canon.Lemmas.GeometricCanonicalBasis.Line.BaseChangeHoms
import Canon.Lemmas.GeometricCanonicalBasis.Line.GeometricFibre
import Canon.Lemmas.GeometricCanonicalBasis.Line.PointDegrees
import Canon.Lemmas.GeometricCanonicalBasis.LocallyNoetherian

/-!
# The support condition on a line

Let `S` be a scheme of finite type over a field and let `p` be the projection of an affine line over
`S`. Let `K` be a constructible complex on the line. If `p_!` is left adjoint to `p^*` up to a
shift, then there is a morphism `K ⟶ p^* N` such that every morphism from `K` to an inverse image
factors through it, where `N` is the shift of `p_! K` by two. We show that `N` and the cone of this
morphism satisfy the support condition of the middle perversity with a better bound than `K`.

## Main definitions

* `AdicComplex.IsLineUnit`: the property of `K ⟶ p^* N` that we use.

## Main results

* `AdicComplex.IsLineUnit.supportLE`: the support condition for `N`.
* `AdicComplex.IsLineUnit.supportLE_cone`: the support condition for the cone of `K ⟶ p^* N`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Scheme.{u}} {κ : Type u} [Field κ] (s : Spec (.of κ) ⟶ S)

section Fiber

/-- The fibre of an affine line over a point. -/
noncomputable def lineFiber : Spec (.of (MvPolynomial PUnit.{u + 1} κ)) ⟶ 𝔸(PUnit.{u + 1}; S) :=
  (AffineSpace.SpecIso PUnit.{u + 1} (.of κ)).inv ≫ AffineSpace.map PUnit.{u + 1} s

/-- The fibre of the affine line over a point is the affine line over its field. -/
theorem isPullback_lineFiber : IsPullback (lineFiber s)
    (Spec.map (CommRingCat.ofHom (MvPolynomial.C : κ →+* MvPolynomial PUnit.{u + 1} κ)))
    (𝔸(PUnit.{u + 1}; S) ↘ S) s :=
  (AffineSpace.isPullback_map s).of_iso (AffineSpace.SpecIso PUnit.{u + 1} (.of κ))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [lineFiber])
    ((Category.comp_id _).trans ((Iso.inv_comp_eq _).1 (AffineSpace.SpecIso_inv_over (.of κ))))
    (by simp) (by simp)

/-- The fibre over a point lies over this point. -/
theorem lineFiber_over (w) (x : Spec (.of κ)) : (𝔸(PUnit.{u + 1}; S) ↘ S) (lineFiber s w) = s x :=
  (congrArg (fun f : Spec (.of (MvPolynomial PUnit.{u + 1} κ)) ⟶ S ↦ f w)
    (isPullback_lineFiber s).w).trans (congrArg s (Subsingleton.elim _ x))

variable (κ) in
/-- The generic point of an affine line over a field. -/
noncomputable abbrev genericLinePoint :
    Spec (.of (FractionRing (MvPolynomial PUnit.{u + 1} κ))) ⟶
      Spec (.of (MvPolynomial PUnit.{u + 1} κ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

/-- The generic point of the fibre of an affine line specialises to all points of the fibre. -/
theorem lineFiber_specializes (z) {y : 𝔸(PUnit.{u + 1}; S)} (x : Spec (.of κ))
    (hy : (𝔸(PUnit.{u + 1}; S) ↘ S) y = s x) : lineFiber s (genericLinePoint κ z) ⤳ y := by
  obtain ⟨w, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_lineFiber s) y x hy
  refine Specializes.map ((PrimeSpectrum.le_iff_specializes _ _).1 fun a ha ↦ ?_)
    (lineFiber s).continuous
  have h : algebraMap _ (FractionRing (MvPolynomial PUnit.{u + 1} κ)) a = 0 := by
    by_contra h
    exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (IsUnit.mk0 _ h))
  rw [(FaithfulSMul.algebraMap_eq_zero_iff _ _).1 h]
  exact zero_mem _

variable (ℓ κ) in
/-- The functions on weakly étale schemes over a line are those on their generic fibres. -/
theorem bijective_adicFunctionsComp_genericLinePoint
    (U : (Spec (.of (MvPolynomial PUnit.{u + 1} κ))).ProEt) : Function.Bijective
      (adicFunctionsComp.{u + 1} ℓ (proEtBaseChangeFst (genericLinePoint κ) U).base.hom) := by
  have : IsIntegrallyClosedIn (MvPolynomial PUnit.{u + 1} κ)
      (FractionRing (MvPolynomial PUnit.{u + 1} κ)) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn _).1 inferInstance
  have : WeaklyEtale (genericLinePoint κ) :=
    (weaklyEtale_SpecMap_iff _ _).2 (WeaklyEtale.of_isLocalization (nonZeroDivisors _))
  exact bijective_adicFunctionsComp_proEtBaseChangeFst ℓ U

variable (S) in
/-- The affine line is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_line :
    SmoothOfRelativeDimension 1 (𝔸(PUnit.{u + 1}; S) ↘ S) := by
  simpa using smoothOfRelativeDimension_affineSpace_over S PUnit.{u + 1}

/-- Every point is the image of a geometric point. -/
theorem exists_geometricPoint (x : S) : ∃ (κ : Type u) (_ : Field κ) (_ : IsAlgClosed κ)
    (s : Spec (.of κ) ⟶ S) (z : Spec (.of κ)), s z = x := by
  let ψ : S.residueField x ⟶ .of (AlgebraicClosure (S.residueField x)) :=
    CommRingCat.ofHom (algebraMap (S.residueField x) _)
  exact ⟨_, _, inferInstance, Spec.map ψ ≫ S.fromSpecResidueField x, default,
    S.fromSpecResidueField_apply x _⟩

end Fiber

section Support

variable {k : Type u} [Field k] (σ : S ⟶ Spec (.of k)) [LocallyOfFiniteType σ]
  {K : AdicComplex ℓ 𝔸(PUnit.{u + 1}; S)} {n : ℤ} (hn : K.SupportLE n) (x : Spec (.of κ))

include σ hn

/-- The degrees of the complex on the whole fibre, from the support condition. -/
theorem isLE_pullback_lineFiber (hK : K.IsConstructible) :
    ((AdicComplex.pullback ℓ (lineFiber s)).obj K).IsLE (n - 1 - pointDim (s x) + 1) := by
  refine (isLE_pullback_iff_forall_isLEAt hK _).2 fun w ↦
    (isLEAt_of_supportLE (𝔸(PUnit.{u + 1}; S) ↘ S ≫ σ) hn _).mono ?_
  have h₁ := pointDim_apply_le σ (𝔸(PUnit.{u + 1}; S) ↘ S) (lineFiber s w)
  rw [lineFiber_over s w x] at h₁
  lia

omit hn in
/-- The generic point of a fibre of a line. -/
theorem pointDim_lineFiber_genericLinePoint (z) :
    pointDim (lineFiber s (genericLinePoint κ z)) = pointDim (s x) + 1 := by
  have := smoothOfRelativeDimension_line S
  have h := (pointDim_eq_add_iff σ (𝔸(PUnit.{u + 1}; S) ↘ S) 1
    (lineFiber s (genericLinePoint κ z))).2 fun y hy hy' ↦ (hy.antisymm
      (lineFiber_specializes s z x (hy'.trans (lineFiber_over s _ x)))).eq
  rwa [lineFiber_over s _ x] at h

/-- The degrees of the complex at the generic point of the fibre are smaller by one. -/
theorem isLE_pullback_genericLinePoint (hK : K.IsConstructible) :
    ((AdicComplex.pullback ℓ (genericLinePoint κ)).obj
      ((AdicComplex.pullback ℓ (lineFiber s)).obj K)).IsLE (n - 1 - pointDim (s x)) := by
  refine (isLE_pullback_iff_forall_isLEAt (hK.pullback _) _).2 fun z ↦ (isLEAt_pullback_iff _ _).2
    ((isLEAt_of_supportLE (𝔸(PUnit.{u + 1}; S) ↘ S ≫ σ) hn _).mono ?_)
  have := pointDim_lineFiber_genericLinePoint s σ x z
  lia

variable [IsAlgClosed κ] (hK : K.IsConstructible) {N : AdicComplex ℓ S} (hN : N.IsConstructible)
  {η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N}
  (hs : ∀ m : ℤ, Mono ((AdicComplex.baseChange (isPullback_lineFiber s).flip.w).app
    ((AdicComplex.constant ℓ _)⟦m⟧)))
  (hη : ∀ (m : ℤ) (h : N ⟶ (AdicComplex.pushforward ℓ s).obj ((AdicComplex.constant ℓ _)⟦m⟧)),
    η ≫ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).map h = 0 → h = 0)

include hK hN hs hη

/-- The degrees of the target of a line unit at a point of the base. -/
theorem isLE_pullback_of_line :
    ((AdicComplex.pullback ℓ s).obj N).IsLE (n - 1 - pointDim (s x)) := by
  have := isLE_pullback_lineFiber s σ hn x hK
  have := isLE_pullback_genericLinePoint s σ hn x hK
  exact isLE_of_generic (bijective_adicFunctionsComp_genericLinePoint ℓ κ)
    (fun m h hh ↦ AdicComplex.eq_zero_of_baseChange _ (hs m) (hη m) hh) (hN.pullback s) _

open Plus.TStructure in
/-- The degrees of the cone of a line unit at a point of the fibre. -/
theorem isLEAt_cone_of_line {C : AdicComplex ℓ 𝔸(PUnit.{u + 1}; S)} (hC : C.IsConstructible)
    {c : (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N ⟶ C} {δ : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η c δ ∈ distTriang _) {y : 𝔸(PUnit.{u + 1}; S)}
    (hy : (𝔸(PUnit.{u + 1}; S) ↘ S) y = s x) : C.IsLEAt y (n - 1 - pointDim y) := by
  have h₁ := isLE_pullback_of_line s σ hn x hK hN hs hη
  have h₂ := isLE_pullback_lineFiber s σ hn x hK
  have h₃ := isLE_pullback_genericLinePoint s σ hn x hK
  have hT' := mk_mem_distTriang_of_iso
    ((AdicComplex.pullbackSwapIso (isPullback_lineFiber s).flip.w).app N).symm
    ((AdicComplex.pullback ℓ (lineFiber s)).map_distinguished _ hT)
  let ρ : Spec (.of (AlgebraicClosure (FractionRing (MvPolynomial PUnit.{u + 1} κ)))) ⟶
      Spec (.of (FractionRing (MvPolynomial PUnit.{u + 1} κ))) :=
    Spec.map (CommRingCat.ofHom (algebraMap _ _))
  have : Surjective ρ := inferInstance
  have h₄ := isLE_cone_of_generic (bijective_adicFunctionsComp_genericLinePoint ℓ κ)
    (fun m h hh ↦ AdicComplex.eq_zero_of_baseChange _ (hs m) (hη m) hh) (hN.pullback s)
    (n - 1 - pointDim (s x)) ρ hT'
    (isLisse_of_isConstructible ((((hC.pullback _).pullback _).pullback _).2 _))
  let z := ρ default
  have hz : C.IsLEAt (lineFiber s (genericLinePoint κ z)) (n - 1 - pointDim (s x) - 1) :=
    (isLEAt_pullback_iff _ _).1 ((isLEAt_pullback_iff _ _).1 (isLEAt_of_isLE_pullback ρ default h₄))
  have hz' := pointDim_lineFiber_genericLinePoint s σ x z
  obtain rfl | hyz := eq_or_ne y (lineFiber s (genericLinePoint κ z))
  · exact hz.mono (by lia)
  have hyd := pointDim_lt (𝔸(PUnit.{u + 1}; S) ↘ S ≫ σ) (lineFiber_specializes s z x hy) hyz.symm
  obtain ⟨w, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (isPullback_lineFiber s) y x hy
  refine (isLEAt_of_isLE_pullback (lineFiber s) w (t.isLE₂ _ (rot_of_distTriang _ hT')
    (n - 1 - pointDim (s x)) (isLE_pullback _ h₁) ?_)).mono (by lia)
  exact t.isLE_shift ((AdicComplex.pullback ℓ (lineFiber s)).obj K)
    (n - 1 - pointDim (s x) + 1) 1 _

end Support

section Line

variable {K : AdicComplex ℓ 𝔸(PUnit.{u + 1}; S)} {N : AdicComplex ℓ S}

/-- A morphism `η` from a complex `K` on an affine line over `S` to the inverse image of a
constructible complex `N` on `S` is a line unit if all morphisms from `K` to inverse images of
constructible complexes factor through `η`, and if `η` does not kill morphisms from `N` to direct
images of shifts of the constant sheaf at geometric points. For example, `η` is the unit of an
adjunction between the inverse image and a left adjoint functor. -/
structure AdicComplex.IsLineUnit
    (η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N) : Prop where
  isConstructible : N.IsConstructible
  exists_eq {M : AdicComplex ℓ S}
    (f : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj M) : M.IsConstructible →
      ∃ h, η ≫ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).map h = f
  eq_zero (κ : Type u) [Field κ] [IsAlgClosed κ] (s : Spec (.of κ) ⟶ S) (m : ℤ)
    (h : N ⟶ (AdicComplex.pushforward ℓ s).obj ((AdicComplex.constant ℓ _)⟦m⟧)) :
    η ≫ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).map h = 0 → h = 0

variable {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)] (σ : S ⟶ Spec (.of k))

include σ in
/-- Base change of shifts of the constant sheaf at a point to an affine line. -/
theorem mono_baseChange_lineFiber (m : ℤ) :
    Mono ((AdicComplex.baseChange (isPullback_lineFiber s).flip.w).app
      ((AdicComplex.constant ℓ _)⟦m⟧)) := by
  have := smoothOfRelativeDimension_line S
  have : Smooth (𝔸(PUnit.{u + 1}; S) ↘ S) := SmoothOfRelativeDimension.smooth 1 _
  have hK : AdicComplex.IsGenerated ((AdicComplex.constant ℓ (Spec (.of κ)))⟦m⟧) :=
    ObjectProperty.le_shift _ m _ AdicComplex.isGenerated_constant
  have := hK.isIso_baseChange (isPullback_lineFiber s).flip
    (AdicComplex.hasConstantBaseChange_of_smooth σ _)
  infer_instance

variable [LocallyOfFiniteType σ] [CompactSpace S] (hK : K.IsConstructible) {n : ℤ}
  (hn : K.SupportLE n) {η : K ⟶ (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N}
  (hη : AdicComplex.IsLineUnit η)

include σ hK hn hη

/-- **The lemma on lines**, first part: if `K` satisfies the support condition, then `N` satisfies
the strict support condition. -/
theorem AdicComplex.IsLineUnit.supportLE : N.SupportLE (n - 1) := by
  have := noetherianSpace_of_locallyOfFiniteType σ
  refine (supportLE_iff_forall_isLEAt σ hη.1).2 fun x ↦ ?_
  obtain ⟨κ, _, _, s, z, rfl⟩ := exists_geometricPoint x
  exact isLEAt_of_isLE_pullback s z
    (isLE_pullback_of_line s σ hn z hK hη.1 (mono_baseChange_lineFiber s σ) (hη.eq_zero κ s))

/-- **The lemma on lines**, second part: if `K` satisfies the support condition, then the cone of
`K ⟶ p^* N` satisfies the strict support condition. -/
theorem AdicComplex.IsLineUnit.supportLE_cone {C : AdicComplex ℓ 𝔸(PUnit.{u + 1}; S)}
    {c : (AdicComplex.pullback ℓ (𝔸(PUnit.{u + 1}; S) ↘ S)).obj N ⟶ C} {δ : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk η c δ ∈ distTriang _) : C.SupportLE (n - 1) := by
  have : CompactSpace 𝔸(PUnit.{u + 1}; S) :=
    QuasiCompact.compactSpace_of_compactSpace (𝔸(PUnit.{u + 1}; S) ↘ S)
  have := noetherianSpace_of_locallyOfFiniteType (𝔸(PUnit.{u + 1}; S) ↘ S ≫ σ)
  have hC : C.IsConstructible :=
    ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hK (hη.1.pullback _)
  refine (supportLE_iff_forall_isLEAt (𝔸(PUnit.{u + 1}; S) ↘ S ≫ σ) hC).2 fun y ↦ ?_
  obtain ⟨κ, _, _, s, z, hz⟩ := exists_geometricPoint ((𝔸(PUnit.{u + 1}; S) ↘ S) y)
  exact isLEAt_cone_of_line s σ hn z hK hη.1 (mono_baseChange_lineFiber s σ) (hη.eq_zero κ s) hC hT
    hz.symm

end Line

end ComparisonTheorems.GeometricCanonicalBasis
