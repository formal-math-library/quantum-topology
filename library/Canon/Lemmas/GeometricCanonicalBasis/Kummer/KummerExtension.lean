import Canon.Lemmas.GeometricCanonicalBasis.ClassBasis
import Canon.Lemmas.GeometricCanonicalBasis.ConstantBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Duality.ProductUnit
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.ConstantSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Kummer.DifferenceSequence
import Canon.Lemmas.GeometricCanonicalBasis.Kummer.RootTower
import Canon.Lemmas.GeometricCanonicalBasis.Kummer.SplitTriangle
import Canon.Lemmas.GeometricCanonicalBasis.LineClass
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single
import Canon.Lemmas.SatakeCategory.UnitExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedDegreeTwo

/-!
# The Kummer extension

Let `k` be an algebraically closed field and `ℓ` a prime that is invertible in `k`. On the punctured
line over `k` there is an extension of the constant sheaf by itself with the following property. Let
`X` be a scheme over `k` and let `t` be the projection from the product of `X` with the punctured
line. Then the direct image of the constant sheaf along `t` is the sum of the constant sheaf and of
the constant sheaf in degree one, and the class of the extension is the generator in degree one.

The proof uses the cover of the punctured line by the spectrum of `k[ℤ[1/ℓ]]`. The constant sheaf is
the kernel of a surjective endomorphism of the direct image of the constant sheaf of this cover, and
the product of `X` with the cover has the same cohomology as `X`.

## Main results

* `exists_kummerExtension`: the extension.
* `exists_kummerClass`: its class.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated DerivedCategory LaurentPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard commShiftRightDerivedFunctorPlus

section Sheaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} (f : Y ⟶ X)

open AdicComplex in
/-- Let `h'` be the base change of `h` along `y`. If the constant sheaf of `X` is the direct image
of the constant sheaf along `h' ≫ t`, then it is also the direct image along `t` of the inverse
image along `y` of the direct image of the constant sheaf along `h`. -/
theorem isIso_constantUnit_comp_map {V G Y' : Scheme.{u}} {y' : Y' ⟶ V} {h : V ⟶ G} {h' : Y' ⟶ Y}
    {y : Y ⟶ G} (w : y' ≫ h = h' ≫ y) [IsIso ((baseChange w).app (constant ℓ V))] (t : Y ⟶ X)
    [IsIso (constantUnit ℓ (h' ≫ t))] :
    IsIso (constantUnit ℓ t ≫ (pushforward ℓ t).map
      ((pullbackConstantIso ℓ y).inv ≫ (pullback ℓ y).map (constantUnit ℓ h))) := by
  have h₁ := map_constantUnit_comp_baseChange (ℓ := ℓ) w
  rw [← Iso.inv_comp_eq, ← Category.assoc] at h₁
  have h₂ := constantUnit_comp ℓ h' t
  rw [← h₁, Functor.map_comp, Category.assoc, ← Category.assoc] at h₂
  exact (isIso_comp_right_iff _ ((pushforward ℓ t).map ((baseChange w).app (constant ℓ V) ≫
    (pushforward ℓ h').map (pullbackConstantIso ℓ y').hom) ≫
      (pushforwardComp ℓ h' t).hom.app (constant ℓ Y'))).1 (h₂ ▸ inferInstance)

/-- There are no morphisms from the shifted constant sheaf to a sheaf. -/
theorem eq_zero_of_shift_constant (F : AdicSheaf ℓ X)
    (g : (AdicComplex.constant ℓ Y)⟦(1 : ℤ)⟧ ⟶
      (AdicComplex.pullback ℓ f).obj ((Plus.singleFunctor _ 0).obj F)) : g = 0 := by
  have : ((AdicComplex.pullback ℓ f).obj ((Plus.singleFunctor _ 0).obj F)).IsGE 0 :=
    Plus.TStructure.t.isGE_of_iso ((AdicComplex.pullbackIso ℓ f).symm.app _) 0
  have : ((AdicComplex.constant ℓ Y)⟦(1 : ℤ)⟧).IsLE (-1) :=
    Plus.TStructure.t.isLE_shift ((Plus.singleFunctor (AdicSheaf ℓ Y) 0).obj _) 0 1 (-1)
  exact Plus.TStructure.t.zero g (-1) 0

/-- A composition that is an isomorphism remains one if an isomorphism is removed. -/
theorem isIso_comp_map_of_comp {D D₁ D₂ : Type*} [Category* D] [Category* D₁] [Category* D₂]
    (P : D ⥤ D₁) (T : D₁ ⥤ D₂) {A H H' : D} (u : A ⟶ H) (s : H ⟶ H') [IsIso s] {L : D₁}
    (ι : L ⟶ P.obj A) {M : D₂} (i : M ⟶ T.obj L) (h : IsIso (i ≫ T.map (ι ≫ P.map (u ≫ s)))) :
    IsIso (i ≫ T.map (ι ≫ P.map u)) := by
  refine (isIso_comp_right_iff _ (T.map (P.map s))).1 ?_
  simpa using h

end Sheaf

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]

instance isIntegralHom_rootCover : IsIntegralHom (rootCover k ℓ) := by
  refine IsIntegralHom.SpecMap_iff.2 fun x ↦ ?_
  let _ := (rootMap k ℓ).toRingHom.toAlgebra
  change IsIntegral k[T;T⁻¹] x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact isIntegral_zero
  | add x y hx hy => exact hx.add hy
  | single m c =>
    obtain ⟨n, a, rfl⟩ := exists_zsmul_invSelf_pow m
    refine .of_pow (pow_pos (NeZero.pos ℓ) n) ?_
    convert isIntegral_algebraMap (R := k[T;T⁻¹]) (x := AddMonoidAlgebra.single a (c ^ ℓ ^ n))
    rw [AddMonoidAlgebra.single_pow]
    refine Eq.trans ?_ (AddMonoidAlgebra.mapDomain_single
      (f := algebraMap ℤ (Localization.Away (ℓ : ℤ)))).symm
    congr 1
    have h : (ℓ : Localization.Away (ℓ : ℤ)) * IsLocalization.Away.invSelf (ℓ : ℤ) = 1 := by
      rw [← IsLocalization.Away.mul_invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ), eq_intCast,
        Int.cast_natCast]
    rw [nsmul_eq_mul, zsmul_eq_mul, mul_left_comm, Nat.cast_pow, ← mul_pow, h, one_pow, mul_one,
      eq_intCast]

/-- The direct image of the constant sheaf along an integral morphism lies in degree zero. -/
theorem isIso_toRightDerivedPlusSingle_constant [NeZero (ℓ : k)] {X Y : Scheme.{u}}
    (x : X ⟶ Spec (.of k)) (f : Y ⟶ X) [IsIntegralHom f] :
    IsIso ((AdicSheaf.pushforward ℓ f).toRightDerivedPlusSingle.app (SheafOfModules.unit _)) := by
  have := (AdicSheaf.pullbackPushforwardAdjunction ℓ f).rightAdjoint_preservesLimits
  have : (AdicComplex.constant ℓ Y).IsGE 0 :=
    inferInstanceAs (((Plus.singleFunctor (AdicSheaf ℓ Y) 0).obj _).IsGE 0)
  have : ((AdicComplex.pushforward ℓ f).obj (AdicComplex.constant ℓ Y)).IsGE 0 :=
    inferInstanceAs (((AdicSheaf.pushforward ℓ f).rightDerivedFunctorPlus.obj _).IsGE 0)
  refine FurtherNotions.WebsterWilliamson.isIso_toRightDerivedPlusSingle_of_isZero _ fun n hn ↦ ?_
  obtain h | h := hn.lt_or_gt
  · exact (plus_isGE_iff _ 0).1 this n h
  · exact (plus_isLE_iff _ 0).1 (AdicComplex.isLE_pushforward_constant x f) n h

omit [Fact ℓ.Prime] [IsAlgClosed k] in
/-- The projection from a product with the cover of the punctured line. -/
theorem isPullback_rootCover {X Y V : Scheme.{u}} {x : X ⟶ Spec (.of k)}
    {y : Y ⟶ Spec (.of k[T;T⁻¹])} {t : Y ⟶ X} {p : V ⟶ Y} {q : V ⟶ Spec _}
    (ht : IsPullback t y x (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))))
    (hp : IsPullback q p (rootCover k ℓ) y) :
    IsPullback (p ≫ t) q x (Spec.map (CommRingCat.ofHom
      (algebraMap k (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)))))) := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k _))) =
      rootCover k ℓ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := by
    rw [rootCover, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (rootMap k ℓ).comp_algebraMap.symm
  rw [h]
  exact (hp.paste_vert ht.flip).flip

open AdicComplex in
/-- **The Kummer extension** of the constant sheaf on the punctured line. -/
theorem exists_kummerExtension (hℓ : (ℓ : k) ≠ 0) :
    ∃ (E : AdicSheaf ℓ (Spec (.of k[T;T⁻¹]))) (a : SheafOfModules.unit _ ⟶ E)
      (b : E ⟶ SheafOfModules.unit _) (w : a ≫ b = 0), (ShortComplex.mk a b w).ShortExact ∧
      ∀ {X Y : Scheme.{u}} (x : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k[T;T⁻¹])) (t : Y ⟶ X),
        IsPullback t y x (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) →
        ∀ c : constant ℓ Y ⟶ (constant ℓ Y)⟦(1 : ℤ)⟧,
          Triangle.mk ((pullbackConstantIso ℓ y).inv ≫
            (AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map a))
            ((AdicComplex.pullback ℓ y).map ((Plus.singleFunctor _ 0).map b) ≫
              (pullbackConstantIso ℓ y).hom) c ∈ distTriang (AdicComplex ℓ Y) →
          IsIso (biprod.desc ((constantUnit ℓ t)⟦(1 : ℤ)⟧' ) (constantUnit ℓ t ≫
            (pushforward ℓ t).map c ≫ ((pushforward ℓ t).commShiftIso (1 : ℤ)).hom.app _)) := by
  obtain ⟨g, hg, h⟩ := exists_homeomorph_rootCover k ℓ hℓ
  have hS := shortExact_differenceMap (ℓ := ℓ) hg fun U hU hU' ↦ @h U.left hU hU' U.hom
  let u := AdicSheaf.constantUnit ℓ (rootCover k ℓ)
  obtain ⟨E, a, b, w, e, hE, ha, hb⟩ := SatakeCategory.exists_shortExact_pullback hS u
  refine ⟨E, a, b, w, hE, fun {X Y} x y t ht c hc ↦ ?_⟩
  let S := Plus.singleFunctor (AdicSheaf ℓ (Spec (.of k[T;T⁻¹]))) 0
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  have h₁ := isIso_toRightDerivedPlusSingle_constant (ℓ := ℓ)
    (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) (rootCover k ℓ)
  have h₂ := (IsPullback.of_hasPullback y (rootCover k ℓ)).flip
  have h₃ := isIso_baseChange_constant_of_isIntegralHom (ℓ := ℓ)
    (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) h₂
  have h₄ := isIso_constantUnit_of_isPullback_away (isPullback_rootCover ht h₂)
  have h₅ := isIso_constantUnit_comp_map (ℓ := ℓ) h₂.w t
  rw [constantUnit_eq ℓ (rootCover k ℓ)] at h₅
  have h₆ := isIso_comp_map_of_comp _ _ _ ((AdicSheaf.pushforward ℓ
    (rootCover k ℓ)).toRightDerivedPlusSingle.app _) _ _ h₅
  exact isIso_biprod_desc_map (e := S.map e) (WebsterWilliamson.plusTriangle_distinguished hS)
    ((S.map_comp a e).symm.trans (congrArg S.map ha))
    ((S.map_comp b u).symm.trans ((congrArg S.map hb.symm).trans (S.map_comp _ _)))
    (pullbackConstantIso ℓ y) hc (eq_zero_of_shift_constant y _) (constantUnit ℓ t) h₆

open AdicComplex in
/-- **The Kummer class** on the punctured line. -/
theorem exists_kummerClass (hℓ : (ℓ : k) ≠ 0) :
    ∃ c : ShiftedHom (constant ℓ (Spec (.of k[T;T⁻¹]))) (constant ℓ (Spec (.of k[T;T⁻¹]))) (1 : ℤ),
      ∀ {X Y : Scheme.{u}} {x : X ⟶ Spec (.of k)} {y : Y ⟶ Spec (.of k[T;T⁻¹])} {t : Y ⟶ X},
        IsPullback t y x (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) →
          IsClassBasis t (pullbackClass y c) := by
  obtain ⟨E, a, b, w, hE, h⟩ := exists_kummerExtension (k := k) hℓ
  refine ⟨WebsterWilliamson.plusBoundary hE, fun {X Y x y t} ht ↦ h x y t ht _ ?_⟩
  let ι := pullbackConstantIso ℓ y
  refine isomorphic_distinguished _ ((AdicComplex.pullback ℓ y).map_distinguished _
    (WebsterWilliamson.plusTriangle_distinguished hE)) _
      (Triangle.isoMk _ _ ι.symm (Iso.refl _) ι.symm ?_ ?_ ?_)
  · exact Category.comp_id _
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ι.hom_inv_id).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  · have h₀ : ι.hom⟦(1 : ℤ)⟧' ≫ ι.inv⟦(1 : ℤ)⟧' = 𝟙 _ := by
      rw [← Functor.map_comp, ι.hom_inv_id, CategoryTheory.Functor.map_id]
    change (ι.inv ≫ ShiftedHom.map _ _ ≫ ι.hom⟦(1 : ℤ)⟧' ) ≫ ι.inv⟦(1 : ℤ)⟧' = _
    rw [Category.assoc, Category.assoc, h₀]
    exact congrArg (ι.inv ≫ ·) (Category.comp_id _)

end ComparisonTheorems.GeometricCanonicalBasis
