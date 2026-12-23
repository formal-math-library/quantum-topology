/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Exact.LiftRightInvariance
import Canon.Lemmas.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps

/-!
# The image of a product of lifts along composition

Let `X` and `Y` be holonomic modules on the windows of levels `c` and `b`. Every cohomology module
of the direct image along composition of graphs of `L X ⊠ L Y` is holonomic, vanishes off the locus
of loops and is invariant under the jets on the right, as composition commutes with these and the
lift `L Y` is invariant under them.

## Main results

* `LanglandsSatake.isZeroOn_homology_directImage`
* `LanglandsSatake.isHolonomicDModule_productImage`
* `LanglandsSatake.isZeroOn_productImage`
* `LanglandsSatake.isInvariantAlong_rightJetAction_productImage`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]

section General

variable [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) {X Y : SmoothVariety k}

include I in
/-- The cohomology of the direct image of a complex vanishes on an open over whose preimage the
complex vanishes. -/
theorem isZeroOn_homology_directImage (f : X ⟶ Y) (K : Hol.{w} X) {W : Y.obj.left.Opens}
    (hK : I.operations.vanishesOn X (toSchemeHom f ⁻¹ᵁ W) K) (n : ℤ) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj ((directImage f.hom).obj K.obj)) W := by
  have := Y.property.1
  let j : restrictOpen Y W ⟶ Y := openInclusion Y W
  have := (restrictOpen Y W).property.1
  have : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion W.ι)
  have : Smooth (toSchemeHom j) := inferInstanceAs (Smooth W.ι)
  have h0 := (isZero_shriekPullback_iff j.hom _).1
    ((holonomicComplexes (restrictOpen Y W).obj).ι.map_isZero (I.operations.vanishesOn_push f hK))
  obtain ⟨e⟩ := nonempty_homology_derivedInverseImage_iso j (Q.push f _ K.property) n
  have := isZeroOn_range_of_isZero_transferPullback j.hom
    (((DerivedCategory.homologyFunctor _ n).map_isZero h0).of_iso e.symm)
  rwa [show j.hom.left.opensRange = W from W.opensRange_ι] at this

variable {X Y X' Y' : Over (Spec (CommRingCat.of k))} (hX : smoothSeparated k X)
  (hY : smoothSeparated k Y)

include hX hY

/-- The cohomology of the direct image of a holonomic module is holonomic. -/
theorem isHolonomicDModule_homology_directImage_single [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) (n : ℤ) :
    IsHolonomicDModule ((DerivedCategory.homologyFunctor _ n).obj
      ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : S ⟶ T, φ.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  exact ((holonomicPreservation.{w} (k := k)).push φ _ (holonomicComplexes_of_module hM)).2 n

/-- The cohomology of the direct image of a holonomic module vanishes on an open over whose
preimage the module vanishes. -/
theorem isZeroOn_homology_directImage_single [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    {W : Y.left.Opens} (hW : IsZeroOn M (f.left ⁻¹ᵁ W)) (n : ℤ) :
    IsZeroOn ((DerivedCategory.homologyFunctor _ n).obj
      ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M))) W := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := holonomicPreservation (k := k))
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : S ⟶ T, φ.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  exact isZeroOn_homology_directImage I φ
    ⟨_, holonomicComplexes_of_module hM⟩
    ((vanishesOn_single_iff I (Y := S) _ _ hM.1.1 (Iso.refl _)).2 hW) n

/-- The cohomology of the direct image of a holonomic module with one inverse image along the
maps above `a` and `p` is invariant along them. -/
theorem isInvariantAlong_homology_directImage_single [Smooth X.hom] [Smooth Y.hom]
    (hX' : smoothSeparated k X') (hY' : smoothSeparated k Y') [Smooth X'.hom] (f : X ⟶ Y)
    (f' : X' ⟶ Y') (a p : Y' ⟶ Y) (a' p' : X' ⟶ X) {d : ℕ}
    (hda : SmoothOfRelativeDimension d a.left) (hdp : SmoothOfRelativeDimension d p.left)
    (ha : IsPullback a' f' f a) (hp : IsPullback p' f' f p)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M)
    (e : transferPullback a' M ≅ transferPullback p' M) (n : ℤ) :
    IsInvariantAlong a p ((DerivedCategory.homologyFunctor _ n).obj
      ((directImage f).obj ((DerivedCategory.singleFunctor _ 0).obj M))) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := holonomicPreservation (k := k))
  have ha' := ha.map (Over.forget _)
  have hp' := hp.map (Over.forget _)
  have : SmoothOfRelativeDimension d a'.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback ha'.flip hda
  have : SmoothOfRelativeDimension d p'.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback hp'.flip hdp
  have : Smooth a'.left := SmoothOfRelativeDimension.smooth d a'.left
  have : Smooth p'.left := SmoothOfRelativeDimension.smooth d p'.left
  obtain ⟨i⟩ := nonempty_derivedInverseImage_single_iso a' M
  obtain ⟨i'⟩ := nonempty_derivedInverseImage_single_iso p' M
  obtain ⟨S, rfl⟩ : ∃ S : SmoothVariety k, S.obj = X := ⟨⟨X, hX⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y := ⟨⟨Y, hY⟩, rfl⟩
  obtain ⟨S', rfl⟩ : ∃ S : SmoothVariety k, S.obj = X' := ⟨⟨X', hX'⟩, rfl⟩
  obtain ⟨T', rfl⟩ : ∃ T : SmoothVariety k, T.obj = Y' := ⟨⟨Y', hY'⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : S ⟶ T, φ.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨φ', rfl⟩ : ∃ φ : S' ⟶ T', φ.hom = f' := ⟨ObjectProperty.homMk f', rfl⟩
  obtain ⟨α, rfl⟩ : ∃ α : T' ⟶ T, α.hom = a := ⟨ObjectProperty.homMk a, rfl⟩
  obtain ⟨π, rfl⟩ : ∃ π : T' ⟶ T, π.hom = p := ⟨ObjectProperty.homMk p, rfl⟩
  obtain ⟨α', rfl⟩ : ∃ α : S' ⟶ S, α.hom = a' := ⟨ObjectProperty.homMk a', rfl⟩
  obtain ⟨π', rfl⟩ : ∃ π : S' ⟶ S, π.hom = p' := ⟨ObjectProperty.homMk p', rfl⟩
  exact @isInvariantAlong_homology_push _ _ _ _ _ _ I S T S' T' φ φ' α π α' π' d hda hdp ha' hp'
    ⟨_, holonomicComplexes_of_module hM⟩
    ⟨i ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e ≪≫ i'.symm⟩ n

end General

section Cartesian

variable {D : Type*} [Category D] [HasFiniteProducts D] {A B C J : D}

/-- The square of two actions compatible with a map is cartesian when both actions are invertible
over the acting object. -/
theorem isPullback_prod_map_of_isIso_lift {X : D} (f : X ⟶ C) (r : X ⨯ J ⟶ X) (γ : C ⨯ J ⟶ C)
    [IsIso (prod.lift r prod.snd)] [IsIso (prod.lift γ prod.snd)]
    (h : prod.map f (𝟙 J) ≫ γ = r ≫ f) : IsPullback r (prod.map f (𝟙 J)) f γ := by
  have sq : IsPullback (prod.lift r prod.snd) (prod.map f (𝟙 J)) (prod.map f (𝟙 J))
      (prod.lift γ prod.snd) :=
    IsPullback.of_horiz_isIso ⟨by ext <;> simp [h, prod.lift_fst, prod.lift_snd]⟩
  simpa [prod.lift_fst] using sq.paste_horiz (isPullback_prod_map_left f J)

/-- An action on the second factor of a product is invertible with the acting object. -/
theorem isIso_lift_associator_prod_map (β : B ⨯ J ⟶ B) [IsIso (prod.lift β prod.snd)] :
    IsIso (prod.lift ((prod.associator A B J).hom ≫ prod.map (𝟙 A) β) prod.snd) := by
  have hr : prod.lift ((prod.associator A B J).hom ≫ prod.map (𝟙 A) β) prod.snd =
      (prod.associator A B J).hom ≫ prod.map (𝟙 A) (prod.lift β prod.snd) ≫
        (prod.associator A B J).inv := by
    ext <;> simp [prod.lift_fst, prod.lift_snd, prod.lift_snd_assoc]
  rw [hr]
  infer_instance

end Cartesian

section Product

variable {X Y J : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] [Smooth J.hom]

omit [IsAlgClosed k] in
/-- An action on the second factor which pulls `N` back as the projection does pulls `M ⊠ N` back
as the projection does. -/
theorem nonempty_transferPullback_associator_externalProduct_iso (β : Y ⨯ J ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (e : haveI := smooth_prod_hom ‹Smooth Y.hom› ‹Smooth J.hom›
      transferPullback (prod.fst : Y ⨯ J ⟶ Y) N ≅ transferPullback β N) :
    haveI := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
    haveI := smooth_prod_hom this ‹Smooth J.hom›
    Nonempty (transferPullback ((Limits.prod.associator X Y J).hom ≫ prod.map (𝟙 X) β)
        (((externalProduct X Y).obj M).obj N) ≅
      transferPullback prod.fst (((externalProduct X Y).obj M).obj N)) := by
  have := smooth_prod_hom ‹Smooth X.hom› ‹Smooth Y.hom›
  have := smooth_prod_hom this ‹Smooth J.hom›
  have := smooth_prod_hom ‹Smooth Y.hom› ‹Smooth J.hom›
  let ψ : (X ⨯ Y) ⨯ J ⟶ Y ⨯ J := prod.map prod.snd (𝟙 J)
  let r : (X ⨯ Y) ⨯ J ⟶ X ⨯ Y := (Limits.prod.associator X Y J).hom ≫ prod.map (𝟙 X) β
  have h₁ : r ≫ prod.fst = prod.fst ≫ prod.fst := by
    simp [r, prod.lift_fst]
  have h₂ : r ≫ prod.snd = ψ ≫ β := by
    simp only [r, ψ, Category.assoc, prod.map_snd]
    rw [← Category.assoc]
    refine congrArg (· ≫ β) ?_
    apply Limits.prod.hom_ext <;> simp [prod.lift_fst, prod.lift_snd]
  have h₃ : prod.fst ≫ prod.snd = ψ ≫ (prod.fst : Y ⨯ J ⟶ Y) := by
    simp [ψ]
  have c₁ : transferPullback ψ (transferPullback β N) ≅ transferPullback (ψ ≫ β) N :=
    (transferPullbackCompIso ψ β).app N
  have c₂ : transferPullback ψ (transferPullback (prod.fst : Y ⨯ J ⟶ Y) N) ≅
      transferPullback (ψ ≫ prod.fst) N :=
    (transferPullbackCompIso ψ prod.fst).app N
  have eψ : transferPullback ψ (transferPullback β N) ≅
      transferPullback ψ (transferPullback (prod.fst : Y ⨯ J ⟶ Y) N) :=
    (transferBimodule ψ).sheafTensorOnSheaves.mapIso e.symm
  exact nonempty_transferPullback_externalProduct_iso_of_components r prod.fst
    ⟨(transferPullbackCongr h₁).app M⟩
    ⟨(transferPullbackCongr h₂).app N ≪≫ c₁.symm ≪≫ eψ ≪≫ c₂ ≪≫
      (transferPullbackCongr h₃.symm).app N⟩

end Product

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {a b c : ℕ}
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
  (hA : haveI := ρ.smooth_latticeAmbient c k; IsHolonomicDModule A)
  (hB : haveI := ρ.smooth_latticeAmbient b k; IsHolonomicDModule B)

/-- The external product of two lifts. -/
abbrev liftProduct (a b c : ℕ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b)) :=
  ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj ((graphLift ρ b c).obj A)).obj
    ((graphLift ρ a b).obj B)

/-- The `n`th cohomology module of the image of the product of two lifts along composition. -/
abbrev productImage (a b c : ℕ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) (n : ℤ) :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a c)) :=
  haveI := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  (DerivedCategory.homologyFunctor _ n).obj ((directImage (graphComp ρ a b c)).obj
    ((DerivedCategory.singleFunctor _ 0).obj (liftProduct ρ a b c A B)))

omit [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))] in
include hA hB in
/-- The product of two lifts is holonomic. -/
theorem isHolonomicDModule_liftProduct :
    haveI := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
    IsHolonomicDModule (liftProduct ρ a b c A B) := by
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ a b
  exact isHolonomicDModule_externalProduct (smooth_prod_hom (smooth_graphAmbient ρ b c)
    (smooth_graphAmbient ρ a b)) (isHolonomicDModule_graphLift ρ hA)
    (isHolonomicDModule_graphLift ρ hB)

include hA hB in
/-- **The image of a product of lifts is holonomic.** -/
theorem isHolonomicDModule_productImage (n : ℤ) :
    haveI := smooth_graphAmbient ρ a c
    IsHolonomicDModule (productImage ρ a b c A B n) := by
  have := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  have := smooth_graphAmbient ρ a c
  exact isHolonomicDModule_homology_directImage_single (smoothSeparated_prod
      (smoothSeparated_graphAmbient ρ b c) (smoothSeparated_graphAmbient ρ a b))
    (smoothSeparated_graphAmbient ρ a c) (graphComp ρ a b c)
    (isHolonomicDModule_liftProduct ρ hA hB) n

include hA hB in
/-- **The image of a product of lifts vanishes off the locus of loops.** -/
theorem isZeroOn_productImage (hab : a ≤ b) (hbc : b ≤ c) (n : ℤ) :
    IsZeroOn (productImage ρ a b c A B n) (graphLocus ρ a c).compl := by
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ a c
  have := smooth_prod_hom (smooth_graphAmbient ρ b c) (smooth_graphAmbient ρ a b)
  refine isZeroOn_homology_directImage_single (smoothSeparated_prod
      (smoothSeparated_graphAmbient ρ b c) (smoothSeparated_graphAmbient ρ a b))
    (smoothSeparated_graphAmbient ρ a c) (graphComp ρ a b c)
    (isHolonomicDModule_liftProduct ρ hA hB) ?_ n
  have hvan : ∀ (p q : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient q k))) (V : (graphAmbient ρ p q).left.Opens),
      Disjoint (V : Set (graphAmbient ρ p q).left) (graphLocus ρ p q : Set _) →
        IsZeroOn ((graphLift ρ p q).obj M) V := fun p q M V hV O hO =>
    isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ p q M) O
      fun x hx => Set.disjoint_left.1 hV (hO hx)
  refine isZeroOn_externalProduct (graphLocus ρ b c).isClosed (graphLocus ρ a b).isClosed
    (hvan b c A) (hvan a b B) _ (Set.disjoint_left.2 fun p hp hp' => hp ?_)
  exact graphComp_mem_graphLocus ρ hab hbc hp'.1 hp'.2

variable [Algebra.Smooth k H]

include hA hB in
/-- **The image of a product of lifts is invariant under jets on the right.** -/
theorem isInvariantAlong_rightJetAction_productImage {d : ℕ}
    (hd : SmoothOfRelativeDimension d (affineJetScheme k H (2 * a)).hom) (hab : a ≤ b) (n : ℤ) :
    IsInvariantAlong (rightJetAction ρ a c) prod.fst (productImage ρ a b c A B n) := by
  have := JetAlgebra.smooth k H (2 * a)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * a)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * a))
  have hS := smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c)
    (smoothSeparated_graphAmbient ρ a b)
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ a b
  have := smooth_graphAmbient ρ a c
  have := hJ.1
  have := hS.1
  have := smooth_prod_hom hS.1 hJ.1
  have := isIso_lift_rightJetAction ρ a b
  have := isIso_lift_rightJetAction ρ a c
  have := isIso_lift_associator_prod_map (A := graphAmbient ρ b c) (rightJetAction ρ a b)
  obtain ⟨eB⟩ := nonempty_transferPullback_graphLift_rightJetAction_iso ρ hd hab hJ hB
  obtain ⟨eP⟩ := nonempty_transferPullback_associator_externalProduct_iso (rightJetAction ρ a b)
    (M := (graphLift ρ b c).obj A) eB
  exact isInvariantAlong_homology_directImage_single hS (smoothSeparated_graphAmbient ρ a c)
    (smoothSeparated_prod hS hJ) (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a c) hJ)
    (graphComp ρ a b c) (prod.map (graphComp ρ a b c) (𝟙 _)) (rightJetAction ρ a c) prod.fst
    ((Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (rightJetAction ρ a b)) prod.fst
    (smoothOfRelativeDimension_rightJetAction ρ a c d)
    (smoothOfRelativeDimension_prod_fst a d _)
    (isPullback_prod_map_of_isIso_lift (graphComp ρ a b c)
      ((Limits.prod.associator _ _ _).hom ≫ prod.map (𝟙 _) (rightJetAction ρ a b))
      (rightJetAction ρ a c)
      ((graphComp_rightJetAction b c).trans (Category.assoc _ _ _).symm))
    (isPullback_prod_map_left (graphComp ρ a b c) _)
    (isHolonomicDModule_liftProduct ρ hA hB) eP n

end LanglandsSatake

end
