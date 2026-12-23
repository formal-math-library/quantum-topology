/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Convolution.PullbackIdentitySections
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Associator
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk

/-!
# The comparisons on a threefold product

The external products of maps of spaces have their comparisons of pairings, composites their
comparisons of inverse images, and on a threefold product of smooth spaces the two ways to reach
`(M ⊠ N) ⊠ L` from `M ⊠ (N ⊠ L)` through these comparisons agree.

## Main results

* `LanglandsSatake.exists_pairingPullbackIso`, `LanglandsSatake.exists_isPullbackComposition`
* `LanglandsSatake.exists_associativityComparisons`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra smooth_prod SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- Tensor products of inverse images have a comparison of pairings over a commutative square of
maps, and it is invertible. -/
theorem exists_pairingPullbackIso_pairingOfMaps {X Y Z X' Y' Z' : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] [Smooth Z.hom] [Smooth X'.hom] [Smooth Y'.hom] [Smooth Z'.hom]
    {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y'} {F : Z' ⟶ Z} {a : X' ⟶ X}
    {b : Y' ⟶ Y} (hp : F ≫ p = p' ≫ a) (hq : F ≫ q = q' ≫ b)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback F).obj (tensorOverFunctions (transferPullback p M) (transferPullback q N))
        ≅ tensorOverFunctions (transferPullback p' (transferPullback a M))
          (transferPullback q' (transferPullback b N)),
      IsPairingPullback F (pairingOfMaps (transferUnit p M) (transferUnit q N))
        (pairingOfMaps (transferUnit p' (transferPullback a M))
          (transferUnit q' (transferPullback b N)))
        (fun _ => transferUnitOn a M le_rfl) (fun _ => transferUnitOn b N le_rfl) θ.hom := by
  obtain ⟨ρ, hρ⟩ := exists_squareIso hp M
  obtain ⟨σ, hσ⟩ := exists_squareIso hq N
  obtain ⟨e, he⟩ := exists_tensorCarriesIso F ρ σ
  exact ⟨e, fun W U V m n hW hW' =>
    (he _ _ _ _ _ _ _ ((hρ U m).restrict inf_le_left) ((hσ V n).restrict inf_le_right)).app
      hW hW'⟩

omit [CharZero k] in
/-- A comparison of pairings moves to equal modules with the same pairings. -/
theorem exists_pairingPullbackIso_of_eq {X Y Z X' Y' Z' : Over (Spec (CommRingCat.of k))}
    {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y'} {F : Z' ⟶ Z} {a : X' ⟶ X}
    {b : Y' ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {E E₀ : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {E' E₀' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (eE : E = E₀) (eE' : E' = E₀')
    {φ : DModulePairing p q M N E} {φ₀ : DModulePairing p q M N E₀} (hφ : HEq φ φ₀)
    {φ' : DModulePairing p' q' M' N' E'} {φ₀' : DModulePairing p' q' M' N' E₀'} (hφ' : HEq φ' φ₀')
    (h : ∃ θ : (modulePullback F).obj E₀ ≅ E₀', IsPairingPullback F φ₀ φ₀' u v θ.hom) :
    ∃ θ : (modulePullback F).obj E ≅ E', IsPairingPullback F φ φ' u v θ.hom := by
  subst eE eE'
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hφ'
  exact h

/-- External products of maps have a comparison of pairings, and it is invertible. -/
theorem exists_pairingPullbackIso {X Y X' Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [Smooth X'.hom] [Smooth Y'.hom] (a : X' ⟶ X) (b : Y' ⟶ Y)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback (prod.map a b)).obj (((externalProduct X Y).obj M).obj N) ≅
        ((externalProduct X' Y').obj (transferPullback a M)).obj (transferPullback b N),
      IsPairingPullback (prod.map a b) (externalPairing X Y M N)
        (externalPairing X' Y' (transferPullback a M) (transferPullback b N))
        (fun _ => transferUnitOn a M le_rfl) (fun _ => transferUnitOn b N le_rfl) θ.hom :=
  exists_pairingPullbackIso_of_eq (externalProduct_obj_obj_eq M N)
    (externalProduct_obj_obj_eq _ _) (externalPairing_heq M N) (externalPairing_heq _ _)
    (exists_pairingPullbackIso_pairingOfMaps (prod.map_fst a b) (prod.map_snd a b) M N)

/-- Composites have a comparison of inverse images, and it is invertible. -/
theorem exists_isPullbackComposition {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ γ : (modulePullback h).obj M ⟶ (modulePullback f).obj ((modulePullback g).obj M),
      IsIso γ ∧ IsPullbackComposition e M γ := by
  subst e
  refine ⟨((transferPullbackCompIso f g).app M).inv, inferInstance,
    fun W V m hW hW' => ?_⟩
  have key : ((transferPullbackCompIso f g).app M).hom.val.app (op W)
      (transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)) =
        transferUnitOn (f ≫ g) M hW m :=
    (transferPullbackCompIso_hom_sheafTmul f g ⟨_, hW'⟩ ⟨V, le_rfl⟩
      (pullbackOperator f W) (pullbackOperator g (g.left ⁻¹ᵁ V)) m).trans
      (congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val) ⟨V, hW⟩ z m)
        (composeOperators_pullbackOperator hW'))
  rw [← key]
  exact congrArg (fun e => e.val.app (op W)
    (transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)))
      ((transferPullbackCompIso f g).app M).hom_inv_id

/-- The comparison of an identity carries a section to itself. -/
theorem carries_transferPullbackIdIso {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {U : X.left.Opens} (m : DSections M U) :
    Carries (𝟙 X) ((transferPullbackIdIso X).hom.app M) m m :=
  ⟨le_of_eq rfl, (transferPullbackIdIso_apply M U m).trans (restrictDSection_self M _ m).symm⟩

/-- The inverse image along an isomorphism is exact. -/
theorem preservesFiniteLimitsColimits_modulePullback_of_isIso
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [IsIso f] :
    PreservesFiniteLimits (modulePullback f) ∧ PreservesFiniteColimits (modulePullback f) := by
  have : IsIso f.left := inferInstanceAs (IsIso ((Over.forget _).map f))
  exact ⟨preservesFiniteLimits_transferPullback f, preservesFiniteColimits_transferPullback f⟩

/-- Families of classes of maps, moved and multiplied, are those of the composite. -/
theorem gradedComp_gradedOf_moved {C D E : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    [Category* D] [Abelian D] [HasExt.{u} D] [Category* E] [Abelian E] [HasExt.{u} E]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (F : E ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A B : C} {A' B' : E}
    (y : A ⟶ B) (x : A' ⟶ B') {Z : D} (γ : Z ⟶ G.obj A) (θ : G.obj B ⟶ F.obj A') :
    gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ))
        (gradedMap F (gradedOf x)) =
      gradedOf (γ ≫ G.map y ≫ θ ≫ F.map x) := by
  rw [gradedMap_gradedOf, gradedMap_gradedOf, ← gradedComp_gradedOf (gradedOf (G.map y)) θ,
    gradedOf_gradedComp, gradedPre_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp,
    gradedPre_gradedOf, Category.assoc, Category.assoc]

/-- The same for a family moved and followed by a map. -/
theorem gradedPre_gradedPost_gradedOf_moved {C D : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    [Category* D] [Abelian D] [HasExt.{u} D] (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {A B : C} (y : A ⟶ B) {Z Z' : D} (γ : Z ⟶ G.obj A)
    (θ : G.obj B ⟶ Z') :
    gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ) = gradedOf (γ ≫ G.map y ≫ θ) := by
  rw [gradedMap_gradedOf, ← gradedComp_gradedOf (gradedOf (G.map y)) θ,
    gradedOf_gradedComp, gradedPre_gradedOf, gradedPre_gradedOf]

section Moved

variable {C C' D D' E E' : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* C']
  [Abelian C'] [HasExt.{u} C'] [Category* D] [Abelian D] [HasExt.{u} D] [Category* D'] [Abelian D']
  [HasExt.{u} D'] [Category* E] [Abelian E] [HasExt.{u} E] [Category* E'] [Abelian E']
  [HasExt.{u} E']
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : E ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G' : C' ⥤ D') [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  (F' : E' ⥤ D') [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {A B : C} {A₁ B₁ : E} {A' B' : C'} {A₁' B₁' : E'} {Z : D} {Z' : D'}
  {y : A ⟶ B} {x : A₁ ⟶ B₁} {γ : Z ⟶ G.obj A} {θ : G.obj B ⟶ F.obj A₁}
  {y' : A' ⟶ B'} {x' : A₁' ⟶ B₁'} {γ' : Z' ⟶ G'.obj A'} {θ' : G'.obj B' ⟶ F'.obj A₁'}
  {δ : Z ⟶ T.obj Z'} {a : T.obj (F'.obj B₁') ⟶ F.obj B₁}

/-- An equation of moved products of families of maps is one of composites. -/
theorem eq_of_gradedComp_gradedOf_moved
    (e : gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ))
        (gradedMap F (gradedOf x)) =
      gradedPre δ (gradedPost (gradedMap T (gradedComp
        (gradedPre γ' (gradedPost (gradedMap G' (gradedOf y')) θ'))
          (gradedMap F' (gradedOf x')))) a)) :
    γ ≫ G.map y ≫ θ ≫ F.map x = δ ≫ T.map (γ' ≫ G'.map y' ≫ θ' ≫ F'.map x') ≫ a := by
  rw [gradedComp_gradedOf_moved, gradedComp_gradedOf_moved,
    gradedPre_gradedPost_gradedOf_moved] at e
  exact (Abelian.Ext.mk₀_bijective _ _).1 (congrFun e 0)

/-- Moved products of families of maps vanish in positive degrees. -/
theorem gradedComp_gradedOf_moved_succ (n : ℕ) :
    gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ))
        (gradedMap F (gradedOf x)) (n + 1) =
      gradedPre δ (gradedPost (gradedMap T (gradedComp
        (gradedPre γ' (gradedPost (gradedMap G' (gradedOf y')) θ'))
          (gradedMap F' (gradedOf x')))) a) (n + 1) := by
  rw [gradedComp_gradedOf_moved, gradedComp_gradedOf_moved, gradedPre_gradedPost_gradedOf_moved]
  rfl

/-- Moved products that agree and are opposite are killed by two. -/
theorem add_self_eq_zero_of_gradedComp_neg {W : Type*} [Category* W] [Abelian W] (H : W ⥤ D)
    [H.Additive] {M : W} {γ : H.obj M ⟶ G.obj A} {γT : H.obj M ⟶ T.obj Z'}
    (e : γ ≫ G.map y ≫ θ ≫ F.map x = γT ≫ T.map (γ' ≫ G'.map y' ≫ θ' ≫ F'.map x') ≫ a)
    (e' : gradedComp (gradedPre γ (gradedPost (gradedMap G (gradedOf y)) θ))
        (gradedMap F (gradedOf x)) =
      gradedPre (-H.map (𝟙 M) ≫ γT) (gradedPost (gradedMap T (gradedComp
        (gradedPre γ' (gradedPost (gradedMap G' (gradedOf y')) θ'))
          (gradedMap F' (gradedOf x')))) a)) :
    (γ ≫ G.map y ≫ θ ≫ F.map x) + (γ ≫ G.map y ≫ θ ≫ F.map x) = 0 := by
  refine eq_neg_iff_add_eq_zero.1 ((eq_of_gradedComp_gradedOf_moved G F G' F' T e').trans ?_)
  rw [CategoryTheory.Functor.map_id, Preadditive.neg_comp, Category.id_comp, e]

end Moved

omit [CharZero k] in
/-- The threefold product with identities as multiplications. -/
theorem associator_comp_map_id (P Q R : Over (Spec (CommRingCat.of k))) :
    (prod.associator P Q R).hom ≫ prod.map (𝟙 P) (𝟙 (Q ⨯ R)) ≫ 𝟙 (P ⨯ (Q ⨯ R)) =
      prod.map (𝟙 (P ⨯ Q)) (𝟙 R) ≫ (prod.associator P Q R).hom := by
  simp

section Generic

variable {ext : ∀ X Y : Over (Spec (CommRingCat.of k)),
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
  {pair : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    DModulePairing (prod.fst : X ⨯ Y ⟶ X) prod.snd M N (((ext X Y).obj M).obj N)}
  (hmap : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M M' : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)) (a : M ⟶ M') (b : N ⟶ N')
    (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
    (((ext X Y).map a).app N ≫ ((ext X Y).obj M').map b).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
        ((pair X Y M N).app U V m n) =
      (pair X Y M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n))
  (hpull : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
    ∃ θ : (modulePullback (prod.map (𝟙 X) (𝟙 Y))).obj (((ext X Y).obj M).obj N) ≅
        ((ext X Y).obj (transferPullback (𝟙 X) M)).obj (transferPullback (𝟙 Y) N),
      IsPairingPullback (prod.map (𝟙 X) (𝟙 Y)) (pair X Y M N)
        (pair X Y (transferPullback (𝟙 X) M) (transferPullback (𝟙 Y) N))
        (fun _ => transferUnitOn (𝟙 X) M le_rfl) (fun _ => transferUnitOn (𝟙 Y) N le_rfl) θ.hom)

include hmap hpull

/-- Over a product of identities there is a comparison of pairings with the inverse image on
the first factor, which the comparison of the identity takes to the identity on sections. -/
theorem exists_pairingPullback_id_left {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback (prod.map (𝟙 X) (𝟙 Y))).obj (((ext X Y).obj M).obj N) ⟶
        ((ext X Y).obj (transferPullback (𝟙 X) M)).obj N,
      IsPairingPullback (prod.map (𝟙 X) (𝟙 Y)) (pair X Y M N)
        (pair X Y (transferPullback (𝟙 X) M) N)
        (fun _ => transferUnitOn (𝟙 X) M le_rfl)
        (fun O => restrictDSection N (le_of_eq rfl : (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ O ≤ O)) θ ∧
      IsIso (θ ≫ ((ext X Y).map ((transferPullbackIdIso X).hom.app M)).app N) ∧
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (prod.map (𝟙 X) (𝟙 Y))
          (θ ≫ ((ext X Y).map ((transferPullbackIdIso X).hom.app M)).app N)
          ((pair X Y M N).app U V m n) ((pair X Y M N).app U V m n) := by
  obtain ⟨θ₀, hθ₀⟩ := hpull X Y M N
  let f : transferPullback (𝟙 X) M ⟶ M := (transferPullbackIdIso X).hom.app M
  let g : transferPullback (𝟙 Y) N ⟶ N := (transferPullbackIdIso Y).hom.app N
  let ρ := ((ext X Y).map (𝟙 (transferPullback (𝟙 X) M))).app _ ≫
    ((ext X Y).obj (transferPullback (𝟙 X) M)).map g
  have hρ : (θ₀.hom ≫ ρ) ≫ ((ext X Y).map f).app N =
      θ₀.hom ≫ ((ext X Y).map f).app _ ≫ ((ext X Y).obj M).map g := by
    rw [Category.assoc]
    exact congrArg (θ₀.hom ≫ ·) ((congrArg (· ≫ ((ext X Y).map f).app N) (by simp [ρ])).trans
      (NatTrans.naturality ((ext X Y).map f) g))
  refine ⟨θ₀.hom ≫ ρ, fun W U V m n hW hW' => ?_, ?_, fun U V m n => ?_⟩
  · refine (congrArg (ρ.val.app (op W)) (hθ₀ W U V m n hW hW')).trans ?_
    refine (PresheafOfModules.naturality_apply ρ.val (homOfLE hW').op _).trans ?_
    exact congrArg (fun z => restrictDSection _ hW' z)
      ((hmap X Y _ _ _ _ (𝟙 (transferPullback (𝟙 X) M)) g _ _ _ _).trans
        (congrArg (fun z => (pair X Y (transferPullback (𝟙 X) M) N).app _ _
            (transferUnitOn (𝟙 X) M le_rfl m) z)
          ((transferPullbackIdIso_apply N V n).trans (restrictDSection_self N _ n).symm)))
  · rw [hρ]
    infer_instance
  · rw [hρ]
    exact Carries.pairing hθ₀ (by simp) (by simp)
      (fun A B x y => hmap X Y _ _ _ _ f g A B x y)
      (carries_transferPullbackIdIso M m) (carries_transferPullbackIdIso N n)

/-- The same with the inverse image on the second factor. -/
theorem exists_pairingPullback_id_right {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    ∃ θ : (modulePullback (prod.map (𝟙 X) (𝟙 Y))).obj (((ext X Y).obj M).obj N) ⟶
        ((ext X Y).obj M).obj (transferPullback (𝟙 Y) N),
      IsPairingPullback (prod.map (𝟙 X) (𝟙 Y)) (pair X Y M N)
        (pair X Y M (transferPullback (𝟙 Y) N))
        (fun O => restrictDSection M (le_of_eq rfl : (𝟙 X : X ⟶ X).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn (𝟙 Y) N le_rfl) θ ∧
      ∀ (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V),
        Carries (prod.map (𝟙 X) (𝟙 Y))
          (θ ≫ ((ext X Y).obj M).map ((transferPullbackIdIso Y).hom.app N))
          ((pair X Y M N).app U V m n) ((pair X Y M N).app U V m n) := by
  obtain ⟨θ₀, hθ₀⟩ := hpull X Y M N
  let f : transferPullback (𝟙 X) M ⟶ M := (transferPullbackIdIso X).hom.app M
  let g : transferPullback (𝟙 Y) N ⟶ N := (transferPullbackIdIso Y).hom.app N
  let σ := ((ext X Y).map f).app _ ≫
    ((ext X Y).obj M).map (𝟙 (transferPullback (𝟙 Y) N))
  have hσ : (θ₀.hom ≫ σ) ≫ ((ext X Y).obj M).map g =
      θ₀.hom ≫ ((ext X Y).map f).app _ ≫ ((ext X Y).obj M).map g := by
    rw [Category.assoc]
    exact congrArg (θ₀.hom ≫ ·) (by simp [σ])
  refine ⟨θ₀.hom ≫ σ, fun W U V m n hW hW' => ?_, fun U V m n => ?_⟩
  · refine (congrArg (σ.val.app (op W)) (hθ₀ W U V m n hW hW')).trans ?_
    refine (PresheafOfModules.naturality_apply σ.val (homOfLE hW').op _).trans ?_
    exact congrArg (fun z => restrictDSection _ hW' z)
      ((hmap X Y _ _ _ _ f (𝟙 (transferPullback (𝟙 Y) N)) _ _ _ _).trans
        (congrArg (fun z => (pair X Y M (transferPullback (𝟙 Y) N)).app _ _ z
            (transferUnitOn (𝟙 Y) N le_rfl n))
          ((transferPullbackIdIso_apply M U m).trans (restrictDSection_self M _ m).symm)))
  · rw [hσ]
    exact Carries.pairing hθ₀ (by simp) (by simp)
      (fun A B x y => hmap X Y _ _ _ _ f g A B x y)
      (carries_transferPullbackIdIso M m) (carries_transferPullbackIdIso N n)

variable (P Q R : Over (Spec (CommRingCat.of k))) [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom]

variable (MP : SheafOfModules.{u} (differentialOperatorSheaf P))
  (MQ : SheafOfModules.{u} (differentialOperatorSheaf Q))
  (MR : SheafOfModules.{u} (differentialOperatorSheaf R))

/-- The comparisons on a threefold product, for pairings natural in the modules. -/
theorem exists_associativityComparisons_of_map
    (hgen : ∀ (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
      (M : SheafOfModules.{u} (differentialOperatorSheaf X))
      (N : SheafOfModules.{u} (differentialOperatorSheaf Y)),
      IsGeneratedBy (((ext X Y).obj M).obj N) (pairingSections (pair X Y M N) Set.univ Set.univ))
    (a : (modulePullback (prod.associator P Q R).hom).obj
        (((ext P (Q ⨯ R)).obj MP).obj (((ext Q R).obj MQ).obj MR)) ≅
      ((ext (P ⨯ Q) R).obj (((ext P Q).obj MP).obj MQ)).obj MR)
    (ha : ∀ (U : P.left.Opens) (m : DSections MP U) (V : Q.left.Opens) (n : DSections MQ V)
      (W : R.left.Opens) (l : DSections MR W),
      Carries (prod.associator P Q R).hom a.hom
        ((pair P (Q ⨯ R) MP (((ext Q R).obj MQ).obj MR)).app U _ m
          ((pair Q R MQ MR).app V W n l))
        ((pair (P ⨯ Q) R (((ext P Q).obj MP).obj MQ) MR).app _ W
          ((pair P Q MP MQ).app U V m n) l)) :
    let MU := ((ext P Q).obj MP).obj MQ
    let MV := ((ext Q R).obj MQ).obj MR
    let MW := ((ext P (Q ⨯ R)).obj MP).obj MV
    let F := (ext (P ⨯ Q) R).flip.obj MR
    let F' := (ext P (Q ⨯ R)).obj MP
    let g := prod.map (𝟙 (P ⨯ Q)) (𝟙 R)
    let g' := prod.map (𝟙 P) (𝟙 (Q ⨯ R))
    let α := (prod.associator P Q R).hom
    ∃ (θ : (modulePullback g).obj (((ext (P ⨯ Q) R).obj MU).obj MR) ⟶
        F.obj ((modulePullback (𝟙 (P ⨯ Q))).obj MU))
      (θ' : (modulePullback g').obj (((ext P (Q ⨯ R)).obj MP).obj MV) ⟶
        F'.obj ((modulePullback (𝟙 (Q ⨯ R))).obj MV))
      (γ : (modulePullback (g ≫ α)).obj MW ⟶
        (modulePullback g).obj ((modulePullback α).obj MW))
      (γ' : (modulePullback (g' ≫ 𝟙 _)).obj MW ⟶
        (modulePullback g').obj ((modulePullback (𝟙 _)).obj MW))
      (γT : (modulePullback (g ≫ α)).obj MW ⟶
        (modulePullback α).obj ((modulePullback (g' ≫ 𝟙 _)).obj MW)),
      IsPairingPullback g (pair (P ⨯ Q) R MU MR)
        (pair (P ⨯ Q) R ((modulePullback (𝟙 (P ⨯ Q))).obj MU) MR)
        (fun _ => transferUnitOn (𝟙 _) MU le_rfl)
        (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
      IsPairingPullback g' (pair P (Q ⨯ R) MP MV)
        (pair P (Q ⨯ R) MP ((modulePullback (𝟙 (Q ⨯ R))).obj MV))
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn (𝟙 _) MV le_rfl) θ' ∧
      IsPullbackComposition (rfl : g ≫ α = _) MW γ ∧
      IsPullbackComposition (rfl : g' ≫ 𝟙 _ = _) MW γ' ∧
      IsPullbackComposition (associator_comp_map_id P Q R) MW γT ∧
      γ ≫ (modulePullback g).map a.hom ≫ θ ≫
          F.map ((transferPullbackIdIso (P ⨯ Q)).hom.app MU) =
        γT ≫ (modulePullback α).map (γ' ≫ (modulePullback g').map
            ((transferPullbackIdIso _).hom.app MW) ≫ θ' ≫
          F'.map ((transferPullbackIdIso (Q ⨯ R)).hom.app MV)) ≫
            a.hom ∧
      IsIso (γ ≫ (modulePullback g).map a.hom ≫ θ ≫
          F.map ((transferPullbackIdIso (P ⨯ Q)).hom.app MU)) := by
  intro MU MV MW F F' g g' α
  obtain ⟨θ, hθ, iθ, cθ⟩ := exists_pairingPullback_id_left hmap hpull MU MR
  obtain ⟨θ', hθ', cθ'⟩ := exists_pairingPullback_id_right hmap hpull MP MV
  obtain ⟨γ, _, hγ⟩ := exists_isPullbackComposition (rfl : g ≫ α = _) MW
  obtain ⟨γ', _, hγ'⟩ := exists_isPullbackComposition (rfl : g' ≫ 𝟙 _ = _) MW
  obtain ⟨γT, _, hγT⟩ := exists_isPullbackComposition (associator_comp_map_id P Q R) MW
  have : IsIso (θ ≫ F.map ((transferPullbackIdIso (P ⨯ Q)).hom.app MU)) := iθ
  refine ⟨θ, θ', γ, γ', γT, hθ, hθ', hγ, hγ', hγT, ?_, inferInstance⟩
  refine Carries.hom_ext (IsGeneratedBy.pairing _ (isGeneratedBy_univ MP)
    (hgen Q R MQ MR) (hgen P (Q ⨯ R) MP MV)) ?_
  rintro _ ⟨⟨U, m⟩, -, _, ⟨⟨V, n⟩, -, ⟨V', l⟩, -, rfl⟩, rfl⟩
  exact ⟨_, _, Carries.comp hγ (ha U m V n V' l)
      (cθ _ V' _ l),
    Carries.comp hγT (Carries.comp hγ' (carries_transferPullbackIdIso MW _) (cθ' U _ m _))
      (ha U m V n V' l)⟩

end Generic

variable (P Q R : Over (Spec (CommRingCat.of k))) [Smooth P.hom] [Smooth Q.hom] [Smooth R.hom]

variable (MP : SheafOfModules.{u} (differentialOperatorSheaf P))
  (MQ : SheafOfModules.{u} (differentialOperatorSheaf Q))
  (MR : SheafOfModules.{u} (differentialOperatorSheaf R))

/-- **The comparisons on a threefold product**, and their two composites
`(g ≫ α)^* (M ⊠ (N ⊠ L)) ⟶ (M ⊠ N) ⊠ L`, which are equal and invertible. -/
theorem exists_associativityComparisons :
    let MU := ((externalProduct P Q).obj MP).obj MQ
    let MV := ((externalProduct Q R).obj MQ).obj MR
    let MW := ((externalProduct P (Q ⨯ R)).obj MP).obj MV
    let F := (externalProduct (P ⨯ Q) R).flip.obj MR
    let F' := (externalProduct P (Q ⨯ R)).obj MP
    let g := prod.map (𝟙 (P ⨯ Q)) (𝟙 R)
    let g' := prod.map (𝟙 P) (𝟙 (Q ⨯ R))
    let α := (prod.associator P Q R).hom
    ∃ (θ : (modulePullback g).obj (((externalProduct (P ⨯ Q) R).obj MU).obj MR) ⟶
        F.obj ((modulePullback (𝟙 (P ⨯ Q))).obj MU))
      (θ' : (modulePullback g').obj (((externalProduct P (Q ⨯ R)).obj MP).obj MV) ⟶
        F'.obj ((modulePullback (𝟙 (Q ⨯ R))).obj MV))
      (γ : (modulePullback (g ≫ α)).obj MW ⟶
        (modulePullback g).obj ((modulePullback α).obj MW))
      (γ' : (modulePullback (g' ≫ 𝟙 _)).obj MW ⟶
        (modulePullback g').obj ((modulePullback (𝟙 _)).obj MW))
      (γT : (modulePullback (g ≫ α)).obj MW ⟶
        (modulePullback α).obj ((modulePullback (g' ≫ 𝟙 _)).obj MW)),
      IsPairingPullback g (externalPairing (P ⨯ Q) R MU MR)
        (externalPairing (P ⨯ Q) R ((modulePullback (𝟙 (P ⨯ Q))).obj MU) MR)
        (fun _ => transferUnitOn (𝟙 _) MU le_rfl)
        (fun O => restrictDSection MR (le_of_eq rfl : (𝟙 R : R ⟶ R).left ⁻¹ᵁ O ≤ O)) θ ∧
      IsPairingPullback g' (externalPairing P (Q ⨯ R) MP MV)
        (externalPairing P (Q ⨯ R) MP ((modulePullback (𝟙 (Q ⨯ R))).obj MV))
        (fun O => restrictDSection MP (le_of_eq rfl : (𝟙 P : P ⟶ P).left ⁻¹ᵁ O ≤ O))
        (fun _ => transferUnitOn (𝟙 _) MV le_rfl) θ' ∧
      IsPullbackComposition (rfl : g ≫ α = _) MW γ ∧
      IsPullbackComposition (rfl : g' ≫ 𝟙 _ = _) MW γ' ∧
      IsPullbackComposition (associator_comp_map_id P Q R) MW γT ∧
      γ ≫ (modulePullback g).map (externalProductAssociator P Q R MP MQ MR).hom ≫ θ ≫
          F.map ((transferPullbackIdIso (P ⨯ Q)).hom.app MU) =
        γT ≫ (modulePullback α).map (γ' ≫ (modulePullback g').map
            ((transferPullbackIdIso _).hom.app MW) ≫ θ' ≫
          F'.map ((transferPullbackIdIso (Q ⨯ R)).hom.app MV)) ≫
            (externalProductAssociator P Q R MP MQ MR).hom ∧
      IsIso (γ ≫ (modulePullback g).map (externalProductAssociator P Q R MP MQ MR).hom ≫ θ ≫
          F.map ((transferPullbackIdIso (P ⨯ Q)).hom.app MU)) :=
  exists_associativityComparisons_of_map
    (fun _ _ _ _ _ _ _ _ a b => externalProduct_map_externalPairing a b)
    (fun X Y _ _ => exists_pairingPullbackIso (𝟙 X) (𝟙 Y)) P Q R MP MQ MR
    (fun X Y _ _ => isGeneratedBy_externalPairing X Y) (externalProductAssociator P Q R MP MQ MR)
    (fun _ m _ n _ l => carries_externalProductAssociator P Q R MP MQ MR m n l)

/-- The functions of a non-empty space are not killed by two. -/
theorem structureModule_id_add_id_ne_zero (X : Over (Spec (CommRingCat.of k))) [Nonempty X.left] :
    𝟙 (structureModule X) + 𝟙 (structureModule X) ≠ 0 := fun h => by
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary X.left, trivial⟩⟩
  have : CharZero Γ(X.left, ⊤) :=
    charZero_of_injective_algebraMap (algebraMap k Γ(X.left, ⊤)).injective
  exact two_ne_zero (α := Γ(X.left, ⊤)) (one_add_one_eq_two.symm.trans
    (congrArg (fun f : structureModule X ⟶ structureModule X =>
      f.val.app (op ⊤) (1 : Γ(X.left, ⊤))) h))

/-- An invertible map into `(O ⊠ O) ⊠ O` on non-empty spaces is not killed by two. -/
theorem add_self_ne_zero_of_structureModule [Nonempty ((P ⨯ Q) ⨯ R).left]
    {E : SheafOfModules.{u} (differentialOperatorSheaf ((P ⨯ Q) ⨯ R))}
    (f : E ⟶ ((externalProduct (P ⨯ Q) R).obj
      (((externalProduct P Q).obj (structureModule P)).obj (structureModule Q))).obj
        (structureModule R)) [IsIso f] : f + f ≠ 0 := fun h => by
  have e : _ ≅ structureModule ((P ⨯ Q) ⨯ R) := externalProductStructureIso (P ⨯ Q) R _ ≪≫
    (modulePullback (prod.fst : (P ⨯ Q) ⨯ R ⟶ P ⨯ Q)).mapIso
      (externalProductStructureIso P Q _ ≪≫ transferPullbackEvalIso (prod.fst : P ⨯ Q ⟶ P)) ≪≫
    transferPullbackEvalIso (prod.fst : (P ⨯ Q) ⨯ R ⟶ P ⨯ Q)
  refine structureModule_id_add_id_ne_zero ((P ⨯ Q) ⨯ R) ?_
  calc 𝟙 _ + 𝟙 _ = e.inv ≫ inv f ≫ (f + f) ≫ e.hom := by simp
    _ = 0 := by rw [h, zero_comp, comp_zero, comp_zero]

end LanglandsSatake
end
