/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplit
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPush
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedRestrictionParts
import Canon.Lemmas.LanglandsSatake.ExternalProduct.SectionPullback
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct
import Canon.Lemmas.LanglandsSatake.InverseImage.SmoothPullbackSingle
import Canon.Lemmas.LanglandsSatake.Pinning.InverseImageDegreeZero

/-!
# External products and the right adjoint of a closed pushforward, part by part

Let `s : V ⟶ W` be a closed immersion and `s' = s × 1`.  Over the product of the part of `V` with
dimensions `(a, b)` and a part of `Y`, the right adjoint of the pushforward along `s'` takes
`K ⊠ N` to `R K ⊠ N`, `R` that of `s`: naturally in `K` for the functions `N = O`, and naturally
in `N` for every `K`.

## Main results

* `LanglandsSatake.nonempty_externalProduct_flip_structureModule_iso`
* `LanglandsSatake.nonempty_restrict_pullback_embeddingRestriction_iso`
* `LanglandsSatake.nonempty_restrict_externalProduct_embeddingRestriction_iso`
-/

noncomputable section

universe v₁ v₂ u₁ u₂ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.RelativeBimodule DerivedCategory

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] {V W Y : Over (Spec (CommRingCat.of k))}

section Functors

variable {A B C D E R A' D' : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* R] [Category* A'] [Category* D']

/-- Isomorphic functors on a full subcategory are isomorphic on every functor into it. -/
private theorem nonempty_comp_iso_of_lift (P : ObjectProperty D) (S : A ⥤ D)
    (h : ∀ X, P (S.obj X)) {F G : D ⥤ E} (e : P.ι ⋙ F ≅ P.ι ⋙ G) : Nonempty (S ⋙ F ≅ S ⋙ G) :=
  ⟨Functor.isoWhiskerLeft (P.lift S h) e⟩

/-- The exchange of an exact functor and the homology of a derived one, in three steps. -/
private theorem nonempty_homology_exchange {P : A ⥤ B} {S : B ⥤ D} {I : D ⥤ E} {H : E ⥤ C}
    {S' : A ⥤ D'} {J : D' ⥤ D} (i : S' ⋙ J ≅ P ⋙ S) {K : D' ⥤ A'} {L M : A' ⥤ E}
    (j : S' ⋙ J ⋙ I ≅ S' ⋙ K ⋙ L) (m : (S' ⋙ K) ⋙ L ≅ (S' ⋙ K) ⋙ M) {H' : A' ⥤ R} {Q : R ⥤ C}
    (h : M ⋙ H ≅ H' ⋙ Q) : Nonempty (P ⋙ S ⋙ I ⋙ H ≅ (S' ⋙ K ⋙ H') ⋙ Q) :=
  ⟨Functor.isoWhiskerRight i.symm (I ⋙ H) ≪≫ Functor.isoWhiskerRight j H ≪≫
    Functor.isoWhiskerRight m H ≪≫ Functor.isoWhiskerLeft (S' ⋙ K) h⟩

/-- A functor read off its values after a restriction, along an exchange. -/
private theorem nonempty_restrict_iso_of_exchange {F P : A ⥤ B} (u : F ≅ P) {N : B ⥤ C} {r : C ⥤ R}
    {S : B ⥤ D} {I : D ⥤ E} {H : E ⥤ C} (a : N ⋙ r ≅ S ⋙ I ⋙ H ⋙ r) {T N' : A ⥤ A'}
    {F' P' : A' ⥤ C} (u' : F' ≅ P') (c : P ⋙ S ⋙ I ⋙ H ≅ T ⋙ P')
    (g : N' ⋙ F' ⋙ r ≅ T ⋙ F' ⋙ r) : Nonempty ((F ⋙ N) ⋙ r ≅ (N' ⋙ F') ⋙ r) :=
  ⟨Functor.isoWhiskerRight u (N ⋙ r) ≪≫ Functor.isoWhiskerLeft P a ≪≫
    Functor.isoWhiskerRight c r ≪≫ Functor.isoWhiskerLeft T (Functor.isoWhiskerRight u'.symm r) ≪≫
    g.symm⟩

/-- The same for functors of two variables, one of them fixed. -/
private theorem nonempty_restrict_obj_iso_of_exchange {F : A ⥤ A' ⥤ B} {X : A} {N : B ⥤ C}
    {r : C ⥤ R} {S : B ⥤ D} {I : D ⥤ E} {H : E ⥤ C} (a : N ⋙ r ≅ S ⋙ I ⋙ H ⋙ r)
    {F' : D' ⥤ A' ⥤ C} {Y Z : D'} (c : F.flip.flip.obj X ⋙ S ⋙ I ⋙ H ≅ F'.flip.flip.obj Y)
    (g : (F' ⋙ (Functor.whiskeringRight _ _ _).obj r).obj Z ≅
      (F' ⋙ (Functor.whiskeringRight _ _ _).obj r).obj Y) :
    Nonempty ((F.obj X ⋙ N) ⋙ r ≅ F'.obj Z ⋙ r) :=
  ⟨Functor.isoWhiskerLeft (F.obj X) a ≪≫ Functor.isoWhiskerRight c r ≪≫ g.symm⟩

/-- An exchange of functors in the first variable is one for every fixed first value. -/
private theorem nonempty_flip_exchange {F : A ⥤ A' ⥤ B} {F' : D' ⥤ A' ⥤ C} {T' : B ⥤ C} {T : A ⥤ D'}
    (κ : F ⋙ (Functor.whiskeringRight _ _ _).obj T' ≅ T ⋙ F') :
    Nonempty (F.flip ⋙ (Functor.whiskeringRight _ _ _).obj T' ≅
      F'.flip ⋙ (Functor.whiskeringLeft _ _ _).obj T) :=
  ⟨NatIso.ofComponents
    (fun N => NatIso.ofComponents (fun M => (κ.app M).app N)
      fun f => congr_app (κ.hom.naturality f) N)
    fun g => NatTrans.ext <| funext fun M => (κ.hom.app M).naturality g⟩

/-- A functor of two variables additive in the first one stays so after an additive functor. -/
private theorem additive_comp_whiskeringRight [Preadditive D'] [Preadditive C] [Preadditive R]
    (F : D' ⥤ A' ⥤ C) (r : C ⥤ R) [r.Additive] (h : ∀ N, (F.flip.obj N).Additive) :
    (F ⋙ (Functor.whiskeringRight _ _ _).obj r).Additive :=
  ⟨fun {_ _ f g} => NatTrans.ext <| funext fun N => by
    change r.map ((F.flip.obj N).map (f + g)) = _
    rw [(h N).map_add, Functor.map_add]
    rfl⟩

end Functors

section Split

variable [Smooth V.hom] [Smooth W.hom] [CompactSpace V.left] (s : V ⟶ W) {E : Type u₁}
  [Category.{v₁} E] [Preadditive E]
  (F : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤ E) [F.Additive]

/-- The split of the modules by the parts of constant dimensions. -/
def dimensionPairSplitFamily :=
  haveI := finite_nonempty_of_cover (pairwise_disjoint_dimensionPairLocus s)
    (iSup_dimensionPairLocus s)
  restrictSplitFamily (R := differentialOperatorSheaf V)
    (W := fun i : {i // dimensionPairLocus s i ≠ ⊥} => dimensionPairLocus s i.1)
    (fun _ _ h => pairwise_disjoint_dimensionPairLocus s fun e => h (Subtype.ext e))
    (iSup_nonempty_parts (iSup_dimensionPairLocus s))

variable (p : ℕ × ℕ)
  (hF : ∀ L, IsZero ((restrictModules (dimensionPairLocus s p)
    (differentialOperatorSheaf V)).obj L) → IsZero (F.obj L))

include hF in
/-- A functor seeing only one part takes natural isomorphisms there to natural isomorphisms. -/
theorem nonempty_comp_iso_of_part {B : Type u₂} [Category.{v₂} B]
    {Φ Φ' : B ⥤ SheafOfModules.{u} (differentialOperatorSheaf V)}
    (φ : Φ ⋙ restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V) ≅
      Φ' ⋙ restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)) :
    Nonempty (Φ ⋙ F ≅ Φ' ⋙ F) := by
  have := finite_nonempty_of_cover (pairwise_disjoint_dimensionPairLocus s)
    (iSup_dimensionPairLocus s)
  refine ⟨(dimensionPairSplitFamily s).whiskerIsoOfParts (F := F)
    (s := {i : {i // dimensionPairLocus s i ≠ ⊥} | i.1 = p})
    (fun i hi N => hF _ ?_) fun i hi => ?_⟩
  · exact isZero_restrictModules_directImageModules
      (pairwise_disjoint_dimensionPairLocus s hi) N
  · obtain ⟨i, hp⟩ := i
    obtain rfl : i = p := hi
    exact φ

include hF in
/-- A functor seeing only one part takes modules isomorphic there to isomorphic objects. -/
theorem nonempty_obj_iso_of_part {M M' : SheafOfModules.{u} (differentialOperatorSheaf V)}
    (e : (restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)).obj M ≅
      (restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)).obj M') :
    Nonempty (F.obj M ≅ F.obj M') := by
  obtain ⟨η⟩ := nonempty_comp_iso_of_part s F p hF
    (Φ := (Functor.const (Discrete PUnit.{1})).obj M)
    (Φ' := (Functor.const (Discrete PUnit.{1})).obj M')
    (NatIso.ofComponents (fun _ => e) (by simp))
  exact ⟨η.app ⟨⟨⟩⟩⟩

end Split

/-- Over the product of a part of constant dimensions and a part of `Y` the dimensions are
constant. -/
theorem le_dimensionPairLocus_prodMap (s : V ⟶ W) (p : ℕ × ℕ) (e : ℕ) :
    (prod.fst : V ⨯ Y ⟶ V).left ⁻¹ᵁ dimensionPairLocus s p ⊓
        (prod.snd : V ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y e ≤
      dimensionPairLocus (prod.map s (𝟙 Y)) (p.1 + e, p.2 + e) := fun z hz =>
  ⟨mem_dimensionLocus_prod hz.1.1 hz.2, mem_dimensionLocus_prod
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_fst, Over.comp_left,
      Scheme.Hom.comp_apply]; exact hz.1.2)
    (by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_snd, Category.comp_id]
        exact hz.2)⟩

variable [CharZero k] [Smooth V.hom] [Smooth W.hom] [Smooth Y.hom]

section Unit

variable (V Y) [Smooth (V ⨯ Y).hom]

omit [Smooth V.hom] in
/-- **The external product with the functions is the inverse image along the projection**,
naturally. -/
theorem nonempty_externalProduct_flip_structureModule_iso :
    Nonempty ((externalProduct V Y).flip.obj (structureModule Y) ≅
      modulePullback (prod.fst : V ⨯ Y ⟶ V)) := by
  obtain ⟨e⟩ := nonempty_externalProduct_flip_obj_iso (X := V) (structureModule Y)
  let t : (tensorFunctor (V ⨯ Y)).flip.obj ((transferBimodule
      (prod.snd : V ⨯ Y ⟶ Y)).sheafTensorOnSheaves.obj (structureModule Y)) ≅ 𝟭 _ :=
    (tensorFunctor (V ⨯ Y)).flip.mapIso (transferPullbackEvalIso (prod.snd : V ⨯ Y ⟶ Y)) ≪≫
      tensorFunctorUnit.symm
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _ t ≪≫ Functor.rightUnitor _⟩

end Unit

variable [IsAlgClosed k] [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom]
  [QuasiCompact (V ⨯ Y).hom] (s : V ⟶ W) [IsClosedImmersion s.left]
  [IsClosedImmersion (prod.map s (𝟙 Y)).left] (p : ℕ × ℕ) (e : ℕ) {D : (V ⨯ Y).left.Opens}
  (hD : D ≤ (prod.fst : V ⨯ Y ⟶ V).left ⁻¹ᵁ dimensionPairLocus s p ⊓
    (prod.snd : V ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y e)

include hD in
/-- **Over such a part the right adjoints commute with inverse images from the first factor**,
naturally in the module. -/
theorem nonempty_restrict_pullback_embeddingRestriction_iso :
    Nonempty (((externalProduct W Y).flip.obj (structureModule Y) ⋙
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y)) ≅
      ((transferBimoduleLeft s).embeddingRestriction ⋙
        (externalProduct V Y).flip.obj (structureModule Y)) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y))) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  have : CompactSpace V.left := compactSpace_of_quasiCompact V
  have : Smooth (prod.fst : W ⨯ Y ⟶ W).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left W Y).flip inferInstance
  have : Smooth (prod.fst : V ⨯ Y ⟶ V).left :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_prod_left V Y).flip inferInstance
  let s' := prod.map s (𝟙 Y)
  let fW : W ⨯ Y ⟶ W := prod.fst
  let fV : V ⨯ Y ⟶ V := prod.fst
  let d : ℤ := (p.1 : ℤ) - p.2
  let r := restrictModules D (differentialOperatorSheaf (V ⨯ Y))
  let rp := restrictModules (dimensionPairLocus s p) (differentialOperatorSheaf V)
  have hd : ((p.1 + e : ℕ) : ℤ) - (p.2 + e : ℕ) = d := by push_cast; ring
  obtain ⟨a'⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s' (p.1 + e, p.2 + e)
    (hD.trans (le_dimensionPairLocus_prodMap s p e))
  rw [hd] at a'
  obtain ⟨a⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s p
    (le_refl (dimensionPairLocus s p))
  -- inverse images compose, and that along the projection is exact
  have := preservesFiniteLimits_transferPullback fV
  have := preservesFiniteColimits_transferPullback fV
  obtain ⟨j⟩ := nonempty_comp_iso_of_lift
    (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf W))).bounded
    (singleFunctor _ 0) (fun M => ⟨⟨0, inferInstance⟩, 0, inferInstance⟩)
    (derivedInverseImageCompIso s' fW ≪≫
      Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun g => derivedInverseImage g)
        (prod.map_fst s (𝟙 Y)))) ≪≫ (derivedInverseImageCompIso fV s).symm)
  obtain ⟨m⟩ := nonempty_comp_iso_of_lift
    (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf V))).minus
    (singleFunctor _ 0 ⋙ derivedInverseImage s)
    (fun M => ⟨0, isLE_derivedInverseImage_single s M⟩)
    ((isStalkFlat_transferBimodule fV).derivedTensorIsoOfFlat (constantsHom V))
  obtain ⟨c⟩ := nonempty_homology_exchange (derivedInverseImageSingleIso fW 0) j m
    ((modulePullback fV).mapDerivedHomologyIso d)
  let F := (externalProduct V Y).flip.obj (structureModule Y) ⋙ r
  obtain ⟨g⟩ := nonempty_comp_iso_of_part s F p
    (fun L hL => isZero_restrictModules_externalProduct (structureModule Y)
      (hD.trans inf_le_left) hL) (Φ := (transferBimoduleLeft s).embeddingRestriction)
    (Φ' := singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ d)
    (a ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm)
  obtain ⟨uW⟩ := nonempty_externalProduct_flip_structureModule_iso W Y
  obtain ⟨uV⟩ := nonempty_externalProduct_flip_structureModule_iso V Y
  exact nonempty_restrict_iso_of_exchange uW a' uV c g

include hD in
/-- **Over such a part the right adjoints commute with external products**, naturally in the
second factor. -/
theorem nonempty_restrict_externalProduct_embeddingRestriction_iso
    (K : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    Nonempty (((externalProduct W Y).obj K ⋙
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y)) ≅
      (externalProduct V Y).obj ((transferBimoduleLeft s).embeddingRestriction.obj K) ⋙
          restrictModules D (differentialOperatorSheaf (V ⨯ Y))) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  have : CompactSpace V.left := compactSpace_of_quasiCompact V
  let s' := prod.map s (𝟙 Y)
  let r := restrictModules D (differentialOperatorSheaf (V ⨯ Y))
  rcases eq_or_ne D ⊥ with rfl | hne
  · have hzero : ∀ M, IsZero (r.obj M) := fun M =>
      isZero_restrictModules_of_isZeroOn (isZeroOn_bot M)
    exact ⟨NatIso.ofComponents (fun N => (hzero _).iso (hzero _))
      fun _ => (hzero _).eq_of_tgt _ _⟩
  obtain ⟨z, hz⟩ := (Opens.ne_bot_iff_nonempty _).1 hne
  have hle := SixOperations.le_of_mem_dimensionPairLocus s (hD hz).1
  have hd : (p.1 : ℤ) - p.2 = -((p.2 - p.1 : ℕ) : ℤ) := by omega
  have hd' : ((p.1 + e : ℕ) : ℤ) - (p.2 + e : ℕ) = -((p.2 - p.1 : ℕ) : ℤ) := by omega
  obtain ⟨a'⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s' (p.1 + e, p.2 + e)
    (hD.trans (le_dimensionPairLocus_prodMap s p e))
  rw [hd'] at a'
  obtain ⟨a⟩ := nonempty_restrict_embeddingRestriction_iso.{u + 1, u + 1} s p
    (le_refl (dimensionPairLocus s p))
  rw [hd] at a
  let E := externalProductBaseExchange (Y := Y) s
  let D₀ : singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ 0 ≅ modulePullback s :=
    derivedTensorSingleHomologyIso _ _
  let D₀' : singleFunctor _ 0 ⋙ derivedInverseImage s' ⋙ homologyFunctor _ 0 ≅ modulePullback s' :=
    derivedTensorSingleHomologyIso _ _
  let κ₀ : externalProduct W Y ⋙ (Functor.whiskeringRight _ _ _).obj
        (singleFunctor _ 0 ⋙ derivedInverseImage s' ⋙ homologyFunctor _ 0) ≅
      (singleFunctor _ 0 ⋙ derivedInverseImage s ⋙ homologyFunctor _ 0) ⋙ externalProduct V Y :=
    Functor.isoWhiskerLeft _ ((Functor.whiskeringRight _ _ _).mapIso D₀') ≪≫ E.symm ≪≫
      Functor.isoWhiskerRight D₀.symm _
  obtain ⟨κ⟩ := nonempty_flip_exchange κ₀
  have : ∀ N, ((externalProduct W Y).flip.obj N).Additive := fun N =>
    Functor.additive_of_preserves_binary_products _
  have : ∀ N, ((externalProduct V Y).flip.obj N).Additive := fun N =>
    Functor.additive_of_preserves_binary_products _
  obtain ⟨c⟩ := nonempty_homology_exchange_natural (derivedInverseImage s') (derivedInverseImage s)
    (externalProduct W Y).flip (externalProduct V Y).flip κ
    (fun M => by
      obtain ⟨Q, π, hπ, hQ⟩ := exists_epi_projective_stalks M
      exact ⟨Q, π, hπ, fun i hi =>
        ⟨fun N => isZero_homology_derivedInverseImage_externalProduct s N Q hQ hi.ne,
          isZero_homology_derivedInverseImage_of_projective s Q hQ hi.ne⟩⟩) K (p.2 - p.1)
  let F := externalProduct V Y ⋙ (Functor.whiskeringRight _ _ _).obj r
  have : F.Additive := additive_comp_whiskeringRight _ r inferInstance
  obtain ⟨g⟩ := nonempty_obj_iso_of_part s F p
    (fun L hL => Functor.isZero _ fun N =>
      isZero_restrictModules_externalProduct N (hD.trans inf_le_left) hL)
    (M := (transferBimoduleLeft s).embeddingRestriction.obj K)
    (M' := (homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf V))
      (-((p.2 - p.1 : ℕ) : ℤ))).obj ((derivedInverseImage s).obj ((singleFunctor _ 0).obj K)))
    (a.app K)
  exact nonempty_restrict_obj_iso_of_exchange a' c g

end LanglandsSatake

end
