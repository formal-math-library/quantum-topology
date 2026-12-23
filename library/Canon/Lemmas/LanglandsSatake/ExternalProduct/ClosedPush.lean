/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.LanglandsSatake.Exact.SupportedClosed
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ShriekPullbackProduct
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.LanglandsSatake.Level.Spreading

/-!
# External products and direct images along closed immersions

Let `γ : X₀ ⟶ X` be a closed immersion. The external product `γ_* M ⊠ N` is zero off the image of
`γ × 1`, so by Kashiwara's equivalence it is `(γ × 1)_*` of its extraordinary inverse image.

## Main results

* `LanglandsSatake.nonempty_externalProduct_pushforward_iso`: `γ_* M ⊠ N = (γ × 1)_* (M ⊠ N)`.
* `LanglandsSatake.nonempty_shriekPullback_pushforward_iso`: `γ^! γ_* M = M`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory

namespace LanglandsSatake

variable {k : Type u} [Field k]

/-- A product of smooth varieties is smooth. -/
theorem smooth_prodVariety (X Y : SmoothVariety k) : Smooth (prodVariety X Y).obj.hom :=
  (prodVariety X Y).property.1

/-- A product of smooth varieties is quasi-compact. -/
theorem quasiCompact_prodVariety (X Y : SmoothVariety k) : QuasiCompact (prodVariety X Y).obj.hom :=
  (prodVariety X Y).property.2.2

attribute [local instance] smooth_prodVariety quasiCompact_prodVariety

/-- Every module vanishes on the empty open. -/
theorem isZeroOn_bot {X : Over (Spec (CommRingCat.of k))}
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : IsZeroOn M (⊥ : X.left.Opens) :=
  fun V hV => subsingleton_of_forall_eq (0 : DSections M V) fun _ =>
    dSections_ext_nhds fun z hz => (Set.notMem_empty z (hV hz)).elim

/-- A closed immersion times the identity is one. -/
theorem isClosedImmersion_prodVarietyMap {X₀ X : SmoothVariety k} (γ : X₀ ⟶ X)
    [IsClosedImmersion (toSchemeHom γ)] (Y : SmoothVariety k) :
    IsClosedImmersion (toSchemeHom (prodVarietyMap γ Y)) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_prodVarietyFst X₀ X Y γ) ‹_›

/-- The image of a closed immersion times the identity is the preimage of the image. -/
theorem mem_range_prodVarietyMap {X₀ X : SmoothVariety k} (γ : X₀ ⟶ X) (Y : SmoothVariety k)
    {p : (prodVariety X Y).obj.left} (hp : toSchemeHom (prodVarietyFst X Y) p ∈
      Set.range (toSchemeHom γ)) : p ∈ Set.range (toSchemeHom (prodVarietyMap γ Y)) := by
  obtain ⟨x, hx⟩ := hp
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_prodVarietyFst X₀ X Y γ) x p hx
  exact ⟨z, hz⟩

/-- An object fixed by a pair of lifted functors, compared through them. -/
theorem nonempty_iso_of_lift_comp {C D₀ D : Type*} [Category* C] [Category* D₀] [Category* D]
    (S : C ⥤ D) [S.Full] [S.Faithful] (p : ObjectProperty D) (p₀ : ObjectProperty D₀)
    {G : D ⥤ D₀} {F : D₀ ⥤ D} {hG} {hF} {A B : C} (hA : p (S.obj A)) {B₀ : D₀}
    (e : (p.lift (p₀.ι ⋙ F) hF).obj ((p₀.lift (p.ι ⋙ G) hG).obj ⟨S.obj A, hA⟩) ≅ ⟨S.obj A, hA⟩)
    (f : G.obj (S.obj A) ≅ B₀) (s : F.obj B₀ ≅ S.obj B) : Nonempty (A ≅ B) :=
  ⟨S.preimageIso (p.ι.mapIso e.symm ≪≫ F.mapIso f ≪≫ s)⟩

/-- An inverse image of a module is a module, read at equal spaces. -/
theorem nonempty_shriekPullback_single_iso_congr [CharZero k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {T T' Z Z' : Over (Spec (CommRingCat.of k))} [Smooth T.hom] [Smooth T'.hom] [Smooth Z.hom]
    [Smooth Z'.hom] [QuasiCompact T.hom] [QuasiCompact T'.hom] (hT : T = T') (hZ : Z = Z')
    {g : T ⟶ Z} {g' : T' ⟶ Z'} (hg : g ≍ g') {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {A' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hA : A ≍ A')
    {B : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {B' : SheafOfModules.{u} (differentialOperatorSheaf T')} (hB : B ≍ B')
    (e : Nonempty ((shriekPullback g).obj ((singleFunctor _ 0).obj A) ≅
      (singleFunctor _ 0).obj B)) :
    Nonempty ((shriekPullback g').obj ((singleFunctor _ 0).obj A') ≅
      (singleFunctor _ 0).obj B') := by
  subst hT hZ
  cases hg
  cases hA
  cases hB
  exact e

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X₀ X Y : SmoothVariety k}

include I in
/-- **`γ_* M ⊠ N = (γ × 1)_* (M ⊠ N)`**, once `(γ × 1)^!` of the left side is `M ⊠ N`. -/
theorem nonempty_externalProduct_pushforward_iso_of_pullback (γ : X₀ ⟶ X)
    [IsClosedImmersion (toSchemeHom γ)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N)
    (f : (shriekPullback (prodVarietyMap γ Y).hom).obj ((singleFunctor _ 0).obj
          (((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N)) ≅
        (singleFunctor _ 0).obj (((externalProduct X₀.obj Y.obj).obj M).obj N)) :
    Nonempty (((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N ≅
      (pushforwardDModule (prodVarietyMap γ Y).hom).obj
        (((externalProduct X₀.obj Y.obj).obj M).obj N)) := by
  have := X₀.property.1
  have := X.property.1
  have := Y.property.1
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  have := isClosedImmersion_prodVarietyMap γ Y
  have : IsClosedImmersion (prodVarietyMap γ Y).hom.left := this
  let g := prodVarietyMap γ Y
  let R := Set.range (toSchemeHom γ)
  have hR : IsClosed R := (toSchemeHom γ).isClosedEmbedding.isClosed_range
  have hE : IsHolonomicDModule
      (((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N) :=
    isHolonomicDModule_externalProduct (prodVariety X Y).property.1
      (isHolonomicDModule_pushforward γ hM) hN
  let U : (prodVariety X Y).obj.left.Opens :=
    ⟨(toSchemeHom (prodVarietyFst X Y) ⁻¹' R)ᶜ,
      (hR.preimage (toSchemeHom (prodVarietyFst X Y)).continuous).isOpen_compl⟩
  have hzero : IsZeroOn
      (((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N) U := by
    refine isZeroOn_externalProduct hR isClosed_univ (fun V hV => ?_) (fun V hV => ?_) U ?_
    · refine (isZeroOn_pushforwardDModule_iff γ.hom M).2 ?_
      rw [show γ.hom.left ⁻¹ᵁ V = ⊥ from
        Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx =>
          Set.disjoint_left.1 hV hx ⟨x, rfl⟩)]
      exact isZeroOn_bot M
    · rw [show V = ⊥ from Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx =>
        Set.disjoint_left.1 hV hx (Set.mem_univ x))]
      exact isZeroOn_bot N
    · exact Set.disjoint_left.2 fun x hx hx' => hx hx'.1
  let E : Hol.{w} (prodVariety X Y) := ⟨_, holonomicComplexes_single _ hE⟩
  obtain ⟨e⟩ := nonempty_push_pull_iso_of_vanishesOn P I g U
    (fun p => or_iff_not_imp_left.2 fun hp => mem_range_prodVarietyMap γ Y (not_not.1 hp))
    ((vanishesOn_single_iff I U E hE.1.1 (Iso.refl _)).2 hzero)
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso g.hom
    (((externalProduct X₀.obj Y.obj).obj M).obj N)
  exact nonempty_iso_of_lift_comp
    (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety X Y).obj)) 0)
    (holonomicComplexes (prodVariety X Y).obj) (holonomicComplexes (prodVariety X₀ Y).obj)
    (G := shriekPullback g.hom) (F := directImage g.hom)
    (holonomicComplexes_single _ hE) e f s

include I in
omit [IsAlgClosed k] in
/-- The extraordinary inverse image of a direct image along a closed immersion is the module. -/
theorem nonempty_shriekPullback_pushforward_iso (γ : X₀ ⟶ X) [IsClosedImmersion (toSchemeHom γ)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)} (hM : IsHolonomicDModule M) :
    haveI := X₀.property.1
    haveI := X₀.property.2.2
    haveI := X.property.1
    Nonempty ((shriekPullback γ.hom).obj ((singleFunctor _ 0).obj
        ((pushforwardDModule γ.hom).obj M)) ≅ (singleFunctor _ 0).obj M) := by
  have := X₀.property.1
  have := X.property.1
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  let K : Hol.{w} X₀ := ⟨_, holonomicComplexes_single _ hM⟩
  obtain ⟨e⟩ := nonempty_pull_push_iso P I γ
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso γ.hom M
  exact ⟨(shriekPullback γ.hom).mapIso s.symm ≪≫ (holonomicComplexes _).ι.mapIso (e.app K)⟩

include I in
/-- **`γ_* M ⊠ N = (γ × 1)_* (M ⊠ N)`** for a closed immersion `γ` and holonomic modules. -/
theorem nonempty_externalProduct_pushforward_iso (γ : X₀ ⟶ X)
    [IsClosedImmersion (toSchemeHom γ)]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X₀.obj)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    Nonempty (((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N ≅
      (pushforwardDModule (prodVarietyMap γ Y).hom).obj
        (((externalProduct X₀.obj Y.obj).obj M).obj N)) := by
  have := X₀.property.1
  have := X₀.property.2.2
  have := X.property.1
  have := Y.property.1
  obtain ⟨e⟩ := nonempty_shriekPullback_pushforward_iso I γ hM
  obtain ⟨f⟩ := nonempty_shriekPullback_single_iso_congr
    (T := X₀.obj ⨯ Y.obj) (Z := X.obj ⨯ Y.obj) (g := prod.map γ.hom (𝟙 Y.obj))
    (A := ((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N)
    (B := ((externalProduct X₀.obj Y.obj).obj M).obj N)
    (T' := (prodVariety X₀ Y).obj) (Z' := (prodVariety X Y).obj) (g' := (prodVarietyMap γ Y).hom)
    (A' := ((externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M)).obj N)
    (B' := ((externalProduct X₀.obj Y.obj).obj M).obj N) rfl rfl HEq.rfl HEq.rfl HEq.rfl
    (nonempty_shriekPullback_prod_map_externalProduct_iso γ.hom N e)
  exact nonempty_externalProduct_pushforward_iso_of_pullback I γ hM hN f

end LanglandsSatake

end
