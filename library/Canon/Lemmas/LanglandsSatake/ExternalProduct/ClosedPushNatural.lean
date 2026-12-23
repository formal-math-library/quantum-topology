/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPushParts
import Canon.Lemmas.LanglandsSatake.HEqCongr
import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Closed pushforwards commute with external products

Let `γ : V ⟶ W` be a closed immersion and `γ' = γ × 1`.  The right adjoints `R`, `R'` of `γ_*` and
`γ'_*` commute with external products, so the counit gives maps `γ'_*(M ⊠ N) ⟶ γ_*M ⊠ N`, natural
in `M` at `N = O` and natural in `N` at every `M`, which are invertible for holonomic modules.

## Main results

* `LanglandsSatake.nonempty_flip_structureModule_comp_embeddingRestriction_iso`
* `LanglandsSatake.nonempty_externalProduct_obj_comp_embeddingRestriction_iso`
* `LanglandsSatake.exists_iso_externalProduct_app_structureModule_eq`
* `LanglandsSatake.exists_externalProduct_pushforward_natTrans`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.RelativeBimodule ClassicalLanglands.ProperComparison

namespace LanglandsSatake

section Bifunctor

variable {A A' B D D' : Type*} [Category A] [Category A'] [Category B] [Category D] [Category D']

/-- If the right adjoints of `j` and `j'` commute with two bifunctors in the first variable at
`O` and in the second at every object, there are compatible natural maps the other way, invertible
where the counit is. -/
theorem exists_natTrans_of_adjunctions {j : A ⥤ A'} {R : A' ⥤ A} {j' : D ⥤ D'} {R' : D' ⥤ D}
    (adj' : j' ⊣ R') [j'.Full] [j'.Faithful] (F : A ⥤ B ⥤ D) (G : A' ⥤ B ⥤ D')
    (unit : 𝟭 A ≅ j ⋙ R) (O : B) (β : G.flip.obj O ⋙ R' ≅ R ⋙ F.flip.obj O)
    (hγ : ∀ K, Nonempty (G.obj K ⋙ R' ≅ F.obj (R.obj K)))
    (hext : ∀ M (e : (F.obj M).obj O ≅ (F.obj M).obj O),
      ∃ η : F.obj M ≅ F.obj M, η.hom.app O = e.hom)
    (p : ObjectProperty A) (q : ObjectProperty B) (hO : q O)
    (hcounit : ∀ M N, p M → q N → IsIso (adj'.counit.app ((G.obj (j.obj M)).obj N))) :
    ∃ ν : F.flip.obj O ⋙ j' ⟶ j ⋙ G.flip.obj O, ∀ M, p M → IsIso (ν.app M) ∧
      ∃ μ : F.obj M ⋙ j' ⟶ G.obj (j.obj M),
        μ.app O = ν.app M ∧ ∀ N, q N → IsIso (μ.app N) := by
  let b : F.flip.obj O ≅ (j ⋙ G.flip.obj O) ⋙ R' :=
    (F.flip.obj O).leftUnitor.symm ≪≫ Functor.isoWhiskerRight unit _ ≪≫
      Functor.isoWhiskerLeft j β.symm
  let ν : F.flip.obj O ⋙ j' ⟶ j ⋙ G.flip.obj O :=
    Functor.whiskerRight b.hom j' ≫ Functor.whiskerLeft (j ⋙ G.flip.obj O) adj'.counit
  refine ⟨ν, fun M hM => ?_⟩
  have hν : IsIso (ν.app M) :=
    haveI := hcounit M O hM hO
    inferInstanceAs (IsIso (j'.map (b.hom.app M) ≫ adj'.counit.app ((G.obj (j.obj M)).obj O)))
  refine ⟨hν, ?_⟩
  obtain ⟨γ⟩ := hγ (j.obj M)
  let a : F.obj M ≅ G.obj (j.obj M) ⋙ R' := F.mapIso (unit.app M) ≪≫ γ.symm
  let μ₀ : F.obj M ⋙ j' ⟶ G.obj (j.obj M) :=
    Functor.whiskerRight a.hom j' ≫ Functor.whiskerLeft (G.obj (j.obj M)) adj'.counit
  have hμ₀ : ∀ N, q N → IsIso (μ₀.app N) := fun N hN =>
    haveI := hcounit M N hM hN
    inferInstanceAs (IsIso (j'.map (a.hom.app N) ≫ adj'.counit.app ((G.obj (j.obj M)).obj N)))
  have := hμ₀ O hO
  let c : j'.obj ((F.obj M).obj O) ≅ j'.obj ((F.obj M).obj O) :=
    @asIso _ _ _ ((G.obj (j.obj M)).obj O) (ν.app M) hν ≪≫ (asIso (μ₀.app O)).symm
  obtain ⟨η, hη⟩ := hext M (j'.preimageIso c)
  refine ⟨Functor.whiskerRight η.hom j' ≫ μ₀, ?_, fun N hN => ?_⟩
  · change j'.map (η.hom.app O) ≫ μ₀.app O = ν.app M
    rw [hη]
    simp [c]
  · have := hμ₀ N hN
    exact inferInstanceAs (IsIso (j'.map (η.hom.app N) ≫ μ₀.app N))

/-- If `G` is a bifunctor at `P` preceded by a functor, for which the value at `O` is a unit, an
automorphism of the value of `G` at `O` is that of an automorphism of `G`. -/
theorem exists_iso_app_eq_of_tensor {G : B ⥤ D} {T : D ⥤ D ⥤ D} {F : B ⥤ D} {P : D}
    (E : G ≅ F ⋙ T.obj P) (O : B) (t : T.flip.obj (F.obj O) ≅ 𝟭 D) (e : G.obj O ≅ G.obj O) :
    ∃ η : G ≅ G, η.hom.app O = e.hom := by
  let φ : P ≅ P := (t.app P).symm ≪≫ (E.app O).symm ≪≫ e ≪≫ E.app O ≪≫ t.app P
  refine ⟨E ≪≫ Functor.isoWhiskerLeft F (T.mapIso φ) ≪≫ E.symm, ?_⟩
  have h : (T.map φ.hom).app (F.obj O) = t.hom.app P ≫ φ.hom ≫ t.inv.app P := by
    have hn : (T.flip.obj (F.obj O)).map φ.hom ≫ t.hom.app P = t.hom.app P ≫ φ.hom :=
      t.hom.naturality φ.hom
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    rfl
  change E.hom.app O ≫ (T.map φ.hom).app (F.obj O) ≫ E.inv.app O = e.hom
  rw [h]
  simp [φ]

/-- An isomorphism to a value at an object is one to the value at an equal object. -/
theorem nonempty_iso_obj_of_eq {C : Type*} [Category C] {D : Type*} [Category D] {H : C ⥤ D}
    {x : D} {d d' : C} (hd : d = d') (h : Nonempty (x ≅ H.obj d)) : Nonempty (x ≅ H.obj d') :=
  hd ▸ h

end Bifunctor

attribute [local instance] sectionsAlgebra HasFiniteBiproducts.of_hasFiniteProducts
  smooth_prodVariety quasiCompact_prodVariety

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section Glue

variable {V W Y : Over (Spec (CommRingCat.of k))} [Smooth V.hom] [Smooth W.hom] [Smooth Y.hom]
  [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom] [QuasiCompact (V ⨯ Y).hom]
  (s : V ⟶ W) [IsClosedImmersion s.left] [IsClosedImmersion (prod.map s (𝟙 Y)).left]

/-- The parts of `V × Y` of constant dimensions. -/
def productPart (i : (ℕ × ℕ) × ℕ) : (V ⨯ Y).left.Opens :=
  (prod.fst : V ⨯ Y ⟶ V).left ⁻¹ᵁ dimensionPairLocus s i.1 ⊓
    (prod.snd : V ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y i.2

omit [IsAlgClosed k] [CharZero k] [Smooth V.hom] [Smooth W.hom] [Smooth Y.hom]
  [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom] [QuasiCompact (V ⨯ Y).hom]
  [IsClosedImmersion s.left] [IsClosedImmersion (prod.map s (𝟙 Y)).left] in
/-- The parts are disjoint. -/
theorem pairwise_disjoint_productPart :
    Pairwise fun i j => productPart (Y := Y) s i ⊓ productPart s j = ⊥ := fun i j h => by
  refine le_bot_iff.1 fun z ⟨hi, hj⟩ => ?_
  by_cases h₁ : i.1 = j.1
  · exact ((pairwise_disjoint_dimensionLocus Y fun e => h (Prod.ext h₁ e)).le
      (show _ ∈ dimensionLocus Y i.2 ⊓ dimensionLocus Y j.2 from ⟨hi.2, hj.2⟩)).elim
  · exact ((pairwise_disjoint_dimensionPairLocus s h₁).le
      (show _ ∈ dimensionPairLocus s i.1 ⊓ dimensionPairLocus s j.1 from ⟨hi.1, hj.1⟩)).elim

omit [IsAlgClosed k] [CharZero k] [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom]
  [QuasiCompact (V ⨯ Y).hom] [IsClosedImmersion s.left]
  [IsClosedImmersion (prod.map s (𝟙 Y)).left] in
/-- The parts cover the product. -/
theorem iSup_productPart : ⨆ i, productPart (Y := Y) s i = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨p, hp⟩ := Opens.mem_iSup.1 ((iSup_dimensionPairLocus s).ge
    (show (prod.fst : V ⨯ Y ⟶ V).left z ∈ (⊤ : V.left.Opens) from trivial))
  obtain ⟨e, he⟩ := Opens.mem_iSup.1 ((iSup_dimensionLocus Y).ge
    (show (prod.snd : V ⨯ Y ⟶ Y).left z ∈ (⊤ : Y.left.Opens) from trivial))
  exact Opens.mem_iSup.2 ⟨(p, e), hp, he⟩

omit [IsAlgClosed k] [CharZero k] [QuasiCompact V.hom] [Smooth (V ⨯ Y).hom] [Smooth (W ⨯ Y).hom]
  [IsClosedImmersion s.left] [IsClosedImmersion (prod.map s (𝟙 Y)).left] in
/-- Natural isomorphisms of functors to the modules on the product are given part by part. -/
theorem nonempty_iso_of_productParts {B : Type*} [Category B]
    {F G : B ⥤ SheafOfModules.{u} (differentialOperatorSheaf (V ⨯ Y))}
    (φ : ∀ i, Nonempty (F ⋙ restrictModules (productPart s i) (differentialOperatorSheaf _) ≅
      G ⋙ restrictModules (productPart s i) (differentialOperatorSheaf _))) :
    Nonempty (F ≅ G) := by
  have : CompactSpace (V ⨯ Y).left := compactSpace_of_quasiCompact _
  have := finite_nonempty_of_cover (pairwise_disjoint_productPart (Y := Y) s)
    (iSup_productPart s)
  exact ⟨(restrictSplitFamily (R := differentialOperatorSheaf (V ⨯ Y))
    (W := fun i : {i // productPart s i ≠ ⊥} => productPart s i.1)
    (fun _ _ h => pairwise_disjoint_productPart s fun e => h (Subtype.ext e))
    (iSup_nonempty_parts (iSup_productPart s))).natIso fun i => (φ i.1).some⟩

/-- **The right adjoints commute with inverse images from the first factor**, naturally. -/
theorem nonempty_flip_structureModule_comp_embeddingRestriction_iso :
    Nonempty ((externalProduct W Y).flip.obj (structureModule Y) ⋙
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction ≅
      (transferBimoduleLeft s).embeddingRestriction ⋙
        (externalProduct V Y).flip.obj (structureModule Y)) :=
  nonempty_iso_of_productParts s fun i =>
    nonempty_restrict_pullback_embeddingRestriction_iso s i.1 i.2 le_rfl

/-- **The right adjoints commute with external products**, naturally in the second factor. -/
theorem nonempty_externalProduct_obj_comp_embeddingRestriction_iso
    (K : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    Nonempty (Functor.comp (E := SheafOfModules.{u} (differentialOperatorSheaf (V ⨯ Y)))
        ((externalProduct W Y).obj K)
        (transferBimoduleLeft (prod.map s (𝟙 Y))).embeddingRestriction ≅
      (externalProduct V Y).obj ((transferBimoduleLeft s).embeddingRestriction.obj K)) :=
  nonempty_iso_of_productParts s fun i =>
    nonempty_restrict_externalProduct_embeddingRestriction_iso s i.1 i.2 le_rfl K

omit [IsAlgClosed k] [QuasiCompact V.hom] [Smooth (W ⨯ Y).hom] [QuasiCompact (V ⨯ Y).hom]
  [IsClosedImmersion s.left] [IsClosedImmersion (prod.map s (𝟙 Y)).left] [Smooth W.hom]
  [Smooth V.hom] in
/-- An automorphism of `M ⊠ O` is the value at `O` of one of `M ⊠ (-)`. -/
theorem exists_iso_externalProduct_app_structureModule_eq
    (M : SheafOfModules.{u} (differentialOperatorSheaf V))
    (e : ((externalProduct V Y).obj M).obj (structureModule Y) ≅
      ((externalProduct V Y).obj M).obj (structureModule Y)) :
    ∃ η : (externalProduct V Y).obj M ≅ (externalProduct V Y).obj M,
      η.hom.app (structureModule Y) = e.hom := by
  obtain ⟨E⟩ := nonempty_externalProduct_obj_iso (X := V) (Y := Y) M
  exact exists_iso_app_eq_of_tensor E (structureModule Y)
    ((tensorFunctor (V ⨯ Y)).flip.mapIso (transferPullbackEvalIso (prod.snd : V ⨯ Y ⟶ Y)) ≪≫
      tensorFunctorUnit.symm) e

end Glue

variable {X₀ X Y : SmoothVariety k} [Smooth X₀.obj.hom] [Smooth X.obj.hom] [Smooth Y.obj.hom]
  [Smooth (X₀.obj ⨯ Y.obj).hom] [Smooth (X.obj ⨯ Y.obj).hom]

/-- **Pushforwards along a closed immersion commute with external products**: there are maps
`(γ × 1)_*(M ⊠ N) ⟶ γ_*M ⊠ N`, natural in `M` at `N = O` and in `N` at every `M`, invertible for
holonomic modules. -/
theorem exists_externalProduct_pushforward_natTrans (γ : X₀ ⟶ X)
    [IsClosedImmersion (toSchemeHom γ)] :
    ∃ ν : (externalProduct X₀.obj Y.obj).flip.obj (structureModule Y.obj) ⋙
          pushforwardDModule (prod.map γ.hom (𝟙 Y.obj)) ⟶
        pushforwardDModule γ.hom ⋙ (externalProduct X.obj Y.obj).flip.obj (structureModule Y.obj),
      ∀ M, IsHolonomicDModule M → IsIso (ν.app M) ∧
        ∃ μ : (externalProduct X₀.obj Y.obj).obj M ⋙
              pushforwardDModule (prod.map γ.hom (𝟙 Y.obj)) ⟶
            (externalProduct X.obj Y.obj).obj ((pushforwardDModule γ.hom).obj M),
          μ.app (structureModule Y.obj) = ν.app M ∧
            ∀ N, IsHolonomicDModule N → IsIso (μ.app N) := by
  have := X₀.property.2.2
  have : QuasiCompact (X₀.obj ⨯ Y.obj).hom := quasiCompact_prodVariety X₀ Y
  have : IsClosedImmersion γ.hom.left := ‹IsClosedImmersion (toSchemeHom γ)›
  have : IsClosedImmersion (prod.map γ.hom (𝟙 Y.obj)).left := isClosedImmersion_prodVarietyMap γ Y
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have P : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := P)
  have := full_pushforwardDModule (prod.map γ.hom (𝟙 Y.obj))
  have := faithful_pushforwardDModule (prod.map γ.hom (𝟙 Y.obj))
  have := isIso_closedPushforwardAdjunction_unit γ.hom
  obtain ⟨β⟩ := nonempty_flip_structureModule_comp_embeddingRestriction_iso (Y := Y.obj) γ.hom
  have hd : ∀ K : SheafOfModules.{u} (differentialOperatorSheaf X.obj),
      (transferBimoduleLeft γ.hom).embeddingRestriction.obj K =
        Functor.obj (C := SheafOfModules.{u} (differentialOperatorSheaf X.obj))
          (D := SheafOfModules.{u} (differentialOperatorSheaf X₀.obj))
          (transferBimoduleLeft γ.hom).embeddingRestriction K := fun K =>
    eq_of_heq (heq_obj_of_category_eq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl)
  exact exists_natTrans_of_adjunctions (closedPushforwardAdjunction (prod.map γ.hom (𝟙 Y.obj)))
    (externalProduct X₀.obj Y.obj) (externalProduct X.obj Y.obj)
    (asIso (closedPushforwardAdjunction γ.hom).unit) _ β
    (fun K => nonempty_iso_obj_of_eq (hd K)
      (nonempty_externalProduct_obj_comp_embeddingRestriction_iso γ.hom K))
    (exists_iso_externalProduct_app_structureModule_eq) IsHolonomicDModule IsHolonomicDModule
    isHolonomicDModule_structureModule fun M N hM hN =>
      (nonempty_externalProduct_pushforward_iso I γ hM hN).elim fun e =>
        isIso_closedPushforwardAdjunction_counit_app (prod.map γ.hom (𝟙 Y.obj)) e.symm

end LanglandsSatake

end
