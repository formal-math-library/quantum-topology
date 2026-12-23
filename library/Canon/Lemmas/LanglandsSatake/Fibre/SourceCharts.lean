/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartProduct
import Canon.Lemmas.LanglandsSatake.Fibre.ParameterProduct
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyMaps

/-!
# Charts of sources of families and their products over the parameter

Let `q : G ⨯ S ⟶ Y ⨯ S` and the closed immersion `e : X ⨯ S ⟶ Y ⨯ S` keep the parameter and let
`D` be an open of `G ⨯ S`. A source chart over an open `U` of `X` is a closed immersion of a
product `Z ⨯ S` in `familyOpen q e fst U` over a map `Z ⟶ X`, covering what is outside `D`. Charts
over a cover make the direct image to `S` of the module of the family constant. The product over
`S` of two source charts is one, so the charts of a factor give those of the family of pairs, whose
map is such a product with a constant last factor.

## Main definitions

* `LanglandsSatake.prodVarietyParameterMap`
* `LanglandsSatake.SourceChart`, `LanglandsSatake.SourceChart.prod`,
  `LanglandsSatake.SourceChart.constantFactor`

## Main results

* `LanglandsSatake.constant_push_of_sourceCharts`
* `LanglandsSatake.mem_of_mem_familyOpen_prod`: the support condition of a product.
* `LanglandsSatake.insertFactor_eq_parameterProdMap`, `LanglandsSatake.familyQ_eq_parameterProdMap`:
  the family of pairs is such a product.
-/

universe w u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k]

section Lift

variable {A X : SmoothVariety k} (f : A ⟶ X) (U : X.obj.left.Opens)
  (h : Set.range (toSchemeHom f) ⊆ (U : Set X.obj.left))

/-- A map into an open as a map to that open. -/
def openLift : A ⟶ restrictOpen X U :=
  have hsub : Set.range (toSchemeHom f) ⊆ Set.range U.ι := fun _ ht => U.range_ι.ge (h ht)
  let l : A.obj.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι (toSchemeHom f) hsub
  ObjectProperty.homMk (Over.homMk l
    ((IsOpenImmersion.lift_fac_assoc U.ι (toSchemeHom f) hsub X.obj.hom).trans (Over.w f.hom)))

@[reassoc]
theorem openLift_comp : openLift f U h ≫ openInclusion X U = f :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (toSchemeHom f) _))

/-- An immersion with range closed in an open is a closed immersion in that open. -/
theorem isClosedImmersion_openLift [IsImmersion (toSchemeHom f)]
    (hcl : closure (Set.range (toSchemeHom f)) ∩ U ⊆ Set.range (toSchemeHom f)) :
    IsClosedImmersion (toSchemeHom (openLift f U h)) := by
  have he : toSchemeHom (openLift f U h) ≫ U.ι = toSchemeHom f :=
    IsOpenImmersion.lift_fac U.ι (toSchemeHom f) _
  have : IsImmersion (toSchemeHom (openLift f U h) ≫ U.ι) := he.symm ▸ inferInstance
  have : IsImmersion (toSchemeHom (openLift f U h)) := IsImmersion.of_comp _ U.ι
  refine IsClosedImmersion.iff_isPreimmersion.2 ⟨inferInstance, ?_⟩
  have hr : Set.range (toSchemeHom (openLift f U h)) =
      U.ι ⁻¹' closure (Set.range (toSchemeHom f)) := by
    refine Set.ext fun t => ⟨?_, fun ht => ?_⟩
    · rintro ⟨a, rfl⟩
      exact subset_closure ⟨a, congr($he a).symm⟩
    · obtain ⟨a, ha⟩ := hcl ⟨ht, U.range_ι.le ⟨t, rfl⟩⟩
      exact ⟨a, U.ι.injective (congr($he a).trans ha)⟩
  rw [hr]
  exact isClosed_closure.preimage U.ι.continuous

omit f h in
/-- The range of a closed immersion in an open is closed there. -/
theorem closure_range_inter_subset (γ : A ⟶ restrictOpen X U)
    [IsClosedImmersion (toSchemeHom γ)] :
    closure (Set.range (toSchemeHom (γ ≫ openInclusion X U))) ∩ U ⊆
      Set.range (toSchemeHom (γ ≫ openInclusion X U)) := by
  rintro t ⟨ht, htU⟩
  have hr : Set.range (toSchemeHom (γ ≫ openInclusion X U)) =
      U.ι '' Set.range (toSchemeHom γ) := Set.range_comp U.ι (toSchemeHom γ)
  obtain ⟨t', rfl⟩ := U.range_ι.ge htU
  rw [hr] at ht ⊢
  refine ⟨t', (toSchemeHom γ).isClosedEmbedding.isClosed_range.closure_subset ?_, rfl⟩
  exact U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _ ▸ ht

end Lift

variable {G₁ G₂ X₁ X₂ Y₁ Y₂ G X Y S : SmoothVariety k}

/-- The product over the parameter of two maps of varieties. -/
def prodVarietyParameterMap (f : prodVariety X₁ S ⟶ prodVariety Y₁ S)
    (g : prodVariety X₂ S ⟶ prodVariety Y₂ S) :
    prodVariety (prodVariety X₁ X₂) S ⟶ prodVariety (prodVariety Y₁ Y₂) S :=
  ObjectProperty.homMk (parameterProdMap f.hom g.hom)

/-- A product over the parameter keeps the parameter. -/
theorem prodVarietyParameterMap_snd (f : prodVariety X₁ S ⟶ prodVariety Y₁ S)
    (g : prodVariety X₂ S ⟶ prodVariety Y₂ S) :
    prodVarietyParameterMap f g ≫ prodVarietySnd _ _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ (parameterProdMap_snd f.hom g.hom)

instance isClosedImmersion_id (X : SmoothVariety k) : IsClosedImmersion (toSchemeHom (𝟙 X)) :=
  inferInstanceAs (IsClosedImmersion (𝟙 X.obj.left))

/-- A product over the parameter of closed immersions is one. -/
theorem isClosedImmersion_prodVarietyParameterMap {f : prodVariety X₁ S ⟶ prodVariety Y₁ S}
    {g : prodVariety X₂ S ⟶ prodVariety Y₂ S} (hf : f ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (hg : g ≫ prodVarietySnd _ _ = prodVarietySnd _ _) [IsClosedImmersion (toSchemeHom f)]
    [IsClosedImmersion (toSchemeHom g)] :
    IsClosedImmersion (toSchemeHom (prodVarietyParameterMap f g)) :=
  property_parameterProdMap (congrArg (fun h => h.hom) hf) (congrArg (fun h => h.hom) hg)
    @IsClosedImmersion (fun a b (_ : IsClosedImmersion a) (_ : IsClosedImmersion b) =>
      IsClosedImmersion.comp a b) ‹_› ‹_›

/-- **A chart of the source of a family.** -/
structure SourceChart (q : prodVariety G S ⟶ prodVariety Y S)
    (e : prodVariety X S ⟶ prodVariety Y S) [IsClosedImmersion (toSchemeHom e)]
    (D : (prodVariety G S).obj.left.Opens) (off : X.obj.left.Opens) (U : X.obj.left.Opens) where
  /-- The source without the parameter. -/
  source : SmoothVariety k
  /-- The chart. -/
  γ : prodVariety source S ⟶
    restrictOpen (prodVariety G S) (familyOpen q e (prodVarietyFst X S) U)
  isClosedImmersion_γ : IsClosedImmersion (toSchemeHom γ)
  /-- The point of `X` under a point of the source. -/
  point₀ : source ⟶ X
  γ_comp : γ ≫ openInclusion (prodVariety G S) _ ≫ q = prodVarietyMap point₀ S ≫ e
  mem_off : ∀ x : point (k := k) ⟶ prodVariety source S,
    pointImage (x ≫ γ ≫ openInclusion (prodVariety G S) _) ∈ D →
      pointImage (x ≫ prodVarietyFst source S ≫ point₀) ∈ off
  cover : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U →
    o ∈ D ∨ o ∈ Set.range (toSchemeHom (γ ≫ openInclusion (prodVariety G S) _))

section Chart

variable {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off U : X.obj.left.Opens}

/-- A source chart as a chart of the family whose pairing is the identity. -/
def SourceChart.toFamilyChart (F : SourceChart q e D off U)
    (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
    (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _) :
    FamilyChart (prodVarietyFst X S) e q D off (𝟙 (prodVariety G S)) (prodVarietySnd G S) q e
      (prodVarietyFst X S) U :=
  let γ' : prodVariety F.source S ⟶ restrictOpen (prodVariety G S)
      (toSchemeHom (𝟙 (prodVariety G S)) ⁻¹ᵁ familyOpen q e (prodVarietyFst X S) U) := F.γ
  letI : IsClosedImmersion (toSchemeHom γ') := F.isClosedImmersion_γ
  FamilyChart.ofProduct (prodVarietyFst X S) e q D off (𝟙 _) (prodVarietySnd G S) q e
    (prodVarietyFst X S) γ' (prodVarietyMap F.point₀ S) F.point₀ (𝟙 F.source) (Iso.refl _) F.γ
    (prodVarietyMap F.point₀ S) F.point₀ F.γ_comp
    (ObjectProperty.hom_ext _ (prod.map_fst _ _)) F.mem_off
    (by
      rw [Iso.refl_hom, Category.id_comp, show prodVarietyMap (𝟙 F.source) S = 𝟙 _ from
        ObjectProperty.hom_ext _ Limits.prod.map_id_id, Category.id_comp]
      refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
      refine (cancel_mono (Scheme.Opens.ι _)).1 ?_
      exact (Category.assoc _ _ _).trans (congrArg (toSchemeHom F.γ ≫ ·)
        ((Scheme.Hom.resLE_comp_ι _ _).trans (Category.comp_id _))))
    (fun o => by
      rcases F.cover _ o.2 with h | ⟨z, hz⟩
      · exact Or.inl h
      · exact Or.inr ⟨z, Subtype.ext hz⟩)
    (by
      rw [← hq, ← Category.assoc, ← Category.assoc, Category.assoc F.γ, F.γ_comp, Category.assoc,
        he]
      exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _)))
    F.γ_comp (ObjectProperty.hom_ext _ (prod.map_fst _ _))

variable (X S) in
/-- **The chart of a constant factor.** -/
def SourceChart.constantFactor :
    SourceChart (𝟙 (prodVariety X S)) (𝟙 (prodVariety X S)) ⊥ ⊥ ⊤ :=
  have hU : Set.range (toSchemeHom (𝟙 (prodVariety X S))) ⊆
      (familyOpen (𝟙 _) (𝟙 _) (prodVarietyFst X S) ⊤ : Set (prodVariety X S).obj.left) :=
    fun _ _ => (mem_familyOpen _ _ _).2 fun _ _ => trivial
  { source := X
    γ := openLift (𝟙 _) _ hU
    isClosedImmersion_γ :=
      isClosedImmersion_openLift _ _ _ fun t _ => ⟨t, rfl⟩
    point₀ := 𝟙 X
    γ_comp := by
      rw [openLift_comp_assoc, Category.id_comp, Category.comp_id]
      exact ObjectProperty.hom_ext _ Limits.prod.map_id_id.symm
    mem_off := fun _ h => h.elim
    cover := fun o _ => Or.inr ⟨o, by rw [openLift_comp]; rfl⟩ }

end Chart

section Prod

variable {q₁ : prodVariety G₁ S ⟶ prodVariety Y₁ S} {e₁ : prodVariety X₁ S ⟶ prodVariety Y₁ S}
  {q₂ : prodVariety G₂ S ⟶ prodVariety Y₂ S} {e₂ : prodVariety X₂ S ⟶ prodVariety Y₂ S}
  [IsClosedImmersion (toSchemeHom e₁)] [IsClosedImmersion (toSchemeHom e₂)]
  [IsClosedImmersion (toSchemeHom (prodVarietyParameterMap e₁ e₂))]
  (hq₁ : q₁ ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (hq₂ : q₂ ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he₁ : e₁ ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he₂ : e₂ ≫ prodVarietySnd _ _ = prodVarietySnd _ _)

variable (G₁ G₂ S) in
/-- The projection of a product to its first factor with the parameter. -/
abbrev parameterFst : prodVariety (prodVariety G₁ G₂) S ⟶ prodVariety G₁ S :=
  prodVarietyMap (prodVarietyFst G₁ G₂) S

variable (G₁ G₂ S) in
/-- The projection of a product to its second factor with the parameter. -/
abbrev parameterSnd : prodVariety (prodVariety G₁ G₂) S ⟶ prodVariety G₂ S :=
  prodVarietyMap (prodVarietySnd G₁ G₂) S

include hq₁ hq₂ he₁ he₂ in
/-- Over the range of the product inclusion a point lies in the open of a box iff its two
projections lie in the opens of the sides. -/
theorem mem_familyOpen_prod_iff {U₁ : X₁.obj.left.Opens} {U₂ : X₂.obj.left.Opens}
    {o : (prodVariety (prodVariety G₁ G₂) S).obj.left}
    (ho : toSchemeHom (prodVarietyParameterMap q₁ q₂) o ∈
      Set.range (toSchemeHom (prodVarietyParameterMap e₁ e₂))) :
    o ∈ familyOpen (prodVarietyParameterMap q₁ q₂) (prodVarietyParameterMap e₁ e₂)
        (prodVarietyFst _ _) (toSchemeHom (prodVarietyFst X₁ X₂) ⁻¹ᵁ U₁ ⊓
          toSchemeHom (prodVarietySnd X₁ X₂) ⁻¹ᵁ U₂) ↔
      toSchemeHom (parameterFst G₁ G₂ S) o ∈ familyOpen q₁ e₁ (prodVarietyFst X₁ S) U₁ ∧
        toSchemeHom (parameterSnd G₁ G₂ S) o ∈ familyOpen q₂ e₂ (prodVarietyFst X₂ S) U₂ := by
  obtain ⟨b, hb⟩ := ho
  have a₁ : toSchemeHom e₁ (toSchemeHom (parameterFst X₁ X₂ S) b) =
      toSchemeHom q₁ (toSchemeHom (parameterFst G₁ G₂ S) o) :=
    ((congr(($(parameterProdMap_map_fst (g := e₂.hom)
        (congrArg (fun h => h.hom) he₁))).left b)).symm
      ).trans ((congrArg (toSchemeHom (parameterFst Y₁ Y₂ S)) hb).trans
        congr(($(parameterProdMap_map_fst (g := q₂.hom) (congrArg (fun h => h.hom) hq₁))).left o))
  have a₂ : toSchemeHom e₂ (toSchemeHom (parameterSnd X₁ X₂ S) b) =
      toSchemeHom q₂ (toSchemeHom (parameterSnd G₁ G₂ S) o) :=
    ((congr(($(parameterProdMap_map_snd (f := e₁.hom)
        (congrArg (fun h => h.hom) he₂))).left b)).symm
      ).trans ((congrArg (toSchemeHom (parameterSnd Y₁ Y₂ S)) hb).trans
        congr(($(parameterProdMap_map_snd (f := q₁.hom) (congrArg (fun h => h.hom) hq₂))).left o))
  have l₁ : toSchemeHom (prodVarietyFst X₁ X₂) (toSchemeHom (prodVarietyFst _ S) b) =
      toSchemeHom (prodVarietyFst X₁ S) (toSchemeHom (parameterFst X₁ X₂ S) b) :=
    congr(($((prod.map_fst (prod.fst : X₁.obj ⨯ X₂.obj ⟶ _) (𝟙 S.obj)).symm)).left b)
  have l₂ : toSchemeHom (prodVarietySnd X₁ X₂) (toSchemeHom (prodVarietyFst _ S) b) =
      toSchemeHom (prodVarietyFst X₂ S) (toSchemeHom (parameterSnd X₁ X₂ S) b) :=
    congr(($((prod.map_fst (prod.snd : X₁.obj ⨯ X₂.obj ⟶ _) (𝟙 S.obj)).symm)).left b)
  refine ⟨fun h => ⟨(mem_familyOpen _ _ _).2 fun b₁ hb₁ => ?_,
    (mem_familyOpen _ _ _).2 fun b₂ hb₂ => ?_⟩, fun h => (mem_familyOpen _ _ _).2 fun b' hb' => ?_⟩
  · obtain rfl := (toSchemeHom e₁).injective (hb₁.trans a₁.symm)
    exact l₁ ▸ ((mem_familyOpen _ _ _).1 h b hb).1
  · obtain rfl := (toSchemeHom e₂).injective (hb₂.trans a₂.symm)
    exact l₂ ▸ ((mem_familyOpen _ _ _).1 h b hb).2
  · obtain rfl := (toSchemeHom (prodVarietyParameterMap e₁ e₂)).injective (hb'.trans hb.symm)
    exact ⟨(congrArg (· ∈ (U₁ : Set X₁.obj.left)) l₁).mpr ((mem_familyOpen _ _ _).1 h.1 _ a₁),
      (congrArg (· ∈ (U₂ : Set X₂.obj.left)) l₂).mpr ((mem_familyOpen _ _ _).1 h.2 _ a₂)⟩

variable {D₁ : (prodVariety G₁ S).obj.left.Opens} {D₂ : (prodVariety G₂ S).obj.left.Opens}
  (hD₁ : ∀ o, toSchemeHom q₁ o ∉ Set.range (toSchemeHom e₁) → o ∈ D₁)
  (hD₂ : ∀ o, toSchemeHom q₂ o ∉ Set.range (toSchemeHom e₂) → o ∈ D₂)

omit [IsClosedImmersion (toSchemeHom e₁)] [IsClosedImmersion (toSchemeHom e₂)]
  [IsClosedImmersion (toSchemeHom (prodVarietyParameterMap e₁ e₂))] in
include hq₁ hq₂ he₁ he₂ hD₁ hD₂ in
/-- Outside the product of the opens the first lattices lie in the product inclusion. -/
theorem mem_range_of_notMem_prod {o : (prodVariety (prodVariety G₁ G₂) S).obj.left}
    (ho : o ∉ toSchemeHom (parameterFst G₁ G₂ S) ⁻¹ᵁ D₁ ⊔
      toSchemeHom (parameterSnd G₁ G₂ S) ⁻¹ᵁ D₂) :
    toSchemeHom (prodVarietyParameterMap q₁ q₂) o ∈
      Set.range (toSchemeHom (prodVarietyParameterMap e₁ e₂)) := by
  refine (Set.ext_iff.1 (range_parameterProdMap (congrArg (fun h => h.hom) he₁)
    (congrArg (fun h => h.hom) he₂)) _).2 ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := not_not.1 fun h => ho (Or.inl (hD₁ (toSchemeHom (parameterFst G₁ G₂ S) o) h))
    exact ⟨b, hb.trans congr(($(parameterProdMap_map_fst (g := q₂.hom)
      (congrArg (fun h => h.hom) hq₁))).left o).symm⟩
  · obtain ⟨b, hb⟩ := not_not.1 fun h => ho (Or.inr (hD₂ (toSchemeHom (parameterSnd G₁ G₂ S) o) h))
    exact ⟨b, hb.trans congr(($(parameterProdMap_map_snd (f := q₁.hom)
      (congrArg (fun h => h.hom) hq₂))).left o).symm⟩

variable {off₁ U₁ : X₁.obj.left.Opens} {off₂ U₂ : X₂.obj.left.Opens}

/-- **The product over the parameter of two source charts.** -/
def SourceChart.prod (F₁ : SourceChart q₁ e₁ D₁ off₁ U₁) (F₂ : SourceChart q₂ e₂ D₂ off₂ U₂) :
    SourceChart (prodVarietyParameterMap q₁ q₂) (prodVarietyParameterMap e₁ e₂)
      (toSchemeHom (parameterFst G₁ G₂ S) ⁻¹ᵁ D₁ ⊔ toSchemeHom (parameterSnd G₁ G₂ S) ⁻¹ᵁ D₂)
      (toSchemeHom (prodVarietyFst X₁ X₂) ⁻¹ᵁ off₁ ⊔ toSchemeHom (prodVarietySnd X₁ X₂) ⁻¹ᵁ off₂)
      (toSchemeHom (prodVarietyFst X₁ X₂) ⁻¹ᵁ U₁ ⊓ toSchemeHom (prodVarietySnd X₁ X₂) ⁻¹ᵁ U₂) :=
  let f₁ := F₁.γ ≫ openInclusion (prodVariety G₁ S) _
  let f₂ := F₂.γ ≫ openInclusion (prodVariety G₂ S) _
  let f := prodVarietyParameterMap f₁ f₂
  let r : prodVariety F₁.source F₂.source ⟶ prodVariety X₁ X₂ :=
    ObjectProperty.homMk (prod.map F₁.point₀.hom F₂.point₀.hom)
  have hf₁ : f₁.hom ≫ prod.snd = prod.snd := by
    have h : f₁ ≫ prodVarietySnd _ _ = prodVarietySnd _ _ := by
      rw [← hq₁, ← Category.assoc, show f₁ ≫ q₁ = prodVarietyMap F₁.point₀ S ≫ e₁ from
        (Category.assoc _ _ _).trans F₁.γ_comp, Category.assoc, he₁]
      exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
    exact congrArg (fun h => h.hom) h
  have hf₂ : f₂.hom ≫ prod.snd = prod.snd := by
    have h : f₂ ≫ prodVarietySnd _ _ = prodVarietySnd _ _ := by
      rw [← hq₂, ← Category.assoc, show f₂ ≫ q₂ = prodVarietyMap F₂.point₀ S ≫ e₂ from
        (Category.assoc _ _ _).trans F₂.γ_comp, Category.assoc, he₂]
      exact ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))
    exact congrArg (fun h => h.hom) h
  have hfq : f ≫ prodVarietyParameterMap q₁ q₂ =
      prodVarietyMap r S ≫ prodVarietyParameterMap e₁ e₂ := by
    refine ObjectProperty.hom_ext _ ?_
    have hm : ∀ {A B : SmoothVariety k} (a : A ⟶ B),
        (prodVarietyMap a S).hom ≫ Limits.prod.snd = Limits.prod.snd := fun a =>
      (prod.map_snd _ _).trans (Category.comp_id _)
    have e : (prodVarietyMap r S).hom = parameterProdMap (prodVarietyMap F₁.point₀ S).hom
        (prodVarietyMap F₂.point₀ S).hom := by
      apply Limits.prod.hom_ext
      · apply Limits.prod.hom_ext <;>
          simp [prodVarietyMap, parameterProdMap, r, prod.lift_fst, prod.lift_snd, prod.map_fst,
            prod.map_snd, prod.map_fst_assoc]
      · simp [prodVarietyMap, parameterProdMap, r, prod.lift_snd, prod.map_snd]
    refine (parameterProdMap_comp hf₁ hf₂).trans ?_
    rw [ObjectProperty.FullSubcategory.comp_hom]
    refine Eq.trans ?_ (congrArg (· ≫ (prodVarietyParameterMap e₁ e₂).hom) e.symm)
    refine Eq.trans ?_ (parameterProdMap_comp (hm _) (hm _)).symm
    exact congrArg₂ parameterProdMap
      (congrArg (fun h => h.hom) ((Category.assoc _ _ _).trans F₁.γ_comp))
      (congrArg (fun h => h.hom) ((Category.assoc _ _ _).trans F₂.γ_comp))
  have hr := range_parameterProdMap hf₁ hf₂
  have hmem : ∀ o, toSchemeHom (prodVarietyParameterMap q₁ q₂) o ∈
      Set.range (toSchemeHom (prodVarietyParameterMap e₁ e₂)) → _ := fun o ho =>
    mem_familyOpen_prod_iff hq₁ hq₂ he₁ he₂ (U₁ := U₁) (U₂ := U₂) ho
  have hle : Set.range (toSchemeHom f) ⊆ toSchemeHom (prodVarietyParameterMap q₁ q₂) ⁻¹'
      Set.range (toSchemeHom (prodVarietyParameterMap e₁ e₂)) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, congr(toSchemeHom $hfq z).symm⟩
  have hU : Set.range (toSchemeHom f) ⊆ _ := fun o ho => (hmem o (hle ho)).2 (by
    obtain ⟨⟨z₁, h₁⟩, ⟨z₂, h₂⟩⟩ := (Set.ext_iff.1 hr o).1 ho
    exact ⟨h₁ ▸ (toSchemeHom F₁.γ z₁).2, h₂ ▸ (toSchemeHom F₂.γ z₂).2⟩)
  { source := prodVariety F₁.source F₂.source
    γ := openLift f _ hU
    isClosedImmersion_γ := by
      have := F₁.isClosedImmersion_γ
      have := F₂.isClosedImmersion_γ
      have i₁ : IsImmersion (toSchemeHom f₁) :=
        IsImmersion.comp (toSchemeHom F₁.γ) (toSchemeHom (openInclusion (prodVariety G₁ S) _))
      have i₂ : IsImmersion (toSchemeHom f₂) :=
        IsImmersion.comp (toSchemeHom F₂.γ) (toSchemeHom (openInclusion (prodVariety G₂ S) _))
      have : IsImmersion (toSchemeHom f) :=
        property_parameterProdMap hf₁ hf₂ @IsImmersion
          (fun a b (_ : IsImmersion a) (_ : IsImmersion b) => IsImmersion.comp a b) i₁ i₂
      refine isClosedImmersion_openLift _ _ _ ?_
      rintro o ⟨ho, hoW⟩
      have ho' := closure_minimal hle ((toSchemeHom
        (prodVarietyParameterMap e₁ e₂)).isClosedEmbedding.isClosed_range.preimage
          (toSchemeHom (prodVarietyParameterMap q₁ q₂)).continuous) ho
      obtain ⟨h₁, h₂⟩ := (hmem o ho').1 hoW
      exact (Set.ext_iff.1 hr o).2 ⟨closure_range_inter_subset _ F₁.γ
          ⟨map_mem_closure (toSchemeHom (parameterFst G₁ G₂ S)).continuous ho fun t ht =>
            ((Set.ext_iff.1 hr t).1 ht).1, h₁⟩,
        closure_range_inter_subset _ F₂.γ
          ⟨map_mem_closure (toSchemeHom (parameterSnd G₁ G₂ S)).continuous ho fun t ht =>
            ((Set.ext_iff.1 hr t).1 ht).2, h₂⟩⟩
    point₀ := r
    γ_comp := by rw [openLift_comp_assoc]; exact hfq
    mem_off := fun x hx => by
      rw [openLift_comp] at hx
      rcases hx with h | h
      · refine Or.inl ?_
        have e₀ : f ≫ parameterFst G₁ G₂ S = parameterFst _ _ S ≫ f₁ :=
          ObjectProperty.hom_ext _ (parameterProdMap_map_fst hf₁)
        have := F₁.mem_off (x ≫ parameterFst _ _ S) (by
          rw [Category.assoc, ← e₀]
          exact h)
        have e₁' : x ≫ parameterFst _ _ S ≫ prodVarietyFst _ S ≫ F₁.point₀ =
            x ≫ prodVarietyFst _ S ≫ r ≫ prodVarietyFst X₁ X₂ :=
          ObjectProperty.hom_ext _ (by simp [prodVarietyMap, prodVarietyFst, r])
        rw [Category.assoc, e₁'] at this
        exact this
      · refine Or.inr ?_
        have e₀ : f ≫ parameterSnd G₁ G₂ S = parameterSnd _ _ S ≫ f₂ :=
          ObjectProperty.hom_ext _ (parameterProdMap_map_snd hf₂)
        have := F₂.mem_off (x ≫ parameterSnd _ _ S) (by
          rw [Category.assoc, ← e₀]
          exact h)
        have e₂' : x ≫ parameterSnd _ _ S ≫ prodVarietyFst _ S ≫ F₂.point₀ =
            x ≫ prodVarietyFst _ S ≫ r ≫ prodVarietySnd X₁ X₂ :=
          ObjectProperty.hom_ext _ (by simp [prodVarietyMap, prodVarietyFst, prodVarietySnd, r])
        rw [Category.assoc, e₂'] at this
        exact this
    cover := fun o ho => or_iff_not_imp_left.2 fun hoD => by
      obtain ⟨h₁, h₂⟩ := (hmem o (mem_range_of_notMem_prod hq₁ hq₂ he₁ he₂ hD₁ hD₂ hoD)).1 ho
      rw [openLift_comp]
      exact (Set.ext_iff.1 hr o).2 ⟨(F₁.cover _ h₁).resolve_left fun h => hoD (Or.inl h),
        (F₂.cover _ h₂).resolve_left fun h => hoD (Or.inr h)⟩ }

include hq₁ hq₂ he₁ he₂ hD₁ hD₂ in
/-- **The support condition of a product.** -/
theorem mem_of_mem_familyOpen_prod
    (h₁ : ∀ o, o ∈ familyOpen q₁ e₁ (prodVarietyFst X₁ S) U₁ → o ∈ D₁)
    (h₂ : ∀ o, o ∈ familyOpen q₂ e₂ (prodVarietyFst X₂ S) U₂ → o ∈ D₂)
    {o : (prodVariety (prodVariety G₁ G₂) S).obj.left}
    (ho : o ∈ familyOpen (prodVarietyParameterMap q₁ q₂) (prodVarietyParameterMap e₁ e₂)
      (prodVarietyFst _ _)
      (toSchemeHom (prodVarietyFst X₁ X₂) ⁻¹ᵁ U₁ ⊔ toSchemeHom (prodVarietySnd X₁ X₂) ⁻¹ᵁ U₂)) :
    o ∈ toSchemeHom (parameterFst G₁ G₂ S) ⁻¹ᵁ D₁ ⊔ toSchemeHom (parameterSnd G₁ G₂ S) ⁻¹ᵁ D₂ := by
  by_contra hoD
  have hr := mem_range_of_notMem_prod hq₁ hq₂ he₁ he₂ hD₁ hD₂ hoD
  obtain ⟨b, hb⟩ := hr
  rcases (mem_familyOpen _ _ _).1 ho b hb with hU | hU
  · refine hoD (Or.inl (h₁ _ (((mem_familyOpen_prod_iff hq₁ hq₂ he₁ he₂ (U₁ := U₁) (U₂ := ⊤)
      ⟨b, hb⟩).1 ((mem_familyOpen _ _ _).2 fun b' hb' => ⟨?_, trivial⟩)).1)))
    obtain rfl := (toSchemeHom (prodVarietyParameterMap e₁ e₂)).injective (hb'.trans hb.symm)
    exact hU
  · refine hoD (Or.inr (h₂ _ (((mem_familyOpen_prod_iff hq₁ hq₂ he₁ he₂ (U₁ := ⊤) (U₂ := U₂)
      ⟨b, hb⟩).1 ((mem_familyOpen _ _ _).2 fun b' hb' => ⟨trivial, ?_⟩)).2)))
    obtain rfl := (toSchemeHom (prodVarietyParameterMap e₁ e₂)).injective (hb'.trans hb.symm)
    exact hU

end Prod

section Constant

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) (I : HolonomicInputs P)
  {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
  [IsClosedImmersion (toSchemeHom e)] {D : (prodVariety G S).obj.left.Opens}
  {off : X.obj.left.Opens} (hq : q ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  (he : e ≫ prodVarietySnd _ _ = prodVarietySnd _ _)
  {M : Hol.{w} X} (hM : I.operations.vanishesOn X off M) {A : Hol.{w} (prodVariety G S)}
  (a : A ⟶ (P.holPull q).obj ((P.holPush e).obj ((P.holPull (prodVarietyFst X S)).obj M)))
  (hA : I.operations.vanishesOn (prodVariety G S) D A)
  (ha : ∀ x : point (k := k) ⟶ prodVariety G S, pointImage x ∉ D → IsIso ((P.holPull x).map a))

include I hq he hM hA ha in
/-- **Source charts over a cover of the support make the direct image to the parameter
constant.** -/
theorem constant_push_of_sourceCharts [(I.operations.pull (toPoint S)).Full]
    (U₀ : X.obj.left.Opens)
    (hsupp : ∀ o, o ∈ familyOpen q e (prodVarietyFst X S) U₀ → o ∈ D) {κ : Type*} [Finite κ]
    (U : κ → X.obj.left.Opens) (hcover : ∀ v, v ∈ U₀ ∨ ∃ i, v ∈ U i)
    (F : ∀ i, SourceChart q e D off (U i)) :
    constantObjects I.operations S ((P.holPush (prodVarietySnd G S)).obj A) := by
  refine (constantObjects I.operations S).prop_of_iso
    ((P.holPush (prodVarietySnd G S)).mapIso ((I.operations.push_id _).some.app A))
    (constant_push_of_familyCharts (π := 𝟙 (prodVariety G S)) (base := prodVarietySnd G S)
      (p := q) (c := e) (l := prodVarietyFst X S) P I hM a hA ha U₀ hsupp U hcover
      (fun i => (F i).toFamilyChart hq he) fun i => ⟨eqToIso ?_⟩)
  exact congrArg (fun g => (P.holPull g).obj M)
    (Category.id_comp (prodVarietyFst (F i).source S ≫ (F i).point₀))

end Constant

section Families

open LanglandsStatement Polynomial

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc
  prod.map_fst prod.map_snd prod.map_fst_assoc prod.map_snd_assoc

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {R : Type u}
  [CommRing R] [Algebra k R] {a B : ℕ}

/-- A further factor is a product over the parameter with an identity. -/
theorem insertFactor_eq_parameterProdMap (Z : Over (Spec (CommRingCat.of k)))
    {X Y : Over (Spec (CommRingCat.of k))} (e : X ⨯ baseOver k R ⟶ Y ⨯ baseOver k R) :
    insertFactor Z e = parameterProdMap e (𝟙 (Z ⨯ baseOver k R)) := by
  have h : prod.lift ((prod.fst : (X ⨯ Z) ⨯ baseOver k R ⟶ _) ≫ prod.fst) prod.snd =
      prod.map prod.fst (𝟙 _) := by
    apply Limits.prod.hom_ext <;> simp
  apply Limits.prod.hom_ext
  · apply Limits.prod.hom_ext <;> simp [insertFactor, parameterProdMap, h]
  · simp [insertFactor, parameterProdMap]

/-- The map `q` of pairs is such a product. -/
theorem familyQ_eq_parameterProdMap (f : R[X]) (hf : f.Monic) (hfa : f.natDegree = a) :
    familyQ ρ B f hf hfa = parameterProdMap (familyLattice ρ B f hf hfa) (𝟙 _) :=
  insertFactor_eq_parameterProdMap _ _

end Families

end LanglandsSatake

end
