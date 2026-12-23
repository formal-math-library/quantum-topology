/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ClosedImmersion
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionParts
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyChartProduct

/-!
# The parts of a product by the dimensions of its first factor

For smooth varieties `X` and `S` the products with `S` of the parts of `X` of one dimension are
finitely many disjoint open subvarieties covering `X × S`. On the part of dimension `n` the
projection to `S` is smooth of relative dimension `n`, and its fibre at a point `p` of `S` is the
part of `X`, embedded by the slice at `p`.

## Main definitions

* `LanglandsSatake.dimensionPartMap`: the inclusion of a part.
* `LanglandsSatake.pointSlice`: the slice at a point.

## Main results

* `LanglandsSatake.opensRange_dimensionPartMap`,
  `LanglandsSatake.pairwise_disjoint_dimensionPartMap`,
  `LanglandsSatake.iSup_opensRange_dimensionPartMap`
* `LanglandsSatake.smoothOfRelativeDimension_prodVarietySnd`
* `LanglandsSatake.isPullback_pointSlice`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry TopologicalSpace ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace LanglandsSatake

variable {k : Type u} [Field k] (A B X S : SmoothVariety k)

/-- The projection forgetting a factor of pure dimension `n` is smooth of relative dimension
`n`. -/
theorem smoothOfRelativeDimension_prodVarietySnd (n : ℕ) [SmoothOfRelativeDimension n A.obj.hom] :
    SmoothOfRelativeDimension n (toSchemeHom (prodVarietySnd A S)) :=
  (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
    (isPullback_prodVariety A S) ‹_›

/-- A product with a factor of pure dimension is of pure dimension. -/
theorem smoothOfRelativeDimension_prodVariety (n m : ℕ) [SmoothOfRelativeDimension n A.obj.hom]
    [SmoothOfRelativeDimension m S.obj.hom] :
    SmoothOfRelativeDimension (n + m) (prodVariety A S).obj.hom := by
  have := smoothOfRelativeDimension_prodVarietySnd A S n
  rw [← Over.w (prodVarietySnd A S).hom]
  exact smoothOfRelativeDimension_comp (n := n) (m := m) (toSchemeHom (prodVarietySnd A S))
    S.obj.hom

/-- The inclusion of the product with `S` of the part of `X` of dimension `n`. -/
abbrev dimensionPartMap (n : ℕ) : prodVariety (dimensionPart X n) S ⟶ prodVariety X S :=
  prodVarietyMap (openInclusion X (dimensionLocus X.obj n)) S

theorem dimensionPartMap_snd (n : ℕ) :
    dimensionPartMap X S n ≫ prodVarietySnd X S = prodVarietySnd (dimensionPart X n) S :=
  ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))

instance (n : ℕ) : IsOpenImmersion (toSchemeHom (dimensionPartMap X S n)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_prodVarietyFst _ _ S (openInclusion X (dimensionLocus X.obj n))) inferInstance

theorem opensRange_dimensionPartMap (n : ℕ) :
    (toSchemeHom (dimensionPartMap X S n)).opensRange =
      toSchemeHom (prodVarietyFst X S) ⁻¹ᵁ dimensionLocus X.obj n :=
  Opens.ext ((GLCoherent.range_of_isPullback
    (isPullback_prodVarietyFst _ _ S (openInclusion X (dimensionLocus X.obj n))).flip).trans
      (congrArg _ (Scheme.Opens.range_ι _)))

theorem pairwise_disjoint_dimensionPartMap : Pairwise fun i i' : PartIndex X =>
    (toSchemeHom (dimensionPartMap X S i)).opensRange ⊓
      (toSchemeHom (dimensionPartMap X S i')).opensRange = ⊥ := fun i i' h => by
  show _ ⊓ _ = ⊥
  rw [opensRange_dimensionPartMap, opensRange_dimensionPartMap]
  exact pairwise_disjoint_preimage _ (pairwise_disjoint_dimensionLocus X.obj)
    (Subtype.coe_ne_coe.2 h)

theorem iSup_opensRange_dimensionPartMap :
    ⨆ i : PartIndex X, (toSchemeHom (dimensionPartMap X S i)).opensRange = ⊤ := by
  simp only [opensRange_dimensionPartMap]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, hn⟩ := Opens.mem_iSup.1
    ((iSup_preimage (prodVarietyFst X S).hom (iSup_dimensionLocus X.obj)).ge
      (Set.mem_univ x))
  exact Opens.mem_iSup.2 ⟨⟨n, fun h => (h ▸ (show _ ∈ dimensionLocus X.obj n from hn) :
    _ ∈ (⊥ : X.obj.left.Opens))⟩, hn⟩

variable {S} (p : point ⟶ S)

/-- The slice at a point of the second factor. -/
def pointSlice : A ⟶ prodVariety A S :=
  ObjectProperty.homMk (prod.lift (𝟙 A.obj) ((toPoint A).hom ≫ p.hom))

theorem pointSlice_fst : pointSlice A p ≫ prodVarietyFst A S = 𝟙 A :=
  ObjectProperty.hom_ext _ (prod.lift_fst _ _)

theorem pointSlice_snd : pointSlice A p ≫ prodVarietySnd A S = toPoint A ≫ p :=
  ObjectProperty.hom_ext _ (prod.lift_snd _ _)

/-- The slice at `p` is the fibre of the projection at `p`. -/
theorem isPullback_pointSlice :
    IsPullback (toSchemeHom (pointSlice A p)) (toSchemeHom (toPoint A))
      (toSchemeHom (prodVarietySnd A S)) (toSchemeHom p) := by
  refine IsPullback.of_right ?_ (congrArg toSchemeHom (pointSlice_snd A p))
    (isPullback_prodVariety A S)
  rw [show toSchemeHom (pointSlice A p) ≫ toSchemeHom (prodVarietyFst A S) = 𝟙 _ from
      congrArg toSchemeHom (pointSlice_fst A p),
    show toSchemeHom p ≫ toSchemeHom (toPoint S) = 𝟙 _ from
      congrArg toSchemeHom (hom_ext_point (p ≫ toPoint S) (𝟙 point))]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩

instance : IsClosedImmersion (toSchemeHom (pointSlice A p)) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_pointSlice A p).flip
    inferInstance

/-- Slices commute with maps of the first factor. -/
theorem pointSlice_prodVarietyMap {A B : SmoothVariety k} (f : A ⟶ B) :
    pointSlice A p ≫ prodVarietyMap f S = f ≫ pointSlice B p := by
  refine ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)
  · simp [pointSlice, prodVarietyMap, prod.lift_fst]
  · simp only [pointSlice, prodVarietyMap, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.homMk_hom, Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id]
    rw [← Category.assoc]
    exact congrArg (· ≫ p.hom) (congrArg (·.hom) (hom_ext_point (toPoint A) (f ≫ toPoint B)))

/-- A point over `p` comes through the slice at `p`. -/
theorem comp_pointSlice_of_comp_snd (x : point ⟶ prodVariety A S)
    (hx : x ≫ prodVarietySnd A S = p) : (x ≫ prodVarietyFst A S) ≫ pointSlice A p = x := by
  refine ObjectProperty.hom_ext _ (Limits.prod.hom_ext ?_ ?_)
  · simp [pointSlice, prodVarietyFst, prod.lift_fst]
  · have h : (x ≫ prodVarietyFst A S) ≫ toPoint A = 𝟙 point := hom_ext_point _ _
    refine Eq.trans ?_ (congrArg (·.hom) hx).symm
    simp only [pointSlice, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc, prod.lift_snd]
    rw [← Category.assoc, ← Category.assoc,
      show (x.hom ≫ (prodVarietyFst A S).hom) ≫ (toPoint A).hom = 𝟙 _ from congrArg (·.hom) h,
      Category.id_comp]

end LanglandsSatake

end
