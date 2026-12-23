/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf

/-!
# Coloured `G`-cobordisms without graph

X-cobordisms are glued, put next to each other and compared like coloured `G`-cobordisms without
strata: the embedding of cobordisms in coloured cobordisms is a symmetric monoidal functor.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.compositeOfXCobordism`: composites.
* `FurtherTheory.GraphHQFT.ColouredCobordism.disjointUnionOfXCobordism`: disjoint unions.
* `FurtherTheory.GraphHQFT.ColouredCobordism.cylinderOfXCobordism`: cylinders.
* `FurtherTheory.GraphHQFT.ColouredCobordism.sameMorphism_ofXCobordism`: diffeomorphic X-cobordisms
  represent the same morphism.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- A map of X-cobordisms carries one without graph into another one. -/
def ColouredXGraph.Part.mapXCobordism {W V : XCobordism.{0} X x 2} {j : W.W → V.W}
    (he : IsClosedEmbedding j) (hs : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (ho : W.orientation.IsPreserving V.orientation j)
    (hb : KeepsBoundary (W := W.toCobordism) (V := V.toCobordism) j)
    (hj : ∀ w, V.charMap (j w) = W.charMap w) :
    (ColouredXGraph.ofXCobordism S φ W).Part (.ofXCobordism S φ V) ⟨_, rfl⟩ j where
  isClosedEmbedding := he
  contMDiff := hs
  isPreserving := ho
  keepsBoundary := hb
  mapsTo_points := mapsTo_empty _ _
  map := ⟨_, rfl⟩
  arc r := r.elim0
  coupon c := c.elim0
  isPart := ⟨fun c => c.elim0, fun c => c.elim0, fun r => r.elim0,
    fun w _ hw => (congrArg V.charMap hw).trans (hj w.1)⟩
  colourIso {_ r'} _ {_ _} := r'.elim0
  colourIso_detour {_ _ r'} := r'.elim0
  colourIso_detour' {_ r'} := r'.elim0
  hom_eq {_ _ c} := c.elim0

namespace ColouredCobordism

variable {L M N : XManifold.{0} X x 2} {W₀ W₁ W : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (g : XCobordism.Gluing W₀ W₁ W f)
  (a₀ : L.XHomeomorph W₀.xBase₀) (a₁ : M.XHomeomorph W₀.xBase₁) (b₀ : M.XHomeomorph W₁.xBase₀)
  (b₁ : N.XHomeomorph W₁.xBase₁)
  (h : ∀ m, b₀.toDiffeomorph m = f.toDiffeomorph (a₁.toDiffeomorph m))

/-- Glued X-cobordisms are composed as coloured cobordisms without graph. -/
def compositeOfXCobordism (c₀ : L.XHomeomorph W.xBase₀) (c₁ : N.XHomeomorph W.xBase₁)
    (h₀ : ∀ m, c₀.toDiffeomorph m = g.base₀.toDiffeomorph (a₀.toDiffeomorph m))
    (h₁ : ∀ m, c₁.toDiffeomorph m = g.base₁.toDiffeomorph (b₁.toDiffeomorph m)) :
    Composite (.ofXCobordism S φ W₀ a₀ a₁) (.ofXCobordism S φ W₁ b₀ b₁)
      (.ofXCobordism S φ W c₀ c₁) where
  j₀ := g.j₀
  j₁ := g.j₁
  isClosedEmbedding₀ := g.isClosedEmbedding₀
  isClosedEmbedding₁ := g.isClosedEmbedding₁
  contMDiff₀ := g.contMDiff₀
  contMDiff₁ := g.contMDiff₁
  isPreserving₀ := g.isPreserving₀
  isPreserving₁ := g.isPreserving₁
  glue m := by
    refine (g.glue m).trans (congrArg (fun m => g.j₁ (W₁.incl₀ m)) ?_)
    exact (congrArg f.toDiffeomorph (a₁.toDiffeomorph.apply_symm_apply m).symm).trans (h _).symm
  range_inter := g.range_inter
  range_union := g.range_union
  base₀ := ⟨g.base₀.toDiffeomorph, g.base₀.isPreserving, g.base₀.image_basepoints, fun _ => rfl⟩
  base₁ := ⟨g.base₁.toDiffeomorph, g.base₁.isPreserving, g.base₁.image_basepoints, fun _ => rfl⟩
  incl₀_comp := g.incl₀_comp
  incl₁_comp := g.incl₁_comp
  charMap₀ _ := rfl
  charMap₁ _ := rfl
  gluedMap := ⟨_, rfl⟩
  part₀ := .mapXCobordism S φ g.isClosedEmbedding₀ g.contMDiff₀ g.isPreserving₀
    (keepsBoundary_gluing₀ g) g.charMap₀
  part₁ := .mapXCobordism S φ g.isClosedEmbedding₁ g.contMDiff₁ g.isPreserving₁
    (keepsBoundary_gluing₁ g) g.charMap₁
  map_eq w w' hw := (g.charMap₀ w.1).symm.trans ((congrArg W.charMap hw).trans (g.charMap₁ w'.1))
  junction a := a.2.elim
  bijective_arc := ⟨fun r => (r.elim (fun r => r.elim0) fun r => r.elim0 :), fun r => r.elim0⟩
  bijective_coupon := ⟨fun c => (c.elim (fun a => a.2.elim)
    fun c => c.elim (fun c => c.elim0) fun c => c.elim0 :), fun c => c.elim0⟩
  points_eq := ⟨∅, empty_subset _, by
    change ∅ = g.j₀ '' ∅ ∪ g.j₁ '' ∅ ∪ ∅
    simp⟩
  source_eq := ⟨fun m => (congrArg W.incl₀ (h₀ m)).trans (g.incl₀_comp _).symm,
    fun {_ a} => a.2.elim⟩
  target_eq := ⟨fun m => (congrArg W.incl₁ (h₁ m)).trans (g.incl₁_comp _).symm,
    fun {_ a} => a.2.elim⟩

variable {L' L'' M' M'' : XManifold.{0} X x 2} {W' V : XCobordism.{0} X x 2} in
/-- A disjoint union of X-cobordisms is one of coloured cobordisms without graph. -/
def disjointUnionOfXCobordism (E : W.DisjointUnion W' V) (D₀ : L.DisjointUnion L' L'')
    (D₁ : M.DisjointUnion M' M'') (a₀ : L.XHomeomorph W.xBase₀) (a₁ : M.XHomeomorph W.xBase₁)
    (b₀ : L'.XHomeomorph W'.xBase₀) (b₁ : M'.XHomeomorph W'.xBase₁) (c₀ : L''.XHomeomorph V.xBase₀)
    (c₁ : M''.XHomeomorph V.xBase₁)
    (h₀ : ∀ m, c₀.toDiffeomorph (D₀.i m) = E.base₀.i (a₀.toDiffeomorph m))
    (h₀' : ∀ m, c₀.toDiffeomorph (D₀.j m) = E.base₀.j (b₀.toDiffeomorph m))
    (h₁ : ∀ m, c₁.toDiffeomorph (D₁.i m) = E.base₁.i (a₁.toDiffeomorph m))
    (h₁' : ∀ m, c₁.toDiffeomorph (D₁.j m) = E.base₁.j (b₁.toDiffeomorph m)) :
    DisjointUnion (.ofXManifold D₀) (.ofXManifold D₁) (.ofXCobordism S φ W a₀ a₁)
      (.ofXCobordism S φ W' b₀ b₁) (.ofXCobordism S φ V c₀ c₁) where
  i := E.i
  j := E.j
  isLocalDiffeomorph_i := E.isLocalDiffeomorph_i
  isLocalDiffeomorph_j := E.isLocalDiffeomorph_j
  injective_i := E.injective_i
  injective_j := E.injective_j
  isPreserving_i := E.isPreserving_i
  isPreserving_j := E.isPreserving_j
  isCompl_range := E.isCompl_range
  charMap_i _ := rfl
  charMap_j _ := rfl
  base₀ := { E.base₀ with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
  base₁ := { E.base₁ with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
  incl₀_i := E.incl₀_i
  incl₀_j := E.incl₀_j
  incl₁_i := E.incl₁_i
  incl₁_j := E.incl₁_j
  unionMap := ⟨_, rfl⟩
  part₀ := .mapXCobordism S φ
    (E.isLocalDiffeomorph_i.contMDiff.continuous.isClosedEmbedding E.injective_i)
    E.isLocalDiffeomorph_i.contMDiff E.isPreserving_i
    (ColouredXGraph.keepsBoundary_disjointUnion E) E.charMap_i
  part₁ := .mapXCobordism S φ
    (E.isLocalDiffeomorph_j.contMDiff.continuous.isClosedEmbedding E.injective_j)
    E.isLocalDiffeomorph_j.contMDiff E.isPreserving_j
    (ColouredXGraph.keepsBoundary_disjointUnion E.symm) E.charMap_j
  bijective_arc := ⟨fun r => (r.elim (fun r => r.elim0) fun r => r.elim0 :), fun r => r.elim0⟩
  bijective_coupon := ⟨fun r => (r.elim (fun r => r.elim0) fun r => r.elim0 :), fun r => r.elim0⟩
  points_eq := by
    change ∅ = E.i '' ∅ ∪ E.j '' ∅
    simp
  source_i := ⟨fun m => (congrArg V.incl₀ (h₀ m)).trans (E.incl₀_i _).symm, fun {_ a} => a.2.elim⟩
  source_j := ⟨fun m => (congrArg V.incl₀ (h₀' m)).trans (E.incl₀_j _).symm, fun {_ a} => a.2.elim⟩
  target_i := ⟨fun m => (congrArg V.incl₁ (h₁ m)).trans (E.incl₁_i _).symm, fun {_ a} => a.2.elim⟩
  target_j := ⟨fun m => (congrArg V.incl₁ (h₁' m)).trans (E.incl₁_j _).symm, fun {_ a} => a.2.elim⟩

/-- A map is in the class of an X-cobordism without graph if it is homotopic to the map of the
X-cobordism, relative to the base points. -/
def repOfXCobordism {W : XCobordism.{0} X x 2} (g : C(W.W, X))
    (hg : g.HomotopicRel W.charMap (boundaryPoints W.toCobordism)) :
    (ColouredXGraph.ofXCobordism S φ W).mapClass.Rep := by
  have h : ∀ p ∈ boundaryPoints W.toCobordism, W.charMap p = x := by
    rintro p (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [W.charMap_basepoint₀ m hm, W.charMap_basepoint₁ m hm]
  have hg' : ∀ p ∈ boundaryPoints W.toCobordism, g p = x := fun p hp =>
    (hg.some.eq_fst 1 hp).symm.trans ((hg.some.apply_one p).trans (h p hp))
  let i : C(↥(RibbonGraph.empty W.toCobordism).supportᶜ, W.W) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨⟨g.comp i, fun p hp => hg' p.1 (hp.resolve_right id)⟩,
    congrArg (BasedMap.HomotopyClass.comap i fun w hw => hw.resolve_right id)
      (Quotient.sound (s := BasedMap.setoid X x W.W (boundaryPoints W.toCobordism)) (a := ⟨g, hg'⟩)
        (b := ⟨W.charMap, h⟩) hg)⟩

variable {W V : XCobordism.{0} X x 2} (F : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.W)
  (hF : W.orientation.IsPreserving V.orientation F)
  (hc : (V.charMap.comp ⟨F, F.continuous⟩).HomotopicRel W.charMap (boundaryPoints W.toCobordism))
  (a₀ : M.XHomeomorph W.xBase₀) (a₁ : N.XHomeomorph W.xBase₁) (b₀ : M.XHomeomorph V.xBase₀)
  (b₁ : N.XHomeomorph V.xBase₁)
  (h₀ : ∀ m, V.incl₀ (b₀.toDiffeomorph m) = F (W.incl₀ (a₀.toDiffeomorph m)))
  (h₁ : ∀ m, V.incl₁ (b₁.toDiffeomorph m) = F (W.incl₁ (a₁.toDiffeomorph m)))

include F hF hc h₀ h₁ in
/-- Diffeomorphic X-cobordisms with homotopic maps represent the same morphism. -/
theorem sameMorphism_ofXCobordism :
    SameMorphism (.ofXCobordism S φ W a₀ a₁) (.ofXCobordism S φ V b₀ b₁) := by
  let f : (ColouredXGraph.ofXCobordism S φ W).Iso (.ofXCobordism S φ V) :=
    { toDiffeomorph := F
      isPreserving := hF
      image_boundaryPoints := by
        have e : ∀ {A B B' Y Y' : Type} (a : A → B) (i : B → Y) (F : Y → Y') (b : A → B')
            (j : B' → Y') (p : Set A) (q : Set B) (q' : Set B'), (∀ m, j (b m) = F (i (a m))) →
              a '' p = q → b '' p = q' → F '' (i '' q) = j '' q' := by
          rintro A B B' Y Y' a i F b j p _ _ h rfl rfl
          rw [image_image, image_image, image_image]
          exact image_congr fun m _ => (h m).symm
        exact (image_union _ _ _).trans (congrArg₂ _
          (e _ _ F _ _ _ _ _ h₀ a₀.image_basepoints b₀.image_basepoints)
          (e _ _ F _ _ _ _ _ h₁ a₁.image_basepoints b₁.image_basepoints))
      image_points := image_empty _
      arc := .refl _
      coupon := .refl _
      legs_eq := fun c => c.elim0
      image_face := fun e => (e.elim (fun r => r.elim0) fun r => r.elim0 :)
      framing_eq := fun e => (e.elim (fun r => r.elim0) fun r => r.elim0 :)
      mapClass_eq := ⟨repOfXCobordism S φ _ hc, ⟨_, rfl⟩, fun _ _ h => congrArg V.charMap h⟩
      colourIso := fun {_ _ r} => r.elim0
      colourIso_detour := fun {_ _ _ _ r} => r.elim0
      hom_comp := fun {_ _ c} => c.elim0 }
  exact .isomorphism f ⟨⟨h₀, fun {_ a} => a.2.elim⟩, h₁, fun {_ a} => a.2.elim⟩

/-- The map of a cylinder is homotopic to that of its incoming base, relative to the base points. -/
theorem homotopicRel_cylinder (F : M.Cylinder W) :
    (M.charMap.comp ⟨fun w => (F.toDiffeomorph.symm w).1, continuous_fst.comp
      F.toDiffeomorph.symm.continuous⟩).HomotopicRel W.charMap (boundaryPoints W.toCobordism) := by
  let E := F.toDiffeomorph
  have h₀ : ∀ m, W.charMap (E (m, 0)) = M.charMap m := fun m =>
    (congrArg W.charMap (F.zero m)).trans (F.base₀.charMap_comp m)
  refine ⟨⟨⟨⟨fun p : unitInterval × W.W => W.charMap (E ((E.symm p.2).1,
    (p.1 * (E.symm p.2).2 : unitInterval))), ?_⟩, fun w => ?_, fun w => ?_⟩, fun t w hw => ?_⟩⟩
  · have := E.continuous
    have := E.symm.continuous
    fun_prop
  · exact (congrArg (fun t : unitInterval => W.charMap (E ((E.symm w).1, t))) (zero_mul _)).trans
      (h₀ _)
  · exact (congrArg (fun t : unitInterval => W.charMap (E ((E.symm w).1, t))) (one_mul _)).trans
      (congrArg W.charMap (E.apply_symm_apply w))
  · obtain ⟨m, hm, s, rfl⟩ : ∃ m ∈ M.basepoints, ∃ s, E (m, s) = w := by
      rcases hw with ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩
      · obtain ⟨m, hm, rfl⟩ := F.base₀.image_basepoints.symm.subset hn
        exact ⟨m, hm, _, F.zero m⟩
      · obtain ⟨m, hm, rfl⟩ := F.base₁.image_basepoints.symm.subset hn
        exact ⟨m, hm, _, F.one m⟩
    have h := E.symm_apply_apply (m, s)
    exact (congrArg (fun q : M.M × unitInterval => W.charMap (E (q.1, t * q.2))) h).trans
      ((F.charMap_basepoint m hm _).trans ((congrArg (fun q : M.M × unitInterval => M.charMap q.1)
        h).trans (M.charMap_basepoint m hm)).symm)

/-- A cylinder is one as a coloured cobordism without graph. -/
def cylinderOfXCobordism (F : M.Cylinder W) (a₀ : M.XHomeomorph W.xBase₀)
    (a₁ : M.XHomeomorph W.xBase₁) (h₀ : ∀ m, a₀.toDiffeomorph m = F.base₀.toDiffeomorph m)
    (h₁ : ∀ m, a₁.toDiffeomorph m = F.base₁.toDiffeomorph m) :
    Cylinder (.ofXCobordism S φ W a₀ a₁) where
  toDiffeomorph := F.toDiffeomorph
  source_eq m := (congrArg W.incl₀ (h₀ m)).trans (F.zero m).symm
  target_eq m := (congrArg W.incl₁ (h₁ m)).trans (F.one m).symm
  coupons_eq := rfl
  arc := ⟨fun a => a.2.elim, fun r => r.elim0, fun a => a.2.elim, fun r => r.elim0⟩
  arc_eq a := a.2.elim
  framing_eq a := a.2.elim
  mapClass_eq := ⟨⟨_, rfl⟩, repOfXCobordism S φ _ (homotopicRel_cylinder F), fun _ _ _ hw =>
    congrArg M.charMap (congrArg Prod.fst
      ((congrArg F.toDiffeomorph.symm hw).trans (F.toDiffeomorph.symm_apply_apply _)))⟩
  colour_eq {_ _ a} := a.2.elim
  iso_eq {_ _ _ a} := a.2.elim
  source_colourIso {_ _ a} := a.2.elim
  target_colourIso {_ _ a} := a.2.elim

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
