/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Cylinder
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism

/-!
# Cylinders as upright graphs

## Main definitions

* `HQFT.Cobordism.ends`: the inclusion of the boundary of a cobordism.
* `FurtherTheorems.GraphHQFT.TiledSurface.uprightPosts`: the segments over the marked points.
* `FurtherTheorems.GraphHQFT.LabelledSurface.uprightCylinder`: the cylinder over a coloured surface.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace HQFT.Cobordism

variable {n : ℕ} (W : HQFT.Cobordism.{0} n)

/-- The inclusion of both parts of the boundary of a cobordism. -/
def ends : C(W.base₀.M ⊕ W.base₁.M, W.W) :=
  ⟨Sum.elim W.incl₀ W.incl₁,
    W.isClosedEmbedding₀.continuous.sumElim W.isClosedEmbedding₁.continuous⟩

theorem injective_ends : Injective W.ends :=
  W.isClosedEmbedding₀.injective.sumElim W.isClosedEmbedding₁.injective fun _ _ =>
    W.disjoint_range.ne_of_mem (mem_range_self _) (mem_range_self _)

theorem range_ends : range W.ends = (𝓡∂ (n + 1)).boundary W.W :=
  (Sum.elim_range _ _).trans W.range_union

end HQFT.Cobordism

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The segments over the marked points of a surface, as an upright graph in the cylinder. -/
def TiledSurface.uprightPosts (M : TiledSurface X x) :
    UprightGraph M.bare.cylinderCobordism.toCobordism where
  Arc := Fin M.marks
  Coupon := Fin 0
  finite_arc := inferInstance
  finite_coupon := inferInstance
  size c := c.elim0
  size_pos c := c.elim0
  leg _ a := a.1.elim0
  injective_leg _ a := a.1.elim0
  arc := M.posts.arc
  coupon c := c.elim0
  isThick_coupon c := c.elim0
  isThick_arc r := by
    convert isThick_overTile (M := M.bare) (M.isTile r)
    · exact eq_univ_of_forall fun _ ⟨a, _⟩ => a.1.elim0
    · rfl
  arc_eq_coupon _ a := a.1.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint := M.posts.arc_disjoint
  arc_coupon _ c := c.elim0

variable {k : Type w} [Field k] {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {S : BraidedGCrossed k G B}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace LabelledSurface

variable (M : LabelledSurface S φ)

/-- The cylinder over a coloured surface, as an upright graph between marked surfaces. -/
def cylinderGraph : UprightCobordism M M where
  space := M.bare.cylinderCobordism.toCobordism
  graph := M.uprightPosts
  map := M.charMap.1.comp M.postProj
  place := M.bare.cylinderCobordism.toCobordism.ends
  injective_place := HQFT.Cobordism.injective_ends _
  range_place := HQFT.Cobordism.range_ends _
  arcAt := Sum.elim id id
  tile_eq i q _ := by
    rcases i with a | a
    · exact (slice_tile a false rfl q).trans (congrArg (fun e => M.posts.arc a (q.1, level e, q.2))
        (beq_false (M.sign a)))
    · exact (slice_tile a true rfl q).trans (congrArg (fun e => M.posts.arc a (q.1, level e, q.2))
        (beq_true (M.sign a)))
  exists_arcAt r e _ := by
    by_cases h : M.sign r = e
    exacts [⟨.inr r, rfl, h⟩, ⟨.inl r, rfl, Bool.not_eq.2 h⟩]
  map_inl m h := rfl
  map_inr m h := rfl

theorem along_front (a : Fin M.marks) (s t : I) :
    along (M.cylinderGraph.map.comp (M.cylinderGraph.graph.front a)) (s := s) (t := t) rfl
      rfl = .refl (M.charMap.1 (M.pushed a)) :=
  (mk_eq_along (κ := M.cylinderGraph.map.comp (M.cylinderGraph.graph.front a)) rfl rfl
    (.refl (M.charMap.1 (M.pushed a))) (straight s t) fun _ => rfl).symm

theorem between_tileClass (i : Marks M M) : between φ (markTrack i) (M.cylinderGraph.tileClass i)
    (TiledSurface.image (M.track (M.cylinderGraph.arcAt i)).2) = 1 := by
  rcases i with a | a
  · exact (congrArg (between φ _ · _) (M.along_front a _ _)).trans (between_self φ _)
  · exact (congrArg (between φ _ · _) (M.along_front a _ _)).trans (between_self φ _)

theorem degree_uprightCylinder (a : Fin M.marks) :
    UprightGraph.degree (Γ := M.uprightPosts) (g := M.cylinderGraph.map) (r := a) φ
      (TiledSurface.image (M.track a).2) = TiledSurface.degree φ (M.track a).2 := by
  rw [TiledSurface.degree_eq_quot]
  have h : ∀ (m m' c d : Path.Homotopic.Quotient (M.charMap.1 (M.pushed a))
      (M.charMap.1 (M.pushed a))), c = .refl _ → d = .refl _ → m = m' →
      between φ (TiledSurface.image (M.track a).2) ((c.trans m).trans d)
        (TiledSurface.image (M.track a).2) =
        FurtherTheory.GraphHQFT.quot φ ((TiledSurface.image (M.track a).2).trans m')
          (TiledSurface.image (M.track a).2) := by
    rintro m _ _ _ rfl rfl rfl
    rw [between, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  exact h _ _ _ _ (M.along_front a _ _) (M.along_front a _ _) rfl

/-- **The cylinder over a coloured surface, as an upright graph between coloured surfaces.** -/
def uprightCylinder : UprightBordism M M where
  toUprightCobordism := M.cylinderGraph
  colouring :=
    { track a := TiledSurface.image (M.track a).2
      couponTrack c := c.elim0
      colour := M.colour
      colour_mem a := (congrArg (S.grading.component · (M.colour a))
        (M.degree_uprightCylinder a)).mpr (M.colour_mem a)
      hom c := c.elim0 }
  colourIso
    | .inl a => (S.action.unitIso.app _).symm ≪≫
        (S.action.congrIso (M.between_tileClass (.inl a)).symm).app _
    | .inr a => (S.action.unitIso.app _).symm ≪≫
        (S.action.congrIso (M.between_tileClass (.inr a)).symm).app _

end LabelledSurface

end FurtherTheorems.GraphHQFT
