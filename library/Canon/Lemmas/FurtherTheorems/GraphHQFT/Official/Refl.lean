/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Ends
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Mapped
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement

/-!
# Every coloured cobordism refines itself

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.refl`: the identity of a `G`-graph as a refinement.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.refl`: the identity of a colouring.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.isRefinement_refl`: a coloured cobordism refines itself.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The identity of a graph. -/
def refl (P : MappedGraph X x) : Refinement P.toGGraph P.toGGraph where
  toIso := .refl _
  mapsTo_support := mapsTo_id _
  g := P.rep
  h := P.rep
  map_eq _ _ h := congrArg P.map (Subtype.ext h)
  arc := id
  arc_eq _ q hq := ⟨q.2.1, hq.2.1, rfl⟩
  coupon := id
  coupon_eq _ _ _ := rfl
  legs_eq _ _ := (List.map_id _).symm
  inserted c hc := (hc ⟨c, rfl⟩).elim

variable {P : MappedGraph X x} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- A track follows another one only if both lead to the same arc. -/
theorem arc_of_follows {q p : P.Point} {r' r : Fin P.graph.arcs} {γ' : P.Track q (.inl r')}
    {γ : P.Track p (.inl r)} {a : G} (h : (refl P).Follows φ γ' γ a) : r' = r := by
  obtain ⟨e, -, he, -⟩ := h
  by_contra hr
  exact (P.graph.arc_disjoint _ _ hr).ne_of_mem
    ⟨_, ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩, rfl⟩
      ⟨_, ⟨e.2.1, e.2.2, by norm_num⟩, rfl⟩ he

/-- The element by which two tracks differ is that of a detour. -/
theorem elem_of_differsBy {q p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 w} {γ : Path.Homotopic.Quotient p.1 w} {a : G}
    (h : GGraph.DiffersBy φ P.rep P.rep γ' γ a) :
    GGraph.elem φ (p := q) (q := p) (γ'.trans γ.symm) = a := by
  obtain ⟨e, rfl⟩ := h
  rw [MappedGraph.elem_trans_symm, quot, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

theorem differsBy_of_follows {q p : P.Point} {r : Fin P.graph.arcs} {γ' : P.Track q (.inl r)}
    {γ : P.Track p (.inl r)} {a : G} (h : (refl P).Follows φ γ' γ a) :
    GGraph.DiffersBy φ P.rep P.rep γ' γ a := by
  obtain ⟨e, δ, he, rfl, hD⟩ := h
  have hc := P.graph.injOn_thick (.inl r)
    (x₁ := (RibbonGraph.centre.1.1, RibbonGraph.centre.1.2, 1)) (x₂ := (e.1.1, e.1.2, 1))
    ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩
    ⟨e.2.1, e.2.2, by norm_num⟩ he
  obtain rfl : RibbonGraph.centre = e :=
    Subtype.ext (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) hc)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hc))
  rwa [← RibbonGraph.mk_map_copyPoint _ _ (.refl RibbonGraph.centre),
    show Path.Homotopic.Quotient.mk ((Path.refl RibbonGraph.centre).map _) = .refl _ from rfl,
    Path.Homotopic.Quotient.trans_refl]

theorem elem_of_follows {q p : P.Point} {r : Fin P.graph.arcs} {γ' : P.Track q (.inl r)}
    {γ : P.Track p (.inl r)} {a : G} (h : (refl P).Follows φ γ' γ a) :
    GGraph.elem φ (p := q) (q := p) (γ'.trans γ.symm) = a :=
  elem_of_differsBy (differsBy_of_follows h)

theorem trans_symm_leg {q p : P.Point} {c : Fin P.graph.coupons} (γ' : P.Track q (.inr c))
    (γ : P.Track p (.inr c)) (top : Bool) (i) :
    (γ'.trans γ.symm).trans (GGraph.leg γ top i) = GGraph.leg γ' top i := by
  rw [GGraph.trans_leg, MappedGraph.trans_symm_trans]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} (u : Colouring S φ P.toGGraph)

/-- The isomorphism of the colours of two tracks of an arc. -/
def followIso {q p : P.Point} {r' r : Fin P.graph.arcs} (γ' : P.Track q (.inl r'))
    (γ : P.Track p (.inl r)) (a : G) (ha : (refl P).Follows φ γ' γ a) :
    u.colour γ' ≅ (S.action.F a).obj (u.colour γ) := by
  obtain rfl := arc_of_follows ha
  exact u.iso (γ'.trans γ.symm) γ γ' (MappedGraph.trans_symm_trans _ _) a
    (elem_of_follows ha)

/-- It is the isomorphism of every detour that leads from one track to the other. -/
theorem exists_followIso_eq {q p : P.Point} {r : Fin P.graph.arcs} {γ' : P.Track q (.inl r)}
    {γ : P.Track p (.inl r)} {a : G} (ha : (refl P).Follows φ γ' γ a) {β : P.Detour q p}
    (hβ : β.trans γ = γ') : ∃ hb, followIso u γ' γ a ha = u.iso β γ γ' hβ a hb := by
  have h : β = γ'.trans γ.symm := by
    rw [← hβ, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  subst h
  exact ⟨elem_of_follows ha, rfl⟩

theorem hom_comp_of_eq {q p : P.Point} {c : Fin P.graph.coupons} (γ' : P.Track q (.inr c))
    (γ : P.Track p (.inr c)) (a : G) (ha : GGraph.DiffersBy φ P.rep P.rep γ' γ a)
    {κ : ∀ top i, u.colour (GGraph.leg γ' top i) ≅
      (S.action.F a).obj (u.colour (GGraph.leg γ top i))}
    (hκ : ∀ top i, ∃ h₁ h₂, κ top i = u.iso (γ'.trans γ.symm) (GGraph.leg γ top i)
      (GGraph.leg γ' top i) h₁ a h₂) :
    u.hom γ' ≫ (tensorIso (Y := fun i => signed (((P.graph.legs c true).get i).2 != true)
        (u.colour (GGraph.leg γ true i))) (S.action.F a) rfl fun i =>
          signedIso _ (κ true i) rfl).hom =
      (tensorIso (Y := fun i => signed (((P.graph.legs c false).get i).2 != false)
        (u.colour (GGraph.leg γ false i))) (S.action.F a) rfl fun i =>
          signedIso _ (κ false i) rfl).hom ≫ (S.action.F a).map (u.hom γ) := by
  obtain rfl : κ = fun top i => u.iso (γ'.trans γ.symm) (GGraph.leg γ top i)
      (GGraph.leg γ' top i) (trans_symm_leg γ' γ top i) a (elem_of_differsBy ha) :=
    funext₂ fun top i => (hκ top i).choose_spec.choose_spec
  exact u.hom_natural _ γ γ' (MappedGraph.trans_symm_trans _ _) a (elem_of_differsBy ha)

/-- **The identity of a colouring.** -/
def ColouringIso.refl : (Refinement.refl P).ColouringIso u u where
  iso γ' := fun γ a ha => followIso u γ' γ a ha
  iso_detour β γ' γ'' hγ := fun γ a b hb ha hba => by
    obtain rfl := arc_of_follows ha
    have h : (β.trans (γ'.trans γ.symm)).trans γ = γ'' := by
      rw [← hγ, Path.Homotopic.Quotient.trans_assoc, MappedGraph.trans_symm_trans]
    obtain ⟨hc, e⟩ := exists_followIso_eq u hba h
    exact e.trans (u.iso_trans ..)
  iso_detour' γ' := fun β γ γ'' hγ a b hb ha hab => by
    obtain rfl := arc_of_follows ha
    have h : ((γ'.trans γ''.symm).trans β).trans γ = γ' := by
      rw [Path.Homotopic.Quotient.trans_assoc, hγ, MappedGraph.trans_symm_trans]
    obtain ⟨hc, e⟩ := exists_followIso_eq u hab h
    exact e.trans (u.iso_trans ..)
  hom_comp γ' γ a ha := hom_comp_of_eq u γ' γ a ha fun top i => ⟨trans_symm_leg γ' γ top i,
    exists_followIso_eq u ((Refinement.refl P).follows_leg ha top i) (trans_symm_leg γ' γ top i)⟩
  hom_inserted hc := (hc ⟨_, rfl⟩).elim

/-- The identity carries an identification with an end to itself. -/
theorem ColouringIso.carries_refl {M : LabelledSurface S φ}
    {B : XManifold.{0} PUnit.{1} PUnit.unit 2} {i : B.M → P.space.W}
    {f : {m // i m ∉ P.graph.support} → X} {o : Bool} (E : M.EndIso u B i f o) (hc : Continuous i)
    (hi : Function.Injective i)
    (hb : range i ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) : (ColouringIso.refl u).Carries E E := by
  refine ⟨fun _ => rfl, fun {a p r} γ hγ {p' r'} γ' hγ' h₁ => ?_⟩
  obtain ⟨⟩ := E.eq_of_carries hc hi hb hγ hγ'
  obtain ⟨h₂, h⟩ := exists_followIso_eq u h₁ (β := .refl _) (Path.Homotopic.Quotient.refl_trans _)
  refine Eq.trans ?_ (congrArg (· ≪≫ S.action.unitIso.app _ ≪≫ E.colourIso γ hγ)
    (h.trans (u.iso_refl _ _ _))).symm
  exact (Iso.symm_self_id_assoc _ _).symm

end FurtherTheorems.GraphHQFT.Refinement

namespace FurtherTheorems.GraphHQFT.GraphCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface S φ}

/-- **Every coloured cobordism refines itself.** -/
theorem isRefinement_refl (W : GraphCobordism M N) : W.IsRefinement W := by
  let P := W.withMap W.nonempty_extension.some
  exact ⟨Refinement.refl P.toMappedGraph, .refl P.colouring,
    Refinement.ColouringIso.carries_refl (P := P.toMappedGraph) _ _
      W.space.isClosedEmbedding₀.continuous W.space.isClosedEmbedding₀.injective
      (subset_union_left.trans W.space.range_union.subset),
    Refinement.ColouringIso.carries_refl (P := P.toMappedGraph) _ _
      W.space.isClosedEmbedding₁.continuous W.space.isClosedEmbedding₁.injective
      (subset_union_right.trans W.space.range_union.subset)⟩

end FurtherTheorems.GraphHQFT.GraphCobordism

end
