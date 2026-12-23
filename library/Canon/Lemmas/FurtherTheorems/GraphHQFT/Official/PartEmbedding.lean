/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Embedding

/-!
# Parts of `G`-graphs as embedded upright graphs

If a map carries a `G`-graph into a larger one and the boundary of its manifold into the boundary,
no arc is shortened.  So the upright graph is embedded, and its colouring is that of the larger one.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphPart.toEmbedding`: the embedding.
* `FurtherTheorems.GraphHQFT.GraphPart.colouringIso`: the isomorphism of the colourings.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB AlgebraicTopology
open FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphPart

open UprightGraph (ofRibbonGraph ribbonMap startClass)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {j : C(P.space.W, Q.space.W)} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : GGraph.IsPart P.rep Q.rep j arc coupon)
  (hb : MapsTo j ((𝓡∂ (2 + 1)).boundary P.space.W) ((𝓡∂ (2 + 1)).boundary Q.space.W))

include F hb in
/-- No arc is shortened. -/
theorem arc_eq (r : Fin P.graph.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    Q.graph.arc (arc r) p = j (P.graph.arc r p) := by
  obtain ⟨t, -, h, rfl | ⟨e, he, hi, -⟩⟩ := F.2.2.1 r p hp
  · exact h
  · exact ((𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem hi (hb he) rfl).elim

variable (hj : Injective j) (ho : ∀ v, (𝓡∂ (2 + 1)).IsInteriorPoint v →
    ∀ c : singularChain P.space.W 3,
      Manifold.IsLocalCycleAt P.space.orientation.toOrientation c v →
        Manifold.IsLocalCycleAt Q.space.orientation.toOrientation (singularChainPush 3 j c) (j v))
  (h : ∀ c, IsUprightAt P.graph c) (h' : ∀ c, IsUprightAt Q.graph c)

/-- **A part of a `G`-graph as an embedded upright graph.** -/
def toEmbedding : (ofRibbonGraph h).Embedding (ofRibbonGraph h') where
  map := j
  injective_map := hj
  isLocalCycleAt := ho
  coupon := coupon
  size_eq c := (length_eq F c false).symm
  arc := arc
  leg_eq top c i := leg_eq h h' F top c (i.cast (length_eq F c false).symm)
  map_coupon c _ hp := (F.2.1 c hp).symm
  exists_map_arc r p hp := ⟨p.2.1, hp.2.1, (arc_eq F hb r hp).symm⟩
  map_end r e _ _ hs _ hz := (arc_eq F hb r ⟨hs, RibbonGraph.level_mem e, hz⟩).symm

/-- The maps off both graphs agree. -/
theorem agree : UprightGraph.Refinement.Agree (toEmbedding F hb hj ho h h').map (ribbonMap h')
    (ribbonMap h) :=
  fun w' w hw => F.2.2.2 w w' hw

/-- The points of the copies are kept. -/
theorem height_eq (r : Fin P.graph.arcs) (t : unitInterval) :
    (toEmbedding F hb hj ho h h').height r t = t := by
  have h₁ := (toEmbedding F hb hj ho h h').front_eq r t
  have h₂ := arc_eq F hb r (p := (1 / 2, (t : ℝ), 1)) ⟨by norm_num, t.2, by norm_num⟩
  have := (Q.graph.injOn_thick (.inl (arc r)))
    (show (1 / 2, (t : ℝ), (1 : ℝ)) ∈ box from ⟨by norm_num, t.2, by norm_num⟩)
    (show (1 / 2, ((toEmbedding F hb hj ho h h').height r t : ℝ), (1 : ℝ)) ∈ box from
      ⟨by norm_num, Subtype.property _, by norm_num⟩) (h₂.trans h₁)
  exact (Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this)).symm

/-- The paths from the start of the image of an arc to that of the arc. -/
theorem arcClass_toEmbedding {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r') :
    (toEmbedding F hb hj ho h h').arcClass (agree F hb hj ho h h') (r := r) hr =
      arcClass h h' F hr.symm := by
  have h₁ := along_comp (κ := (ribbonMap h').comp ((ofRibbonGraph h').front r'))
    (κ' := (ribbonMap h).comp ((ofRibbonGraph h).front r)) ((toEmbedding F hb hj ho h h').height r)
    (fun t => ((toEmbedding F hb hj ho h h').map_front_eq (agree F hb hj ho h h') hr t).symm)
    (s := unitHalf) (t := 1) rfl rfl
  refine Eq.symm ((congrArg (Path.Homotopic.Quotient.trans _) (h₁.trans
    (along_congr (height_eq F hb hj ho h h' r unitHalf) rfl _ _))).trans ?_)
  exact along_trans _ _ _

section Elements

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element by which the tracks of an arc and of its image differ. -/
theorem quot_eq_arcElem {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r')
    (τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r'))))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    quot φ τ' (τ.cast rfl (map_arc F hr.symm)) =
      (toEmbedding F hb hj ho h h').arcElem (agree F hb hj ho h h') φ (r := r) hr
        (τ'.trans (startClass h' r')) (τ.trans (startClass h r)) :=
  (between_arcClass h h' F φ hr.symm τ' τ).symm.trans (congrArg (fun δ => between φ
    (τ'.trans (startClass h' r')) δ _) (arcClass_toEmbedding F hb hj ho h h' hr).symm)

/-- The element by which the tracks of a coupon and of its image differ. -/
theorem quot_eq_couponElem {c : Fin P.graph.coupons}
    (s' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (coupon c)))))
    (s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) :
    quot φ s' (s.cast rfl (map_coupon F c)) =
      (toEmbedding F hb hj ho h h').couponElem (agree F hb hj ho h h') φ (c := c) s' s := by
  have key : ∀ {y : X} (e : Q.map (Q.graph.copy (.inr (coupon c))) = y)
      (s : Path.Homotopic.Quotient x y), quot φ s' (s.cast rfl e) =
        between φ s' (along ((ribbonMap h').comp ((ofRibbonGraph h').couponFront (coupon c)))
          (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf)) rfl e) s := by
    rintro _ rfl s
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, between]
    exact congrArg (quot φ · s) ((congrArg (Path.Homotopic.Quotient.trans s')
      (along_self _ _)).trans (Path.Homotopic.Quotient.trans_refl _)).symm
  exact key (map_coupon F c) s

end Elements

variable {F} {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {a : Colouring S φ P.toGGraph}
  {b : Colouring S φ Q.toGGraph} (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
  (hU' : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ' r)) (U' r))

/-- The isomorphisms for the arcs, for any name of the image. -/
theorem arcIso_toEmbedding {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r') :
    (toEmbedding F hb hj ho h h').arcIso (agree F hb hj ho h h')
        (ρ' := fun r' => (τ' r').trans (startClass h' r'))
        (ρ := fun r => (τ r).trans (startClass h r))
        (fun r => arcIso E f.toFrame f'.toFrame rfl
          (quot_eq_arcElem F hb hj ho h h' φ rfl (τ' (arc r)) (τ r))) hr =
      arcIso E f.toFrame f'.toFrame hr.symm
        (quot_eq_arcElem F hb hj ho h h' φ hr (τ' r') (τ r)) := by
  subst hr
  rfl

/-- **The colouring of a part is that of the larger graph**, in the language of upright graphs. -/
def colouringIso : (toEmbedding F hb hj ho h h').ColouringIso (agree F hb hj ho h h')
    (UprightGraph.Colouring.ofSystem h' hU' m') (UprightGraph.Colouring.ofSystem h hU m) where
  iso r := arcIso E f.toFrame f'.toFrame rfl
    (quot_eq_arcElem F hb hj ho h h' φ rfl (τ' (arc r)) (τ r))
  hom_comp c := by
    have hB : ∀ top, (toEmbedding F hb hj ho h h').baseIso (agree F hb hj ho h h')
        (ρ' := fun r' => (τ' r').trans (startClass h' r'))
        (ρ := fun r => (τ r).trans (startClass h r)) (fun r => arcIso E f.toFrame f'.toFrame rfl
          (quot_eq_arcElem F hb hj ho h h' φ rfl (τ' (arc r)) (τ r))) (τ' := σ') (τ := σ) c top =
      uprightBaseIso h h' E f f' (fun top i => quot_eq_arcElem F hb hj ho h h' φ
        ((toEmbedding F hb hj ho h h').arc_leg top c i) (τ' _) (τ _))
          (fun top i => ((toEmbedding F hb hj ho h h').elem_mul_arcElem (agree F hb hj ho h h') φ
            top c i _ _ _ _).symm) top := fun top =>
      congrArg (tensorIso _ _) (funext fun i => congrArg (S.action.moveIso _)
        (arcIso_toEmbedding hb hj ho h h' E f f' _))
    have := hom_comp_upright h h' E f f'
      (quot_eq_couponElem F hb hj ho h h' φ (σ' (coupon c)) (σ c))
      (fun top i => quot_eq_arcElem F hb hj ho h h' φ
        ((toEmbedding F hb hj ho h h').arc_leg top c i) (τ' _) (τ _))
      (fun top i => ((toEmbedding F hb hj ho h h').elem_mul_arcElem (agree F hb hj ho h h') φ
        top c i _ _ _ _).symm) hU hU'
    rw [← hB, ← hB] at this
    exact this

end FurtherTheorems.GraphHQFT.GraphPart

end
