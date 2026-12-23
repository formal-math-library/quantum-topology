/-
Coloured G-graphs inside others.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Mapped

/-!
# Embeddings of coloured `G`-graphs

An embedding of a manifold may carry a coloured `G`-graph into another one.  This serves
isomorphisms and the pieces of a glued graph.

## Main definitions

* `FurtherTheory.GraphHQFT.MappedGraph.Embedding`: embeddings of `G`-graphs.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding`: embeddings of coloured `G`-graphs.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The map `j` embeds the `G`-graph `P` into the `G`-graph `Q`: it is a smooth embedding of the
manifolds that preserves the orientation, arcs and coupons go to arcs and coupons with the same
boxes and the same attached ends, and off the graphs the map of `Q` is that of `P`. -/
structure MappedGraph.Embedding (P Q : MappedGraph X x) (j : P.space.W → Q.space.W) where
  isClosedEmbedding : IsClosedEmbedding j
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j
  isPreserving : P.space.orientation.IsPreserving Q.space.orientation j
  /-- The image of an arc. -/
  arc : Fin P.graph.arcs → Fin Q.graph.arcs
  /-- The image of a coupon. -/
  coupon : Fin P.graph.coupons → Fin Q.graph.coupons
  legs_eq : ∀ c top, Q.graph.legs (coupon c) top = (P.graph.legs c top).map (Prod.map arc id)
  arc_eq : ∀ r, ∀ p ∈ box, Q.graph.arc (arc r) p = j (P.graph.arc r p)
  coupon_eq : ∀ c, ∀ p ∈ box, Q.graph.coupon (coupon c) p = j (P.graph.coupon c p)
  map_eq : ∀ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ), (w' : Q.space.W) = j w →
    Q.map w' = P.map w

namespace MappedGraph

variable {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)

namespace Embedding

include F in
theorem length_eq (c : Fin P.graph.coupons) (top : Bool) :
    (Q.graph.legs (F.coupon c) top).length = (P.graph.legs c top).length :=
  RibbonGraph.length_of_eq_map (F.legs_eq c top)

theorem get_eq (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    (Q.graph.legs (F.coupon c) top).get i =
      Prod.map F.arc id ((P.graph.legs c top).get (i.cast (F.length_eq c top))) :=
  RibbonGraph.get_of_eq_map (F.legs_eq c top) i

/-- The image of a stratum. -/
def stratum : P.graph.Stratum → Q.graph.Stratum :=
  Sum.map F.arc F.coupon

theorem thick_eqOn (e : P.graph.Stratum) :
    EqOn (Q.graph.thick (F.stratum e)) (j ∘ P.graph.thick e) box := fun p hp => by
  cases e with
  | inl r => exact F.arc_eq r p hp
  | inr c => exact F.coupon_eq c p hp

theorem copyPoint_eq (e : P.graph.Stratum) (a : unitSquare) :
    (Q.graph.copyPoint (F.stratum e) a : Q.space.W) = j (P.graph.copyPoint e a) :=
  RibbonGraph.copyPoint_of_eqOn (F.thick_eqOn e) a

theorem copyPath_eq (e : P.graph.Stratum) (a b : unitSquare) (s : I) :
    (Q.graph.copyPath (F.stratum e) a b s : Q.space.W) = j (P.graph.copyPath e a b s) :=
  RibbonGraph.copyPath_of_eqOn (F.thick_eqOn e) rfl rfl s

theorem legPath_eq (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) (s : I) :
    (Q.graph.legPath (F.coupon c) top i s : Q.space.W) =
      j (P.graph.legPath c top (i.cast (F.length_eq c top)) s) :=
  RibbonGraph.legPath_of_eqOn (F.legs_eq c top) (fun p hp => F.coupon_eq c p hp)
    (fun r p hp => F.arc_eq r p hp) i s

include F

/-- Different arcs have different images. -/
theorem injective_arc : Function.Injective F.arc := fun r r' h => by
  have hc : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  by_contra hr
  refine (P.graph.arc_disjoint r r' hr).ne_of_mem ⟨_, hc, rfl⟩ ⟨_, hc, rfl⟩
    (F.isClosedEmbedding.injective ?_)
  rw [← F.arc_eq r _ hc, ← F.arc_eq r' _ hc, h]

/-- Different coupons have different images. -/
theorem injective_coupon : Function.Injective F.coupon := fun c c' h => by
  have hc : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  by_contra hr
  refine (P.graph.coupon_disjoint c c' hr).ne_of_mem ⟨_, hc, rfl⟩ ⟨_, hc, rfl⟩
    (F.isClosedEmbedding.injective ?_)
  rw [← F.coupon_eq c _ hc, ← F.coupon_eq c' _ hc, h]

end Embedding

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

theorem DiffersBy.leg (F : P.Embedding Q j) {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    {γ' : Q.Track q (.inr (F.coupon c))} {γ : P.Track p (.inr c)} {a : G}
    (h : DiffersBy φ γ' γ a) (top : Bool) (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    DiffersBy φ (GGraph.leg γ' top i) (GGraph.leg γ top (i.cast (F.length_eq c top))) a :=
  h.trans_mk _ _ fun s => F.map_eq _ _ (F.legPath_eq c top i s)

end MappedGraph

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}

/-- The isomorphism between the objects of corresponding bases of coupons that is given by
isomorphisms between the colours of corresponding arcs. -/
def MappedGraph.Embedding.baseIso (F : P.toMappedGraph.Embedding Q.toMappedGraph j)
    (w : ∀ {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
      {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (_ : r' = F.arc r) (a : G)
      (_ : MappedGraph.DiffersBy φ γ' γ a),
      Q.colouring.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ))
    {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons} (γ' : Q.Track q (.inr (F.coupon c)))
    (γ : P.Track p (.inr c)) (a : G) (ha : MappedGraph.DiffersBy φ γ' γ a) (top : Bool) :
    Q.colouring.base γ' top ≅ (S.action.F a).obj (P.colouring.base γ top) :=
  tensorIso _ (F.length_eq c top) fun i => signedIso _
    (w _ _ (congrArg Prod.fst (F.get_eq c top i)) a (ha.leg F top i)) (by rw [F.get_eq]; rfl)

variable (P Q j) in
/-- The map `j` embeds the coloured `G`-graph `P` into the coloured `G`-graph `Q`: it embeds the
`G`-graph, and for all tracks `γ'` and `γ` of corresponding arcs, whose images in the target differ
by the element `a`, there is an isomorphism `u'_γ' ≅ T_a u_γ`, compatible with the isomorphisms of
both colourings for detours and with the morphisms of the coupons. -/
structure ColouredMappedGraph.Embedding extends
    toGraphEmbedding : P.toMappedGraph.Embedding Q.toMappedGraph j where
  /-- The isomorphism of the colours along `γ'` and `γ`. -/
  iso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = arc r) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) :
    Q.colouring.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ)
  iso_left {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q) (γ' : Q.Track q (.inl r'))
    (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (hr : r' = arc r) (a b : G) (hb : GGraph.elem φ β = b) (ha hba) :
    iso γ'' γ hr (b * a) hba = Q.colouring.iso β γ' γ'' hγ b hb ≪≫
      (S.action.F b).mapIso (iso γ' γ hr a ha) ≪≫ (S.action.γ b a).app (P.colouring.colour γ)
  iso_right {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p p' : P.Point}
    {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r))
    (γ'' : P.Track p' (.inl r)) (hγ : β.trans γ = γ'') (hr : r' = arc r) (a b : G)
    (hb : GGraph.elem φ β = b) (ha hab) :
    iso γ' γ hr (a * b) hab = iso γ' γ'' hr a ha ≪≫
      (S.action.F a).mapIso (P.colouring.iso β γ γ'' hγ b hb) ≪≫
        (S.action.γ a b).app (P.colouring.colour γ)
  hom_natural {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (coupon c))) (γ : P.Track p (.inr c)) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) :
    Q.colouring.hom γ' ≫ (toGraphEmbedding.baseIso iso γ' γ a ha true).hom =
      (toGraphEmbedding.baseIso iso γ' γ a ha false).hom ≫ (S.action.F a).map (P.colouring.hom γ)

end FurtherTheory.GraphHQFT
