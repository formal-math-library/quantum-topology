/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing

/-!
# Coloured graphs with given maps of their ends

A homotopy class of maps on the complement of a `G`-graph determines the maps of the ends of the
manifold up to homotopy.  Here these maps are given, and two coloured graphs are glued if the maps
of the glued ends agree.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.IsPart.ColouringIso`: the colouring of a part of a graph.
* `FurtherTheorems.GraphHQFT.ExactGraph`: coloured graphs with maps of their ends.
* `FurtherTheorems.GraphHQFT.ExactGraph.Gluing`, `ExactGraph.DisjointUnion`: composites and unions.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The ends of arcs that are in `B`. -/
abbrev RibbonGraph.TipIn {V : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph V) (B : Set V.W) : Type :=
  {a : Fin Γ.arcs × Bool // Γ.tip a ∈ B}

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace GGraph

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

/-- An **isomorphism** between the colouring `u` of the `G`-graph `P` and that of its image in the
`G`-graph `Q` with the colouring `v`.  A track `γ'` of the image of an arc is a product `α j(γ)` for
a track `γ` of the arc in `P` and a path `α` from base point to base point, which gives the element
`a` of `G`, and the colour of `γ'` is `T_a u_γ`.  The isomorphisms agree with those of both
colourings for detours, and they carry the morphism of a coupon to that of its image. -/
structure IsPart.ColouringIso (F : IsPart g h j arc coupon) (u : Colouring S φ P)
    (v : Colouring S φ Q) where
  /-- The isomorphism of the colour of `γ'`. -/
  iso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = arc r) (a : G)
    (ha : DiffersBy φ h g γ' γ a) : v.colour γ' ≅ (S.action.F a).obj (u.colour γ)
  iso_detour {q q' : Q.Point} {r' : Fin Q.graph.arcs} (β : Q.Detour q' q) (γ' : Q.Track q (.inl r'))
    (γ'' : Q.Track q' (.inl r')) (hγ : β.trans γ' = γ'') {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) (hr : r' = arc r) (a b : G) (hb : elem φ β = b) (ha hba) :
    iso γ'' γ hr (b * a) hba = v.iso β γ' γ'' hγ b hb ≪≫
      (S.action.F b).mapIso (iso γ' γ hr a ha) ≪≫ (S.action.γ b a).app (u.colour γ)
  iso_detour' {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p p' : P.Point}
    {r : Fin P.graph.arcs} (β : P.Detour p' p) (γ : P.Track p (.inl r)) (γ'' : P.Track p' (.inl r))
    (hγ : β.trans γ = γ'') (hr : r' = arc r) (a b : G) (hb : elem φ β = b) (ha hab) :
    iso γ' γ hr (a * b) hab = iso γ' γ'' hr a ha ≪≫
      (S.action.F a).mapIso (u.iso β γ γ'' hγ b hb) ≪≫ (S.action.γ a b).app (u.colour γ)
  hom_comp {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons} (γ' : Q.Track q (.inr (coupon c)))
    (γ : P.Track p (.inr c)) (a : G) (ha : DiffersBy φ h g γ' γ a) :
    let E (top : Bool) : v.base γ' top ≅ (S.action.F a).obj (u.base γ top) :=
      tensorIso _ (RibbonGraph.length_of_eq_map (F.legs_eq c top)) fun i => signedIso _
        (iso _ _ (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top) i)) a
          (F.differsBy_leg ha top i))
        (by rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl)
    v.hom γ' ≫ (E true).hom = (E false).hom ≫ (S.action.F a).map (u.hom γ)

/-- A track of a marked point in a surface, given by its class off the graph. -/
abbrev TipTrack (P : GGraph X x) (p : P.Point) (a : Fin P.graph.arcs × Bool) : Type :=
  Path.Homotopic.Quotient p.1 (P.graph.copyPoint (.inl a.1) (RibbonGraph.endPlace a.2))

/-- The track of an arc given by a track of one of its ends. -/
def TipTrack.track {p : P.Point} {a : Fin P.graph.arcs × Bool} (τ : P.TipTrack p a) :
    P.Track p (.inl a.1) :=
  Path.Homotopic.Quotient.trans τ (.mk (P.graph.copyPath _ _ RibbonGraph.centre))

theorem TipTrack.trans_track {p q : P.Point} {a : Fin P.graph.arcs × Bool} (β : P.Detour q p)
    (γ : P.TipTrack p a) : β.trans γ.track = TipTrack.track (p := q) (β.trans γ) :=
  (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- The classes of paths off the graphs `P₀` and `P₁` are given by one path on the surface that is
glued along `f`. -/
def Carries {P₀ P₁ : GGraph X x} (f : P₀.bare.xBase₁.XHomeomorph P₁.bare.xBase₀)
    {w v : ↥P₀.graph.supportᶜ} {w' v' : ↥P₁.graph.supportᶜ} (γ₀ : Path.Homotopic.Quotient w v)
    (γ₁ : Path.Homotopic.Quotient w' v') : Prop :=
  ∃ (δ₀ : Path w v) (δ₁ : Path w' v'), .mk δ₀ = γ₀ ∧ .mk δ₁ = γ₁ ∧ ∀ s, ∃ m,
    P₀.space.incl₁ m = δ₀ s ∧ P₁.space.incl₀ (f.toDiffeomorph m) = δ₁ s

/-- The incoming surface without its marked points, in which the graph ends. -/
abbrev Surface₀ (P : GGraph X x) : Type :=
  {m : P.space.base₀.M // P.space.incl₀ m ∉ P.graph.support}

/-- The outgoing surface without its marked points, in which the graph ends. -/
abbrev Surface₁ (P : GGraph X x) : Type :=
  {m : P.space.base₁.M // P.space.incl₁ m ∉ P.graph.support}

/-- The maps in the homotopy class that restrict to `g₀` and `g₁` on the two surfaces. -/
def Extension (P : GGraph X x) (g₀ : C(P.Surface₀, X)) (g₁ : C(P.Surface₁, X)) : Type _ :=
  {g : P.mapClass.Rep // (∀ m : P.Surface₀, g.1.1 ⟨P.space.incl₀ m, m.2⟩ = g₀ m) ∧
    ∀ m : P.Surface₁, g.1.1 ⟨P.space.incl₁ m, m.2⟩ = g₁ m}

end GGraph

end FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT hiding tensorObj

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

variable (S φ) in
/-- A coloured `G`-graph with maps of the incoming and of the outgoing surface to `X`, off the
points where the graph ends, that are the restrictions of a map in the homotopy class. -/
structure ExactGraph extends ColouredXGraph S φ where
  /-- The map of the incoming surface. -/
  charMap₀ : C(toXGraph.Surface₀, X)
  /-- The map of the outgoing surface. -/
  charMap₁ : C(toXGraph.Surface₁, X)
  nonempty_extension : Nonempty (toXGraph.Extension charMap₀ charMap₁)

namespace ExactGraph

/-- The maps in the homotopy class that extend those of the surfaces. -/
abbrev Rep (P : ExactGraph S φ) : Type _ :=
  P.Extension P.charMap₀ P.charMap₁

variable (S φ) in
/-- An X-cobordism as a coloured graph without strata. -/
def ofXCobordism (W : XCobordism.{0} X x 2) : ExactGraph S φ where
  toColouredXGraph := .ofXCobordism S φ W
  charMap₀ := W.xBase₀.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  charMap₁ := W.xBase₁.charMap.comp ⟨Subtype.val, continuous_subtype_val⟩
  nonempty_extension := ⟨⟨_, rfl⟩, fun _ => rfl, fun _ => rfl⟩

variable {P₀ P₁ Q : ExactGraph S φ} {f : P₀.bare.xBase₁.XHomeomorph P₁.bare.xBase₀}

variable (P₀ P₁ Q f) in
/-- The coloured graph `Q` is composed of the coloured graphs `P₀` and `P₁`, glued along a
diffeomorphism `f` of the outgoing surface of `P₀` onto the incoming surface of `P₁` that preserves
the maps to `X` and the marked points with their framings.  At every marked point of the glued
surface a small coupon is inserted, whose colour is given by isomorphisms of the colours of the two
arcs that meet there. -/
structure Gluing extends toManifoldGluing : XCobordism.Gluing P₀.bare P₁.bare Q.bare f where
  charMap_eq : ∀ (m : P₀.Surface₁) (m' : P₁.Surface₀), f.toDiffeomorph m.1 = m'.1 →
    P₁.charMap₀ m' = P₀.charMap₁ m
  /-- The end of an arc at the image of a marked point. -/
  mark : P₀.graph.TipIn (range P₀.space.incl₁) ≃ P₁.graph.TipIn (range P₁.space.incl₀)
  mark_snd : ∀ a, (mark a).1.2 = !a.1.2
  framing_eq : ∀ a m, ∀ z ∈ Icc (-1 : ℝ) 1,
    P₀.space.incl₁ m = P₀.graph.arc a.1.1 (1 / 2, level a.1.2, z) →
      P₁.space.incl₀ (f.toDiffeomorph m) = P₁.graph.arc (mark a).1.1 (1 / 2, level (mark a).1.2, z)
  /-- The map in the class of `P₀`. -/
  g₀ : P₀.Rep
  /-- The map in the class of `P₁`. -/
  g₁ : P₁.Rep
  /-- The map in the class of `Q`. -/
  g : Q.Rep
  /-- The image of an arc of `P₀`. -/
  arc₀ : Fin P₀.graph.arcs → Fin Q.graph.arcs
  /-- The image of an arc of `P₁`. -/
  arc₁ : Fin P₁.graph.arcs → Fin Q.graph.arcs
  /-- The image of a coupon of `P₀`. -/
  coupon₀ : Fin P₀.graph.coupons → Fin Q.graph.coupons
  /-- The image of a coupon of `P₁`. -/
  coupon₁ : Fin P₁.graph.coupons → Fin Q.graph.coupons
  /-- The coupon inserted at a marked point. -/
  join : P₀.graph.TipIn (range P₀.space.incl₁) → Fin Q.graph.coupons
  isPart₀ : GGraph.IsPart g₀.1 g.1 j₀ arc₀ coupon₀
  isPart₁ : GGraph.IsPart g₁.1 g.1 j₁ arc₁ coupon₁
  bijective_arc : Function.Bijective (Sum.elim arc₀ arc₁)
  bijective_coupon : Function.Bijective (Sum.elim (Sum.elim coupon₀ coupon₁) join)
  legs_join₀ : ∀ a, Q.graph.legs (join a) false = [(arc₀ a.1.1, a.1.2)]
  legs_join₁ : ∀ a, Q.graph.legs (join a) true = [(arc₁ (mark a).1.1, (mark a).1.2)]
  join_mem₀ : ∀ a, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ z ∈ Icc (-1 : ℝ) 1,
    Q.graph.coupon (join a) (1 / 2, t, z) ∈
      j₀ '' (P₀.graph.arc a.1.1 '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z}))
  join_mem₁ : ∀ a, ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    Q.graph.coupon (join a) (1 / 2, t, z) ∈
      j₁ '' (P₁.graph.arc (mark a).1.1 '' ({1 / 2} ×ˢ Icc 0 1 ×ˢ {z}))
  points_eq : ∃ p ⊆ j₀ '' (P₀.space.incl₁ '' P₀.space.base₁.basepoints),
    Q.points = j₀ '' P₀.points ∪ j₁ '' P₁.points ∪ p
  /-- The isomorphism of the colours of a marked point. -/
  markIso (a) {p₀ : P₀.Point} {p₁ : P₁.Point} (γ₀ : P₀.TipTrack p₀ a.1)
    (γ₁ : P₁.TipTrack p₁ (mark a).1) (h : GGraph.Carries f γ₀ γ₁) :
    P₀.colouring.colour γ₀.track ≅ P₁.colouring.colour γ₁.track
  markIso_natural (a) {p₀ q₀ : P₀.Point} {p₁ q₁ : P₁.Point} (γ₀ : P₀.TipTrack p₀ a.1)
    (γ₁ : P₁.TipTrack p₁ (mark a).1) (hγ : GGraph.Carries f γ₀ γ₁) (β₀ : P₀.Detour q₀ p₀)
    (β₁ : P₁.Detour q₁ p₁) (hβ : GGraph.Carries f β₀ β₁)
    (hβγ : GGraph.Carries f (β₀.trans γ₀) (β₁.trans γ₁)) (b : G) (hb₀ : GGraph.elem φ β₀ = b)
    (hb₁ : GGraph.elem φ β₁ = b) :
    markIso a (p₀ := q₀) (p₁ := q₁) (β₀.trans γ₀) (β₁.trans γ₁) hβγ ≪≫
        P₁.colouring.iso β₁ γ₁.track _ (γ₁.trans_track β₁) b hb₁ =
      P₀.colouring.iso β₀ γ₀.track _ (γ₀.trans_track β₀) b hb₀ ≪≫
        (S.action.F b).mapIso (markIso a γ₀ γ₁ hγ)
  colouringIso₀ : isPart₀.ColouringIso P₀.colouring Q.colouring
  colouringIso₁ : isPart₁.ColouringIso P₁.colouring Q.colouring
  hom_join {a} {q : Q.Point} (γ : Q.Track q (.inr (join a))) {p₀ : P₀.Point} {p₁ : P₁.Point}
    {γ₀ : P₀.TipTrack p₀ a.1} {γ₁ : P₁.TipTrack p₁ (mark a).1} (h : GGraph.Carries f γ₀ γ₁) {b : G}
    (h₀ : ∀ i, GGraph.DiffersBy φ g.1 g₀.1 (GGraph.leg γ false i) γ₀.track b)
    (h₁ : ∀ i, GGraph.DiffersBy φ g.1 g₁.1 (GGraph.leg γ true i) γ₁.track b) :
    let E : Q.colouring.base γ false ≅ Q.colouring.base γ true :=
      tensorIso (𝟭 C) (by rw [legs_join₀, legs_join₁]; rfl) fun i => signedIso (𝟭 C)
        (colouringIso₀.iso (GGraph.leg γ false i) γ₀.track (by simp [legs_join₀]) b (h₀ i) ≪≫
          (S.action.F b).mapIso (markIso a γ₀ γ₁ h) ≪≫
            (colouringIso₁.iso (GGraph.leg γ true _) γ₁.track (by simp [legs_join₁]) b (h₁ _)).symm)
        (by simp [legs_join₀, legs_join₁, mark_snd])
    Q.colouring.hom γ = E.hom

/-- The coloured graph `Q` is the disjoint union of the coloured graphs `P₀` and `P₁`. -/
structure DisjointUnion (P₀ P₁ Q : ExactGraph S φ) extends
    toManifoldUnion : XCobordism.DisjointUnion P₀.bare P₁.bare Q.bare where
  /-- The map in the class of `P₀`. -/
  g₀ : P₀.Rep
  /-- The map in the class of `P₁`. -/
  g₁ : P₁.Rep
  /-- The map in the class of `Q`. -/
  g : Q.Rep
  /-- The image of an arc of `P₀`. -/
  arc₀ : Fin P₀.graph.arcs → Fin Q.graph.arcs
  /-- The image of an arc of `P₁`. -/
  arc₁ : Fin P₁.graph.arcs → Fin Q.graph.arcs
  /-- The image of a coupon of `P₀`. -/
  coupon₀ : Fin P₀.graph.coupons → Fin Q.graph.coupons
  /-- The image of a coupon of `P₁`. -/
  coupon₁ : Fin P₁.graph.coupons → Fin Q.graph.coupons
  isPart₀ : GGraph.IsPart g₀.1 g.1 i arc₀ coupon₀
  isPart₁ : GGraph.IsPart g₁.1 g.1 j arc₁ coupon₁
  bijective_arc : Function.Bijective (Sum.elim arc₀ arc₁)
  bijective_coupon : Function.Bijective (Sum.elim coupon₀ coupon₁)
  points_eq : Q.points = i '' P₀.points ∪ j '' P₁.points
  colouringIso₀ : isPart₀.ColouringIso P₀.colouring Q.colouring
  colouringIso₁ : isPart₁.ColouringIso P₁.colouring Q.colouring

end ExactGraph

end FurtherTheorems.GraphHQFT
