/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Portion

/-!
# Composed upright graphs

An upright graph is composed of two if its manifold is glued from theirs and it consists of their
coupons, of their arcs, which may be shortened, and of coupons with one input and one output where
their arcs go on in one another.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.IsComposed`: composed upright graphs.
* `FurtherTheorems.GraphHQFT.UprightCobordism.Composition`: the same between marked surfaces.
* `FurtherTheorems.GraphHQFT.UprightBordism.Composition`: coloured upright graphs between coloured
  surfaces.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box portPlace)

namespace UprightGraph.Portion

variable {V V' W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Γ' : UprightGraph V'}
  {Υ : UprightGraph W}

/-- **What is missing of the arcs of a portion** of `Υ` is on coupons of `Υ` that are not in `K`,
with one input and one output, in the middle thirds of these coupons. -/
def IsOn (F : Γ.Portion Υ) (K : Set Υ.Coupon) : Prop :=
  ∀ r, ∀ p ∈ box, (∃ t ∈ Icc (0 : ℝ) 1, F.map (Γ.arc r p) = Υ.arc (F.arc r) (p.1, t, p.2.2)) ∨
    ∃ c ∉ K, ∃ t ∈ Icc (0 : ℝ) 1, F.map (Γ.arc r p) = Υ.coupon c (portPlace 1 0 p.1, t, p.2.2)

/-- **An upright graph is composed of two.**  The manifolds of both make up the whole manifold and
meet in parts of their boundaries.  The arcs are those of both graphs, shortened, and the coupons
are those of both and others with one input and one output, the joins.  What is missing of the arcs
is on the joins. -/
structure IsComposed (F : Γ.Portion Υ) (F' : Γ'.Portion Υ) : Prop where
  range_union : range F.map ∪ range F'.map = univ
  mem_boundary : ∀ v v', F.map v = F'.map v' → v ∈ (𝓡∂ (2 + 1)).boundary V.W ∧
    v' ∈ (𝓡∂ (2 + 1)).boundary V'.W ∧ F.map v ∉ (𝓡∂ (2 + 1)).boundary W.W
  bijective_arc : Bijective (Sum.elim F.arc F'.arc)
  injective_coupon : Injective (Sum.elim F.coupon F'.coupon)
  size_join : ∀ c ∉ range (Sum.elim F.coupon F'.coupon), Υ.size c = 1
  isOn : F.IsOn (range (Sum.elim F.coupon F'.coupon))
  isOn' : F'.IsOn (range (Sum.elim F.coupon F'.coupon))

end UprightGraph.Portion

section Through

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} {X : Type v'} [TopologicalSpace X] {x : X}
  {g : C(↥Γ.supportᶜ, X)} {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))}
  {U : Γ.Arc → C} {c : Γ.Coupon}
  {τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))}

/-- The isomorphism of the bases of a coupon through which its arcs go on in one another. -/
def UprightGraph.throughIso
    (f : ∀ i, (S.action.F (elem φ (a := ⟨c, i⟩) τ (ρ (Γ.leg false ⟨c, i⟩)))).obj
        (U (Γ.leg false ⟨c, i⟩)) ≅
      (S.action.F (elem φ (a := ⟨c, i⟩) τ (ρ (Γ.leg true ⟨c, i⟩)))).obj (U (Γ.leg true ⟨c, i⟩))) :
    base φ S ρ U τ false ≅ base φ S ρ U τ true :=
  FurtherTheory.GraphHQFT.tensorIso (𝟭 C) rfl f

end Through

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N L : LabelledSurface S φ}

/-- **An upright graph between marked surfaces is composed of two** along the surface `N`. -/
structure UprightCobordism.Composition (P₀ : UprightCobordism M N) (P₁ : UprightCobordism N L)
    (P : UprightCobordism M L) where
  /-- The first graph in the composed one. -/
  left : P₀.graph.Portion P.graph
  /-- The second graph in the composed one. -/
  right : P₁.graph.Portion P.graph
  isComposed : left.IsComposed right
  left_inl : ∀ m, left.map (P₀.place (.inl m)) = P.place (.inl m)
  right_inr : ∀ l, right.map (P₁.place (.inr l)) = P.place (.inr l)
  left_inr : ∀ n, left.map (P₀.place (.inr n)) = right.map (P₁.place (.inl n))
  map_left : UprightGraph.Refinement.Agree left.map P.map P₀.map
  map_right : UprightGraph.Refinement.Agree right.map P.map P₁.map

/-- **A coloured upright graph between coloured surfaces is composed of two** along the surface `N`.
The isomorphisms of the colours agree with those at the marked points, and from a join both arcs are
seen as the marked point of `N` where they meet: its morphism is the isomorphism through the colour
of this point. -/
structure UprightBordism.Composition (P₀ : UprightBordism M N) (P₁ : UprightBordism N L)
    (P : UprightBordism M L) extends UprightCobordism.Composition P₀.toUprightCobordism
      P₁.toUprightCobordism P.toUprightCobordism where
  /-- The colouring of the first graph. -/
  isoLeft : left.ColouringIso map_left P.colouring P₀.colouring
  /-- The colouring of the second graph. -/
  isoRight : right.ColouringIso map_right P.colouring P₁.colouring
  colour_inl : ∀ a (hr : left.arc (P₀.arcAt (.inl a)) = P.arcAt (.inl a)) h,
    S.action.compIso h (P.colourIso (.inl a)) (left.arcIso map_left isoLeft.iso hr) =
      P₀.colourIso (.inl a)
  colour_inr : ∀ a (hr : right.arc (P₁.arcAt (.inr a)) = P.arcAt (.inr a)) h,
    S.action.compIso h (P.colourIso (.inr a)) (right.arcIso map_right isoRight.iso hr) =
      P₁.colourIso (.inr a)
  /-- The join at a marked point of `N`. -/
  join : Fin N.marks → P.graph.Coupon
  range_join : range join = (range (Sum.elim left.coupon right.coupon))ᶜ
  exists_hom_eq : ∀ a, ∃ (g : G) (E : ∀ top i, (S.action.F (UprightGraph.elem φ (a := ⟨join a, i⟩)
      (P.colouring.couponTrack (join a)) (P.colouring.track (P.graph.leg top ⟨join a, i⟩)))).obj
        (P.colouring.colour (P.graph.leg top ⟨join a, i⟩)) ≅ (S.action.F g).obj (N.colour a)),
    (∀ i, ∃ (hr : left.arc (P₀.arcAt (.inr a)) = P.graph.leg (!N.sign a) ⟨join a, i⟩) (h : _),
      S.action.compIso h (E (!N.sign a) i) (P₀.colourIso (.inr a)) =
        S.action.compIso rfl (Iso.refl _) (left.arcIso map_left isoLeft.iso hr)) ∧
    (∀ i, ∃ (hr : right.arc (P₁.arcAt (.inl a)) = P.graph.leg (N.sign a) ⟨join a, i⟩) (h : _),
      S.action.compIso h (E (N.sign a) i) (P₁.colourIso (.inl a)) =
        S.action.compIso rfl (Iso.refl _) (right.arcIso map_right isoRight.iso hr)) ∧
    P.colouring.hom (join a) = (UprightGraph.throughIso fun i => E false i ≪≫ (E true i).symm).hom

end FurtherTheorems.GraphHQFT

end
