/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalCycle
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Elements

/-!
# Embeddings of upright graphs

An upright graph is embedded into a larger one, whose arcs may go on where those of the first one
end on the boundary.  The tracks of the arcs and coupons in both graphs differ by elements of the
group.  A colouring is that of the larger graph if its colours are isomorphic over these elements.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding`: embeddings.
* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.IsGlued`: the larger graph is glued from two.
* `FurtherTheorems.GraphHQFT.UprightGraph.Embedding.ColouringIso`: a colouring is that of the larger
  graph.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB AlgebraicTopology
open FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V V' W : HQFT.Cobordism.{0} 2}

/-- **An embedding of an upright graph** into a larger one: an embedding of the manifolds that
preserves orientation, which is read in local homology.  Coupons go to coupons and arcs into arcs,
on the same lines, and an end on the boundary goes to an end if the larger arc ends there, too. -/
structure Embedding (Γ : UprightGraph V) (Υ : UprightGraph W) where
  /-- The embedding of the manifolds. -/
  map : C(V.W, W.W)
  injective_map : Injective map
  isLocalCycleAt : ∀ v, (𝓡∂ (2 + 1)).IsInteriorPoint v → ∀ c : singularChain V.W 3,
    Manifold.IsLocalCycleAt V.orientation.toOrientation c v →
      Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 map c) (map v)
  /-- The coupon in the larger graph. -/
  coupon : Γ.Coupon → Υ.Coupon
  size_eq : ∀ c, Γ.size c = Υ.size (coupon c)
  /-- The arc of the larger graph that contains an arc. -/
  arc : Γ.Arc → Υ.Arc
  leg_eq : ∀ top c i, Υ.leg top ⟨coupon c, i.cast (size_eq c)⟩ = arc (Γ.leg top ⟨c, i⟩)
  map_coupon : ∀ c, ∀ p ∈ box, map (Γ.coupon c p) = Υ.coupon (coupon c) p
  exists_map_arc : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1,
    map (Γ.arc r p) = Υ.arc (arc r) (p.1, t, p.2.2)
  map_end : ∀ r e, arc r ∉ range (Υ.leg !e) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
    map (Γ.arc r (s, level e, z)) = Υ.arc (arc r) (s, level e, z)

namespace Embedding

section Two

variable {Γ : UprightGraph V} {Γ' : UprightGraph V'} {Υ : UprightGraph W} (F : Γ.Embedding Υ)
  (F' : Γ'.Embedding Υ)

/-- **Where the one graph ends in the other**: an end on the boundary of an arc that goes on there
is also an end of an arc of the other graph. -/
def GoesOn : Prop :=
  ∀ r e, r ∉ range (Γ.leg !e) → F.arc r ∈ range (Υ.leg !e) → ∃ r' ∉ range (Γ'.leg e),
    F'.arc r' = F.arc r ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      F'.map (Γ'.arc r' (s, level !e, z)) = F.map (Γ.arc r (s, level e, z))

/-- **An upright graph glued from two**: together they have all coupons, their manifolds make up the
whole manifold and meet in parts of their boundaries that are inside, and their arcs go on in one
another. -/
structure IsGlued : Prop where
  bijective_coupon : Bijective (Sum.elim F.coupon F'.coupon)
  range_union : range F.map ∪ range F'.map = univ
  mem_boundary : ∀ v v', F.map v = F'.map v' → v ∈ (𝓡∂ (2 + 1)).boundary V.W ∧
    v' ∈ (𝓡∂ (2 + 1)).boundary V'.W ∧ F.map v ∉ (𝓡∂ (2 + 1)).boundary W.W
  goesOn : F.GoesOn F'
  goesOn' : F'.GoesOn F

variable {F F'}

theorem IsGlued.symm (h : F.IsGlued F') : F'.IsGlued F where
  bijective_coupon := by
    have := h.bijective_coupon.comp (Equiv.sumComm _ _).bijective
    rwa [show Sum.elim F.coupon F'.coupon ∘ Equiv.sumComm _ _ = Sum.elim F'.coupon F.coupon from
      funext fun c => by cases c <;> rfl] at this
  range_union := (union_comm _ _).trans h.range_union
  mem_boundary v v' e := by
    obtain ⟨h₁, h₂, h₃⟩ := h.mem_boundary v' v e.symm
    exact ⟨h₂, h₁, e.symm ▸ h₃⟩
  goesOn := h.goesOn'
  goesOn' := h.goesOn

end Two

variable {Γ : UprightGraph V} {Υ : UprightGraph W} (F : Γ.Embedding Υ)

theorem exists_height (r : Γ.Arc) : ∃ θ : C(I, I), ∀ t,
    F.map (Γ.front r t) = Υ.front (F.arc r) (θ t) :=
  exists_continuous_height (Υ.continuousOn_arc _) (Υ.isThick_arc _).injOn_box
    (fun _ => by norm_num) (fun _ => by norm_num)
    (F.map.continuous.comp (continuous_subtype_val.comp (Γ.front r).continuous))
    fun t => F.exists_map_arc r (1 / 2, t, 1) ⟨by norm_num, t.2, by norm_num⟩

/-- The place of a point of the parallel copy of an arc on that of the larger arc. -/
def height (r : Γ.Arc) : C(I, I) :=
  (F.exists_height r).choose

theorem front_eq (r : Γ.Arc) (t : I) : F.map (Γ.front r t) = Υ.front (F.arc r) (F.height r t) :=
  (F.exists_height r).choose_spec t

theorem couponFront_eq (c : Γ.Coupon) (p : I × I) :
    F.map (Γ.couponFront c p) = Υ.couponFront (F.coupon c) p :=
  F.map_coupon c _ ⟨p.1.2, p.2.2, by norm_num⟩

theorem port_eq (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    Υ.port ⟨F.coupon c, i⟩ = Γ.port ⟨c, i.cast (F.size_eq c).symm⟩ :=
  Subtype.ext (by simp [port, F.size_eq])

theorem arc_leg (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    F.arc (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) = Υ.leg top ⟨F.coupon c, i⟩ :=
  (F.leg_eq top c (i.cast (F.size_eq c).symm)).symm

/-- The end of an arc at a coupon is kept. -/
theorem height_leg (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    F.height (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) (unitLevel !top) = unitLevel !top := by
  have h := F.front_eq (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) (unitLevel !top)
  have h' : Υ.couponFront (F.coupon c) _ = _ := Υ.couponFront_port top ⟨F.coupon c, i⟩
  rw [← Γ.couponFront_port, F.couponFront_eq, ← F.port_eq, h', F.arc_leg] at h
  have := (Υ.isThick_arc _).injOn_box ⟨by norm_num, (F.height _ _).2, by norm_num⟩
    ⟨by norm_num, (unitLevel !top).2, by norm_num⟩ h.symm
  exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this)

variable {X : Type v'} [TopologicalSpace X] {x : X} {h : C(↥Υ.supportᶜ, X)}
  {g : C(↥Γ.supportᶜ, X)} (hg : Refinement.Agree F.map h g)

section Classes

variable {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r')

include hg hr in
theorem map_front_eq (t : I) : h (Υ.front r' (F.height r t)) = g (Γ.front r t) := by
  subst hr
  exact hg _ _ (F.front_eq r t).symm

/-- The class of paths, along the parallel copy, from the start of the larger arc to that of the arc
in it. -/
def arcClass : Path.Homotopic.Quotient (h (Υ.front r' 1)) (g (Γ.front r 1)) :=
  along (h.comp (Υ.front r')) (s := 1) (t := F.height r 1) rfl (F.map_front_eq hg hr 1)

include hg in
theorem map_couponFront_eq (c : Γ.Coupon) (p : I × I) :
    h (Υ.couponFront (F.coupon c) p) = g (Γ.couponFront c p) :=
  hg _ _ (F.couponFront_eq c p).symm

/-- The class of constant paths at the middle of the copy of a coupon. -/
def couponClass (c : Γ.Coupon) :
    Path.Homotopic.Quotient (h (Υ.couponFront (F.coupon c) (unitHalf, unitHalf)))
      (g (Γ.couponFront c (unitHalf, unitHalf))) :=
  along (h.comp (Υ.couponFront (F.coupon c))) (s := (unitHalf, unitHalf))
    (t := (unitHalf, unitHalf)) rfl (F.map_couponFront_eq hg c _)

theorem legClass_trans_arcClass (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    (Υ.legClass h top ⟨F.coupon c, i⟩).trans (F.arcClass hg (F.arc_leg top c i)) =
      (F.couponClass hg c).trans (Γ.legClass g top ⟨c, i.cast (F.size_eq c).symm⟩) := by
  have h₁ := along_comp (κ := h.comp (Υ.couponFront (F.coupon c)))
    (κ' := g.comp (Γ.couponFront c)) (.id _) (fun p => (F.map_couponFront_eq hg c p).symm)
    (s := (unitHalf, unitHalf)) (t := (Γ.port ⟨c, i.cast (F.size_eq c).symm⟩, unitLevel top)) rfl
    (congrArg g (Γ.couponFront_port top ⟨c, i.cast (F.size_eq c).symm⟩))
  have h₂ := along_comp (κ := h.comp (Υ.front (Υ.leg top ⟨F.coupon c, i⟩)))
    (κ' := g.comp (Γ.front (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩))) (F.height _)
    (fun t => (F.map_front_eq hg (F.arc_leg top c i) t).symm) (s := unitLevel !top) (t := 1)
    rfl rfl
  rw [legClass, Path.Homotopic.Quotient.trans_assoc, arcClass, along_trans, legClass, h₁, h₂,
    along_congr (F.height_leg top c i) rfl, ← Path.Homotopic.Quotient.trans_assoc, couponClass]
  refine Eq.trans ?_ (congrArg (fun q => Path.Homotopic.Quotient.trans q _)
    (along_trans (κ := h.comp (Υ.couponFront (F.coupon c))) (t := (unitHalf, unitHalf)) _ _ _).symm)
  exact along_trans_congr (h.comp (Υ.couponFront (F.coupon c))) (h.comp (Υ.front _))
    (congrArg (·, unitLevel top) (F.port_eq c i)) _ _ _ _ _ _

end Classes

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element by which a track of the larger arc differs from a track of the arc in it. -/
def arcElem {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r')
    (ρ' : Path.Homotopic.Quotient x (h (Υ.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) : G :=
  between φ ρ' (F.arcClass hg hr) ρ

/-- The element by which the tracks of a coupon in both graphs differ. -/
def couponElem {c : Γ.Coupon}
    (τ' : Path.Homotopic.Quotient x (h (Υ.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) : G :=
  between φ τ' (F.couponClass hg c) τ

/-- The elements at a coupon. -/
theorem elem_mul_arcElem (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c)))
    (τ' : Path.Homotopic.Quotient x (h (Υ.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf))))
    (ρ' : Path.Homotopic.Quotient x (h (Υ.front (Υ.leg top ⟨F.coupon c, i⟩) 1)))
    (ρ : Path.Homotopic.Quotient x
      (g (Γ.front (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) 1))) :
    elem φ (a := ⟨F.coupon c, i⟩) τ' ρ' * F.arcElem hg φ (F.arc_leg top c i) ρ' ρ =
      F.couponElem hg φ τ' τ * elem φ (a := ⟨c, i.cast (F.size_eq c).symm⟩) τ ρ := by
  rw [elem, arcElem, between_mul, couponElem, elem, between_mul, F.legClass_trans_arcClass]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ}

section Data

variable {ρ' : ∀ r, Path.Homotopic.Quotient x (h (Υ.front r 1))}
  {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))} {U' : Υ.Arc → C} {U : Γ.Arc → C}
  (κ : ∀ r, U' (F.arc r) ≅ (S.action.F (F.arcElem hg φ rfl (ρ' (F.arc r)) (ρ r))).obj (U r))

/-- The isomorphism of the colours for any name of the larger arc. -/
def arcIso {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r') :
    U' r' ≅ (S.action.F (F.arcElem hg φ hr (ρ' r') (ρ r))).obj (U r) := by
  subst hr
  exact κ r

variable {τ' : ∀ c, Path.Homotopic.Quotient x (h (Υ.couponFront c (unitHalf, unitHalf)))}
  {τ : ∀ c, Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))}

/-- The isomorphism of the objects of a base of a coupon. -/
def baseIso (c : Γ.Coupon) (top : Bool) : base φ S ρ' U' (τ' (F.coupon c)) top ≅
    (S.action.F (F.couponElem hg φ (τ' (F.coupon c)) (τ c))).obj (base φ S ρ U (τ c) top) :=
  tensorIso _ (F.size_eq c).symm fun i => S.action.moveIso
    (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm (F.arcIso hg κ (F.arc_leg top c i))

end Data

/-- The colouring `u` of an embedded graph **is** that of the larger graph, `v`: the colours of the
arcs are isomorphic over the elements by which the tracks differ, and these isomorphisms carry the
morphism of a coupon to that of the same coupon. -/
structure ColouringIso (v : Υ.Colouring φ h S) (u : Γ.Colouring φ g S) where
  /-- The isomorphism of the colours. -/
  iso : ∀ r, v.colour (F.arc r) ≅
    (S.action.F (F.arcElem hg φ rfl (v.track (F.arc r)) (u.track r))).obj (u.colour r)
  hom_comp : ∀ c, v.hom (F.coupon c) ≫ (F.baseIso hg iso c true).hom =
    (F.baseIso hg iso (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c)

end Embedding

end FurtherTheorems.GraphHQFT.UprightGraph

end
