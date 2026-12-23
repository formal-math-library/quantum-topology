/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Elements

/-!
# Upright graphs with shortened arcs in larger ones

An upright graph is carried into a larger one, where its arcs may be shorter.  The middles of the
arcs are kept, and so are their halves next to coupons.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion`: upright graphs with shortened arcs in larger ones.
* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.ColouringIso`: a colouring is that of the larger
  graph.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W : HQFT.Cobordism.{0} 2}

/-- **The upright graph `Γ` in the larger one `Υ`**, with shortened arcs: a smooth embedding of the
manifolds that preserves the orientation and carries coupons to coupons.  The arcs of `Υ` run on
those of `Γ`, on the same lines, have the same middles, and the two halves of an arc are on the two
halves. -/
structure Portion (Γ : UprightGraph V) (Υ : UprightGraph W) where
  /-- The embedding of the manifolds. -/
  map : C(V.W, W.W)
  contMDiff_map : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ map
  injective_map : Injective map
  isPreserving : V.orientation.IsPreserving W.orientation map
  /-- The coupon in the larger graph. -/
  coupon : Γ.Coupon → Υ.Coupon
  size_eq : ∀ c, Γ.size c = Υ.size (coupon c)
  map_coupon : ∀ c, ∀ p ∈ box, map (Γ.coupon c p) = Υ.coupon (coupon c) p
  /-- The shortened arc. -/
  arc : Γ.Arc → Υ.Arc
  leg_eq : ∀ top c i, Υ.leg top ⟨coupon c, i.cast (size_eq c)⟩ = arc (Γ.leg top ⟨c, i⟩)
  exists_arc_eq : ∀ r, ∀ p ∈ box, ∃ t ∈ Icc (0 : ℝ) 1, cmp t (1 / 2) = cmp p.2.1 (1 / 2) ∧
    Υ.arc (arc r) p = map (Γ.arc r (p.1, t, p.2.2))

namespace Portion

variable {Γ : UprightGraph V} {Υ : UprightGraph W} (F : Γ.Portion Υ)

theorem injOn_comp_arc (r : Γ.Arc) : InjOn (F.map ∘ Γ.arc r) box :=
  F.injective_map.injOn.comp (Γ.isThick_arc r).injOn_box (mapsTo_univ _ _)

theorem exists_height (r : Γ.Arc) : ∃ θ : C(I, I), ∀ t,
    (Υ.front (F.arc r) t : W.W) = F.map (Γ.front r (θ t)) :=
  exists_continuous_height (F.map.continuous.comp_continuousOn (Γ.continuousOn_arc r))
    (F.injOn_comp_arc r) (fun _ => by norm_num) (fun _ => by norm_num)
    (continuous_subtype_val.comp (Υ.front (F.arc r)).continuous) fun t => by
      obtain ⟨t', ht', -, h⟩ := F.exists_arc_eq r (1 / 2, t, 1) ⟨by norm_num, t.2, by norm_num⟩
      exact ⟨t', ht', h⟩

/-- The place of a point of the parallel copy of a shortened arc on that of the arc. -/
def height (r : Γ.Arc) : C(I, I) :=
  (F.exists_height r).choose

theorem front_eq (r : Γ.Arc) (t : I) :
    (Υ.front (F.arc r) t : W.W) = F.map (Γ.front r (F.height r t)) :=
  (F.exists_height r).choose_spec t

/-- There is only one such place. -/
theorem eq_height {r : Γ.Arc} {s t : I} (h : (Υ.front (F.arc r) t : W.W) = F.map (Γ.front r s)) :
    F.height r t = s :=
  Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (F.injOn_comp_arc _
    ⟨by norm_num, (F.height r t).2, by norm_num⟩ ⟨by norm_num, s.2, by norm_num⟩
      ((F.front_eq r t).symm.trans h)))

/-- The middle of an arc is kept. -/
theorem height_half (r : Γ.Arc) : F.height r unitHalf = unitHalf := by
  obtain ⟨t, ht, hc, h⟩ := F.exists_arc_eq r (1 / 2, 1 / 2, 1)
    ⟨by norm_num, by norm_num, by norm_num⟩
  obtain rfl : t = 1 / 2 := (cmp_eq_eq_iff _ _).1 (hc.trans (cmp_self_eq_eq _))
  exact F.eq_height h

theorem couponFront_eq (c : Γ.Coupon) (p : I × I) :
    (Υ.couponFront (F.coupon c) p : W.W) = F.map (Γ.couponFront c p) :=
  (F.map_coupon c _ ⟨p.1.2, p.2.2, by norm_num⟩).symm

theorem port_eq (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    Υ.port ⟨F.coupon c, i⟩ = Γ.port ⟨c, i.cast (F.size_eq c).symm⟩ :=
  Subtype.ext (by simp [port, F.size_eq])

theorem arc_leg (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    F.arc (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) = Υ.leg top ⟨F.coupon c, i⟩ :=
  (F.leg_eq top c (i.cast (F.size_eq c).symm)).symm

/-- The end of an arc at a coupon is kept. -/
theorem height_leg (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    F.height (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩) (unitLevel !top) = unitLevel !top := by
  refine F.eq_height ?_
  have h := congrArg Subtype.val (Υ.couponFront_port top ⟨F.coupon c, i⟩)
  rw [F.arc_leg, ← h, F.couponFront_eq, F.port_eq]
  exact congrArg (fun v => F.map v.1)
    (Γ.couponFront_port top ⟨c, i.cast (F.size_eq c).symm⟩)

variable {X : Type v'} [TopologicalSpace X] {x : X} {h : C(↥Υ.supportᶜ, X)}
  {g : C(↥Γ.supportᶜ, X)} (hg : Refinement.Agree F.map h g)

section Classes

variable {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r')

include hg hr in
theorem map_front_eq (t : I) : g (Γ.front r (F.height r t)) = h (Υ.front r' t) := by
  subst hr
  exact (hg _ _ (F.front_eq r t)).symm

/-- The class of paths, along the parallel copy, from the start of the shortened arc to that of the
arc. -/
def arcClass : Path.Homotopic.Quotient (h (Υ.front r' 1)) (g (Γ.front r 1)) :=
  along (g.comp (Γ.front r)) (s := F.height r 1) (t := 1) (F.map_front_eq hg hr 1) rfl

include hg hr in
theorem map_middle_eq : h (Υ.front r' unitHalf) = g (Γ.front r unitHalf) := by
  rw [← F.map_front_eq hg hr, height_half]

/-- It is the class of the paths that lead along both parallel copies through the common middle. -/
theorem arcClass_eq : F.arcClass hg hr =
    (along (h.comp (Υ.front r')) (s := 1) (t := unitHalf) rfl (F.map_middle_eq hg hr)).trans
      (along (g.comp (Γ.front r)) (s := unitHalf) (t := 1) rfl rfl) := by
  have h₁ := along_comp (κ := g.comp (Γ.front r)) (κ' := h.comp (Υ.front r')) (F.height r)
    (fun t => (F.map_front_eq hg hr t).symm) (s := 1) (t := unitHalf) rfl (F.map_middle_eq hg hr)
  rw [h₁, arcClass, ← along_trans (t := unitHalf) (κ := g.comp (Γ.front r)) _ rfl rfl]
  exact congrArg (fun q => Path.Homotopic.Quotient.trans q _)
    (along_congr rfl (F.height_half r).symm _ _)

include hg in
theorem map_couponFront_eq (c : Γ.Coupon) (p : I × I) :
    g (Γ.couponFront c p) = h (Υ.couponFront (F.coupon c) p) :=
  (hg _ _ (F.couponFront_eq c p)).symm

/-- The class of constant paths at the middle of the copy of a coupon. -/
def couponClass (c : Γ.Coupon) :
    Path.Homotopic.Quotient (h (Υ.couponFront (F.coupon c) (unitHalf, unitHalf)))
      (g (Γ.couponFront c (unitHalf, unitHalf))) :=
  along (g.comp (Γ.couponFront c)) (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf))
    (F.map_couponFront_eq hg c _) rfl

theorem legClass_trans_arcClass (top : Bool) (c : Γ.Coupon) (i : Fin (Υ.size (F.coupon c))) :
    (Υ.legClass h top ⟨F.coupon c, i⟩).trans (F.arcClass hg (F.arc_leg top c i)) =
      (F.couponClass hg c).trans (Γ.legClass g top ⟨c, i.cast (F.size_eq c).symm⟩) := by
  have h₁ := along_comp (κ := g.comp (Γ.couponFront c))
    (κ' := h.comp (Υ.couponFront (F.coupon c))) (.id _)
    (fun p => (F.map_couponFront_eq hg c p).symm) (s := (unitHalf, unitHalf))
    (t := (Υ.port ⟨F.coupon c, i⟩, unitLevel top)) rfl
    (congrArg h (Υ.couponFront_port top ⟨F.coupon c, i⟩))
  have h₂ := along_comp (κ := g.comp (Γ.front (Γ.leg top ⟨c, i.cast (F.size_eq c).symm⟩)))
    (κ' := h.comp (Υ.front (Υ.leg top ⟨F.coupon c, i⟩))) (F.height _)
    (fun t => (F.map_front_eq hg (F.arc_leg top c i) t).symm) (s := unitLevel !top) (t := 1)
    rfl rfl
  rw [legClass, h₁, h₂, Path.Homotopic.Quotient.trans_assoc, arcClass, along_trans,
    along_congr (F.height_leg top c i) rfl, legClass, ← Path.Homotopic.Quotient.trans_assoc,
    couponClass]
  refine Eq.trans ?_ (congrArg (fun q => Path.Homotopic.Quotient.trans q _)
    (along_trans (κ := g.comp (Γ.couponFront c)) (t := (unitHalf, unitHalf)) _ _ _).symm)
  exact along_trans_congr (g.comp (Γ.couponFront c)) (g.comp (Γ.front _))
    (congrArg (·, unitLevel top) (F.port_eq c i)) _ _ _ _ _ _

end Classes

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element by which a track of the shortened arc differs from a track of the arc. -/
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

/-- The isomorphism of the colours for any name of the shortened arc. -/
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

/-- The colouring `u` of a graph in a larger one **is** that of the larger graph, `v`: the colours
of the arcs are isomorphic over the elements by which the tracks differ, and these isomorphisms
carry the morphism of a coupon to that of the same coupon. -/
structure ColouringIso (v : Υ.Colouring φ h S) (u : Γ.Colouring φ g S) where
  /-- The isomorphism of the colours. -/
  iso : ∀ r, v.colour (F.arc r) ≅
    (S.action.F (F.arcElem hg φ rfl (v.track (F.arc r)) (u.track r))).obj (u.colour r)
  hom_comp : ∀ c, v.hom (F.coupon c) ≫ (F.baseIso hg iso c true).hom =
    (F.baseIso hg iso (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c)

end Portion

end FurtherTheorems.GraphHQFT.UprightGraph

end
