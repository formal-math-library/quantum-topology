/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bisection
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.LabelledColouring

/-!
# Colours of an embedded portion

The arcs of a portion of an upright graph and those of this graph have common beads, and the portion
with beads is embedded in a graph that is refined by the larger graph with beads.  Then the colours
of this graph are those of the portion.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Portion.Embedded.exists_colouringIso`: the isomorphisms of
  the colours of the embedded portion.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open TensorCat.GroupAction (Labelled)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A curve that runs on another one: the classes of paths to a common point. -/
theorem along_trans_of_comp {X : Type v'} [TopologicalSpace X] {κ κ' : C(I, X)} (θ : C(I, I))
    (h : ∀ t, κ' t = κ (θ t)) {s : I} {y : X} (hy : κ' s = y) :
    (along κ (s := θ 1) (t := 1) (h 1).symm rfl).trans
      (along κ (s := 1) (t := θ s) rfl ((h s).symm.trans hy)) =
        along κ' (s := 1) (t := s) rfl hy := by
  rw [along_trans, along_comp θ h]

/-- The element by which two tracks differ, seen at another point. -/
theorem between_eq_quot {X : Type v'} [TopologicalSpace X] {x y z w : X} {G : Type w'} [Group G]
    (φ : FundamentalGroup.Concat X x ≃* G) (α : Path.Homotopic.Quotient x y)
    {δ : Path.Homotopic.Quotient y z} (β : Path.Homotopic.Quotient x z)
    {ε : Path.Homotopic.Quotient z w} {ε' : Path.Homotopic.Quotient y w} (h : δ.trans ε = ε') :
    between φ α δ β = quot φ (α.trans ε') (β.trans ε) := by
  rw [between, ← h, ← Path.Homotopic.Quotient.trans_assoc, quot_trans]

namespace UprightGraph

variable {V W U : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}
  {T : UprightGraph U} {X : Type v'} [TopologicalSpace X]

section Classes

variable {gΓ : C(↥Γ.supportᶜ, X)} {gΥ : C(↥Υ.supportᶜ, X)}

theorem Refinement.arcClass_trans_along {j : V.W → W.W} (F : Υ.Refinement Γ j)
    (hg : Refinement.Agree j gΥ gΓ) {r' : Υ.Arc} {r : Γ.Arc} (hr : F.arc r' = r) {s : I} {y : X}
    (hy : gΥ (Υ.front r' s) = y) : (F.arcClass hg hr).trans (along (gΓ.comp (Γ.front r)) (s := 1)
      (t := F.height r' s) rfl ((F.map_front_eq hg hr s).trans hy)) =
        along (gΥ.comp (Υ.front r')) (s := 1) (t := s) rfl hy :=
  along_trans_of_comp (κ := gΓ.comp (Γ.front r)) (κ' := gΥ.comp (Υ.front r')) (F.height r')
    (fun t => (F.map_front_eq hg hr t).symm) hy

theorem Portion.arcClass_trans_along (F : Γ.Portion Υ) (hg : Refinement.Agree F.map gΥ gΓ)
    {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r') {s : I} {y : X} (hy : gΥ (Υ.front r' s) = y) :
    (F.arcClass hg hr).trans (along (gΓ.comp (Γ.front r)) (s := 1) (t := F.height r s) rfl
      ((F.map_front_eq hg hr s).trans hy)) =
        along (gΥ.comp (Υ.front r')) (s := 1) (t := s) rfl hy :=
  along_trans_of_comp (κ := gΓ.comp (Γ.front r)) (κ' := gΥ.comp (Υ.front r')) (F.height r)
    (fun t => (F.map_front_eq hg hr t).symm) hy

theorem Embedding.arcClass_trans_along (F : Γ.Embedding Υ) (hg : Refinement.Agree F.map gΥ gΓ)
    {r : Γ.Arc} {r' : Υ.Arc} (hr : F.arc r = r') {s : I} {y : X} (hy : gΓ (Γ.front r s) = y) :
    (F.arcClass hg hr).trans (along (gΓ.comp (Γ.front r)) (s := 1) (t := s) rfl hy) =
      along (gΥ.comp (Υ.front r')) (s := 1) (t := F.height r s) rfl
        ((F.map_front_eq hg hr s).trans hy) := by
  rw [along_comp (κ := gΥ.comp (Υ.front r')) (κ' := gΓ.comp (Γ.front r)) (F.height r)
    (fun t => (F.map_front_eq hg hr t).symm) (s := 1) (t := s) rfl hy]
  exact along_trans _ _ _

end Classes

/-- **A portion with beads in a graph** that is refined by the larger graph with beads. -/
structure Portion.Embedded (F : Γ.Portion Υ) (A : Γ.Bisection) (B : Υ.Bisection) {j : U.W → W.W}
    (E : B.graph.Refinement T j) (D : A.graph.Embedding T) : Prop where
  map_eq : ∀ v, j (D.map v) = F.map v
  arc_eq : ∀ x, E.arc (F.arc x.1, x.2) = D.arc x
  coupon_eq : ∀ c, E.coupon (D.coupon c) = Sum.map F.coupon F.arc c
  front_eq : ∀ x : Γ.Piece, F.map (A.graph.front x (unitLevel !x.2)) =
    B.graph.front (F.arc x.1, x.2) (unitLevel !x.2)

namespace Portion.Embedded

variable {F : Γ.Portion Υ} {A : Γ.Bisection} {B : Υ.Bisection} {j : U.W → W.W}
  {E : B.graph.Refinement T j} {D : A.graph.Embedding T} (h : F.Embedded A B E D)
  {gΓ : C(↥Γ.supportᶜ, X)} {gΥ : C(↥Υ.supportᶜ, X)} {gA : C(↥A.graph.supportᶜ, X)}
  {gB : C(↥B.graph.supportᶜ, X)} {gT : C(↥T.supportᶜ, X)}
  (hF : Refinement.Agree F.map gΥ gΓ) (hA : Refinement.Agree id gA gΓ)
  (hB : Refinement.Agree id gB gΥ) (hE : Refinement.Agree j gB gT)
  (hD : Refinement.Agree D.map gT gA)

include h

theorem height_eq (x : Γ.Piece) : D.height x (unitLevel !x.2) =
    E.height (F.arc x.1, x.2) (unitLevel !x.2) := by
  refine (E.eq_height ((h.front_eq x).symm.trans ((h.map_eq _).symm.trans (congrArg j ?_)))).symm
  exact (D.front_eq x _).trans (congrArg (fun r => (T.front r _ : U.W)) (h.arc_eq x).symm)

theorem height_eq' (x : Γ.Piece) :
    F.height x.1 (B.refinement.height (F.arc x.1, x.2) (unitLevel !x.2)) =
      A.refinement.height x (unitLevel !x.2) :=
  F.eq_height ((B.refinement.front_eq _ _).symm.trans ((h.front_eq x).symm.trans
    (congrArg F.map (A.refinement.front_eq x _))))

variable {x₀ : X} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x₀ ≃* G)

/-- **The elements by which the tracks of the pieces of an arc differ.** -/
theorem arcElem_eq (x : Γ.Piece) (ρB : Path.Homotopic.Quotient x₀ (gB (B.graph.front _ 1)))
    (ρT : Path.Homotopic.Quotient x₀ (gT (T.front _ 1)))
    (ρA : Path.Homotopic.Quotient x₀ (gA (A.graph.front _ 1)))
    (ρΓ : Path.Homotopic.Quotient x₀ (gΓ (Γ.front _ 1)))
    (ρΥ : Path.Homotopic.Quotient x₀ (gΥ (Υ.front _ 1))) :
    E.arcElem hE φ (h.arc_eq x) ρB ρT *
        (D.arcElem hD φ rfl ρT ρA * A.refinement.arcElem hA φ (r := x.1) rfl ρA ρΓ) =
      B.refinement.arcElem hB φ (r := F.arc x.1) rfl ρB ρΥ * F.arcElem hF φ rfl ρΥ ρΓ := by
  have hB₀ := B.refinement.map_front_eq hB (r' := (F.arc x.1, x.2)) rfl (unitLevel !x.2)
  have hA₀ : gA (A.graph.front x (unitLevel !x.2)) =
      gB (B.graph.front (F.arc x.1, x.2) (unitLevel !x.2)) :=
    (A.refinement.map_front_eq hA (r' := x) rfl _).symm.trans
      ((congrArg (fun t => gΓ (Γ.front x.1 t)) (h.height_eq' x).symm).trans
        ((F.map_front_eq hF rfl _).trans hB₀))
  have h₁ := E.arcClass_trans_along hE (h.arc_eq x) (s := unitLevel !x.2) rfl
  have h₂ := D.arcClass_trans_along hD (r := x) rfl (s := unitLevel !x.2) hA₀
  have h₃ := A.refinement.arcClass_trans_along hA (r' := x) (r := x.1) rfl (s := unitLevel !x.2) hA₀
  have h₄ := B.refinement.arcClass_trans_along hB (r' := (F.arc x.1, x.2)) (r := F.arc x.1) rfl
    (s := unitLevel !x.2) rfl
  have h₅ := F.arcClass_trans_along hF (r := x.1) rfl
    (s := B.refinement.height (F.arc x.1, x.2) (unitLevel !x.2)) hB₀
  rw [along_congr rfl (h.height_eq x)] at h₂
  rw [along_congr rfl (h.height_eq' x)] at h₅
  refine (congrArg₂ (· * ·) (between_eq_quot φ ρB ρT h₁) (congrArg₂ (· * ·)
    (between_eq_quot φ ρT ρA h₂) (between_eq_quot φ ρA ρΓ h₃))).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (between_eq_quot φ ρB ρΥ h₄) (between_eq_quot φ ρΥ ρΓ h₅)).symm)
  simp only [quot_mul]

variable {φ} {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {uΓ : Γ.Colouring φ gΓ S}
  {uΥ : Υ.Colouring φ gΥ S} {uA : A.graph.Colouring φ gA S} {uB : B.graph.Colouring φ gB S}
  {uT : T.Colouring φ gT S} {hF hA hB hE} (κF : F.ColouringIso hF uΥ uΓ)
  (κA : A.refinement.ColouringIso hA uA uΓ) (κB : B.refinement.ColouringIso hB uB uΥ)
  (κE : E.ColouringIso hE uB uT)

/-- The isomorphisms of the colours of the arcs. -/
theorem exists_iso (x : Γ.Piece) : ∃ f : uT.colour (D.arc x) ≅ (S.action.F
    (D.arcElem hD φ rfl (uT.track (D.arc x)) (uA.track x))).obj (uA.colour x),
      κE.arrow (h.arc_eq x) ≫ S.action.arrow f ≫ κA.arrow (r' := x) (r := x.1) rfl =
        κB.arrow (r' := (F.arc x.1, x.2)) (r := F.arc x.1) rfl ≫ κF.arrow rfl := by
  set m := inv (κE.arrow (h.arc_eq x)) ≫ (κB.arrow (r' := (F.arc x.1, x.2)) (r := F.arc x.1) rfl ≫
    κF.arrow rfl) ≫ inv (κA.arrow (r' := x) (r := x.1) rfl)
  have hm : κE.arrow (h.arc_eq x) ≫ m ≫ κA.arrow (r' := x) (r := x.1) rfl =
      κB.arrow (r' := (F.arc x.1, x.2)) (r := F.arc x.1) rfl ≫ κF.arrow rfl := by
    simp [m]
  obtain ⟨f, hf⟩ := S.action.exists_arrow_eq m
    (a := D.arcElem hD φ rfl (uT.track (D.arc x)) (uA.track x)) (by
      have h₁ := congrArg TensorCat.GroupAction.Total.Hom.elem hm
      have h₂ := h.arcElem_eq hF hA hB hE hD φ x (uB.track _) (uT.track _) (uA.track _)
        (uΓ.track _) (uΥ.track _)
      exact mul_right_cancel (mul_left_cancel (h₁.trans h₂.symm)))
  exact ⟨f, hf ▸ hm⟩

/-- **The colours of the embedded portion are those of the graph.** -/
theorem exists_colouringIso : ∃ κ : D.ColouringIso hD uT uA, ∀ x : Γ.Piece,
    κE.arrow (h.arc_eq x) ≫ S.action.arrow (κ.iso x) ≫ κA.arrow (r' := x) (r := x.1) rfl =
      κB.arrow (r' := (F.arc x.1, x.2)) (r := F.arc x.1) rfl ≫ κF.arrow rfl := by
  choose f hf using h.exists_iso hD κF κA κB κE
  have key : ∀ {x : Γ.Piece} {y : Υ.Piece} {ρ r r'} (_ : (F.arc x.1, x.2) = y) (h₁ : E.arc y = ρ)
      (h₂ : D.arc x = ρ) (h₃ : x.1 = r) (h₄ : y.1 = r') (h₅ : F.arc r = r'),
      κE.arrow h₁ ≫ S.action.arrow (D.arcIso hD f h₂) ≫ κA.arrow (r' := x) h₃ =
        κB.arrow (r' := y) h₄ ≫ κF.arrow h₅ := by
    rintro x _ _ _ _ rfl h₁ rfl rfl rfl h₅
    exact hf x
  refine ⟨⟨f, fun c => ?_⟩, hf⟩
  obtain ⟨b, r₁⟩ := κE.exists_rel (h.coupon_eq c)
  rcases c with c | r
  · obtain ⟨b₂, r₂⟩ := κB.exists_rel (c := F.coupon c) (c' := .inl (F.coupon c)) rfl
    obtain ⟨b₃, r₃⟩ := κA.exists_rel (c := c) (c' := .inl c) rfl
    obtain ⟨b', h'⟩ := Labelled.Rel.of_square r₁ (r₂.comp (κF.rel c)) r₃ (D.size_eq (.inl c)).symm
      (fun top i => S.action.arrow (D.arcIso hD f (D.arc_leg top (.inl c) i)))
      fun top i => key (congrArg (·, !top) (F.arc_leg top c i)) _ _ _ _ _
    exact D.hom_comp_of_rel hD f h'
  · have hr : ∀ {Δ : Type} {r : Δ} {Δ' : Type}, (Sum.inr r : Δ' ⊕ Δ) ∉ range Sum.inl := by
      rintro _ _ _ ⟨_, h⟩
      exact Sum.inl_ne_inr h
    obtain ⟨d, r₂⟩ := κB.rel_inserted (c := .inr (F.arc r)) hr (r := F.arc r) fun _ _ => rfl
    obtain ⟨d', r₃⟩ := κA.rel_inserted (c := .inr r) hr (r := r) fun _ _ => rfl
    obtain ⟨b', h'⟩ := Labelled.Rel.of_square r₁ (r₂.comp (Labelled.rel_straight (κF.arrow rfl)
        (inv_mul_cancel_right (d * (κF.arrow rfl).elem) d'))) r₃ (D.size_eq (.inr r)).symm
      (fun top i => S.action.arrow (D.arcIso hD f (D.arc_leg top (.inr r) i)))
      fun top i => key (x := (r, top)) rfl _ _ _ _ _
    exact D.hom_comp_of_rel hD f h'

end Portion.Embedded

end UprightGraph

end FurtherTheorems.GraphHQFT

end
