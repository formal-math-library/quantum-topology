/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Action
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Elements

/-!
# Colourings of refinements

A colouring of an upright graph gives colourings of its refinements: the arcs keep their colours and
the new coupons carry identities, all up to the elements of the group by which the tracks differ.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso`: a colouring of a refinement is that
  of the graph, up to isomorphisms of the colours.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.colouring`: the colouring of a refinement with
  given tracks and colours.
-/

open Set CategoryTheory MonoidalCategory TensorCat FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} (hg : Agree j g' g)
  {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

section Data

variable {ρ' : ∀ r, Path.Homotopic.Quotient x (g' (Γ'.front r 1))}
  {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))} {U' : Γ'.Arc → C} {U : Γ.Arc → C}
  (κ : ∀ r, U' r ≅ (S.action.F (F.arcElem hg φ rfl (ρ' r) (ρ (F.arc r)))).obj (U (F.arc r)))

/-- The isomorphism of the colours for any name of the arc on which an arc runs. -/
def arcIso {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r) :
    U' r' ≅ (S.action.F (F.arcElem hg φ hr (ρ' r') (ρ r))).obj (U r) := by
  subst hr
  exact κ r'

variable {τ' : ∀ c, Path.Homotopic.Quotient x (g' (Γ'.couponFront c (unitHalf, unitHalf)))}
  {τ : ∀ c, Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))}

/-- The isomorphism of the objects of a base of a coupon of both graphs. -/
def baseIso (c : Γ.Coupon) (top : Bool) : base φ S ρ' U' (τ' (F.coupon c)) top ≅
    (S.action.F (F.couponElem hg φ (τ' (F.coupon c)) (τ c))).obj (base φ S ρ U (τ c) top) :=
  tensorIso _ (F.size_eq c) fun i => S.action.moveIso (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm
    (F.arcIso hg κ (F.arc_leg top c i))

/-- The isomorphism of the colours of the arcs at a new coupon. -/
def slotIso {c : Γ'.Coupon} (hc : c ∉ range F.coupon) (i) {r : Γ.Arc}
    (h₀ : F.arc (Γ'.leg false ⟨c, i⟩) = r) (h₁ : F.arc (Γ'.leg true ⟨c, i⟩) = r) :
    (S.action.F (elem φ (a := ⟨c, i⟩) (τ' c) (ρ' (Γ'.leg false ⟨c, i⟩)))).obj
        (U' (Γ'.leg false ⟨c, i⟩)) ≅
      (S.action.F (elem φ (a := ⟨c, i⟩) (τ' c) (ρ' (Γ'.leg true ⟨c, i⟩)))).obj
        (U' (Γ'.leg true ⟨c, i⟩)) :=
  S.action.compIso rfl (Iso.refl _) (F.arcIso hg κ h₀) ≪≫
    (S.action.compIso (F.elem_mul_arcElem_inserted hg φ hc i i h₁ h₀ _ _ _ _) (Iso.refl _)
      (F.arcIso hg κ h₁)).symm

/-- It does not depend on the name of the arc on which the coupon lies. -/
theorem slotIso_congr {c : Γ'.Coupon} (hc : c ∉ range F.coupon) (i) {r r' : Γ.Arc}
    (h₀ : F.arc (Γ'.leg false ⟨c, i⟩) = r) (h₁ : F.arc (Γ'.leg true ⟨c, i⟩) = r)
    (h₀' : F.arc (Γ'.leg false ⟨c, i⟩) = r') (h₁' : F.arc (Γ'.leg true ⟨c, i⟩) = r') :
    F.slotIso hg (τ' := τ') κ hc i h₀ h₁ = F.slotIso hg κ hc i h₀' h₁' := by
  subst h₀ h₀'
  rfl

/-- The isomorphism of the objects of the bases of a new coupon. -/
def insertedIso {c : Γ'.Coupon} (hc : c ∉ range F.coupon) :
    base φ S ρ' U' (τ' c) false ≅ base φ S ρ' U' (τ' c) true :=
  tensorIso (𝟭 C) rfl fun i => F.slotIso hg κ hc i rfl (F.arc_inserted c hc i i)

end Data

/-- The colouring `u'` of a refinement **is** the colouring `u` of the graph: the colours of the
arcs are isomorphic over the elements by which the tracks differ, and these isomorphisms carry the
morphism of a coupon to that of the same coupon and give that of a new coupon. -/
structure ColouringIso (u' : Γ'.Colouring φ g' S) (u : Γ.Colouring φ g S) where
  /-- The isomorphism of the colours. -/
  iso : ∀ r, u'.colour r ≅
    (S.action.F (F.arcElem hg φ rfl (u'.track r) (u.track (F.arc r)))).obj (u.colour (F.arc r))
  hom_comp : ∀ c, u'.hom (F.coupon c) ≫ (F.baseIso hg iso c true).hom =
    (F.baseIso hg iso (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c)
  hom_inserted : ∀ c (hc : c ∉ range F.coupon), u'.hom c = (F.insertedIso hg iso hc).hom

/-- Values on the image of an injective map and off it. -/
theorem _root_.Function.Injective.exists_extend {A B : Type*} {f : A → B} (hf : f.Injective)
    {P : B → Type*} (p : ∀ a, P (f a)) (q : ∀ b ∉ range f, P b) :
    ∃ h : ∀ b, P b, (∀ a, h (f a) = p a) ∧ ∀ b hb, h b = q b hb := by
  have h : ∀ b, ∃ y : P b, (∀ a (e : f a = b), y = e ▸ p a) ∧ ∀ hb, y = q b hb := by
    intro b
    by_cases hb : b ∈ range f
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨p a, fun a' e => by cases hf e; rfl, fun hb => (hb ⟨a, rfl⟩).elim⟩
    · exact ⟨q b hb, fun a e => (hb ⟨a, e⟩).elim, fun _ => rfl⟩
  choose h h₁ h₂ using h
  exact ⟨h, fun a => h₁ _ a rfl, h₂⟩

section Colouring

variable (u : Γ.Colouring φ g S) (ρ' : ∀ r, Path.Homotopic.Quotient x (g' (Γ'.front r 1)))
  (τ' : ∀ c, Path.Homotopic.Quotient x (g' (Γ'.couponFront c (unitHalf, unitHalf))))
  {U' : Γ'.Arc → C} (κ : ∀ r, U' r ≅
    (S.action.F (F.arcElem hg φ rfl (ρ' r) (u.track (F.arc r)))).obj (u.colour (F.arc r)))

theorem exists_hom : ∃ h : ∀ c, base φ S ρ' U' (τ' c) false ⟶ base φ S ρ' U' (τ' c) true,
    (∀ c, h (F.coupon c) ≫ (F.baseIso hg κ c true).hom =
      (F.baseIso hg κ (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c)) ∧
    ∀ c hc, h c = (F.insertedIso hg κ hc).hom := by
  obtain ⟨h, h₁, h₂⟩ := F.injective_coupon.exists_extend
    (P := fun c => base φ S ρ' U' (τ' c) false ⟶ base φ S ρ' U' (τ' c) true)
    (fun c => (F.baseIso hg κ (τ := u.couponTrack) c false).hom ≫ (S.action.F _).map (u.hom c) ≫
      (F.baseIso hg κ c true).inv) fun c hc => (F.insertedIso hg κ hc).hom
  exact ⟨h, fun c => by simp [h₁], h₂⟩

/-- The colouring of a refinement that has given tracks and colours and is that of the graph. -/
def colouring : Γ'.Colouring φ g' S where
  track := ρ'
  couponTrack := τ'
  colour := U'
  colour_mem r := by
    have := S.grading.isClosedUnderIsomorphisms (degree φ (ρ' r))
    refine ObjectProperty.prop_of_iso _ (κ r).symm ?_
    rw [F.degree_eq hg φ rfl (ρ' r) (u.track (F.arc r))]
    exact S.map_component _ _ _ (u.colour_mem (F.arc r))
  hom := (F.exists_hom hg u ρ' τ' κ).choose

/-- It is the colouring of the graph. -/
def colouringIso : F.ColouringIso hg (F.colouring hg u ρ' τ' κ) u where
  iso := κ
  hom_comp := (F.exists_hom hg u ρ' τ' κ).choose_spec.1
  hom_inserted := (F.exists_hom hg u ρ' τ' κ).choose_spec.2

end Colouring

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
