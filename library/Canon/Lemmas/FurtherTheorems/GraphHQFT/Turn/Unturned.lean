/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight

/-!
# Graphs without coupons to turn

A coloured graph in which no arc passes a coupon upwards is not changed when all coupons are made
upright.

## Main results

* `FurtherTheorems.GraphHQFT.straighten_eq`.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Heq

variable {W : Type} [TopologicalSpace W] {s t : Set W} (e : s = t) (f : C(s, t))
  (hf : ∀ y, (f y : W) = y)

include e hf

/-- The map between equal subsets keeps classes of paths. -/
theorem quotientMap_heq {a b : s} (γ : Path.Homotopic.Quotient a b) : γ.map f ≍ γ := by
  subst e
  obtain rfl : f = .id _ := ContinuousMap.ext fun y => Subtype.ext (hf y)
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => rfl

theorem subtype_heq {B : Set W} (q : {y : s // (y : W) ∈ B}) (h : (f q.1 : W) ∈ B) :
    (⟨f q.1, h⟩ : {y : t // (y : W) ∈ B}) ≍ q := by
  subst e
  exact heq_of_eq (Subtype.ext (Subtype.ext (hf q.1)))

end Heq

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Colourings of equal graphs with the same colours and morphisms. -/
theorem colouring_heq {P Q : GGraph X x} (h : Q = P) {v : Colouring S φ Q} {u : Colouring S φ P}
    (hc : ∀ {q r} (γ : Q.Track q (.inl r)) {p r'} (γ' : P.Track p (.inl r')), q ≍ p → r ≍ r' →
      γ ≍ γ' → v.colour γ = u.colour γ')
    (hi : ∀ {q q' r} (β : Q.Detour q' q) (γ : Q.Track q (.inl r)) (γ' hγ a ha) {p p' r'}
      (δ : P.Detour p' p) (ε : P.Track p (.inl r')) (ε' hε ha'), q ≍ p → q' ≍ p' → r ≍ r' →
        β ≍ δ → γ ≍ ε → γ' ≍ ε' → v.iso β γ γ' hγ a ha ≍ u.iso δ ε ε' hε a ha')
    (hh : ∀ {q c} (γ : Q.Track q (.inr c)) {p c'} (γ' : P.Track p (.inr c')), q ≍ p → c ≍ c' →
      γ ≍ γ' → v.hom γ ≍ u.hom γ') : v ≍ u := by
  subst h
  obtain ⟨⟨c₁, _, i₁, _, _⟩, h₁, _⟩ := v
  obtain ⟨⟨c₂, _, i₂, _, _⟩, h₂, _⟩ := u
  obtain rfl : @c₁ = @c₂ := by
    funext q r γ
    exact hc γ γ .rfl .rfl .rfl
  obtain rfl : @i₁ = @i₂ := by
    funext q' q r β γ γ' hγ a ha
    exact eq_of_heq (hi β γ γ' hγ a ha β γ γ' hγ ha .rfl .rfl .rfl .rfl .rfl .rfl)
  obtain rfl : @h₁ = @h₂ := by
    funext q c γ
    exact eq_of_heq (hh γ γ .rfl .rfl .rfl)
  rfl

/-- Nothing is turned. -/
theorem turn_eq {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {T : Fin Γ.coupons → Bool}
    (hT) (h : ∀ c, T c = false) : turn Γ T hT = Γ := by
  obtain rfl : T = fun _ => false := funext h
  have key : ∀ (l) (_ : l = Γ.legs) (h₁ h₂ h₃ h₄ h₅ h₆ h₇), (⟨Γ.arcs, Γ.coupons, l, Γ.arc,
      Γ.coupon, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : RibbonGraph W) = Γ := by
    rintro _ rfl _ _ _ _ _ _ _
    rfl
  exact key _ (funext₂ fun c top => by cases top <;> rfl) _ _ _ _ _ _ _

theorem mappedGraph_eq (P : MappedGraph X x) : ∀ (Γ : RibbonGraph P.space) (_ : Γ = P.graph)
    (f : C(↥Γ.supportᶜ, ↥P.graph.supportᶜ)) (_ : ∀ y, (f y : P.space.W) = y) (h₁ h₂ h₃),
    (⟨⟨P.space, Γ, P.points, h₁, h₂, .mk ⟨P.map.comp f, h₃⟩⟩, P.map.comp f, h₃, rfl⟩ :
      MappedGraph X x) = P := by
  rintro _ rfl f hf h₁ h₂ h₃
  obtain rfl : f = .id _ := ContinuousMap.ext fun y => Subtype.ext (hf y)
  have key : ∀ c (hc : .mk ⟨P.map, h₃⟩ = c), (⟨⟨P.space, P.graph, P.points, h₁, h₂,
      .mk ⟨P.map, h₃⟩⟩, P.map, h₃, rfl⟩ : MappedGraph X x) =
        ⟨⟨P.space, P.graph, P.points, h₁, h₂, c⟩, P.map, h₃, hc⟩ := by
    rintro _ rfl
    rfl
  exact key _ P.mk_map

theorem turnMapped_eq (P : MappedGraph X x) {T : Fin P.graph.coupons → Bool} (hT)
    (h : ∀ c, T c = false) : turnMapped P T hT = P :=
  mappedGraph_eq P _ (turn_eq P.graph hT h) _ (fun _ => rfl) _ _ _

section Colouring

variable {P : MappedGraph X x} {T : Fin P.graph.coupons → Bool}
  {hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1}

theorem map_backMap_heq {a b : ↥(turnMapped P T hT).graph.supportᶜ}
    (γ : Path.Homotopic.Quotient a b) : γ.map (backMap (P := P) (T := T) (hT := hT)) ≍ γ :=
  quotientMap_heq (congrArg _ (support_turn P.graph T hT)) _ (fun _ => rfl) γ

theorem backPoint_heq (q : (turnMapped P T hT).Point) : backPoint q ≍ q :=
  subtype_heq (congrArg _ (support_turn P.graph T hT)) backMap (fun _ => rfl) q _

theorem backCoupon_heq {q : (turnMapped P T hT).Point} {c : Fin P.graph.coupons}
    (γ : (turnMapped P T hT).Track q (.inr c)) : backCoupon γ ≍ γ := by
  have key : ∀ {Y : Type} [TopologicalSpace Y] {a b b' : Y} (h : b' = b)
      (γ : Path.Homotopic.Quotient a b), γ.cast rfl h ≍ γ := by
    rintro Y _ a b _ rfl γ
    exact heq_of_eq (Path.Homotopic.Quotient.cast_rfl_rfl γ)
  exact (key _ _).trans (map_backMap_heq γ)

theorem turnColouring_heq (u : Colouring S φ P.toGGraph) (hs) (h : ∀ c, T c = false) :
    turnColouring (T := T) (hT := hT) u hs ≍ u := by
  refine colouring_heq (congrArg MappedGraph.toGGraph (turnMapped_eq P hT h)) ?_ ?_ ?_
  · intro q r γ p r' γ' hq hr hγ
    obtain rfl : backPoint q = p := eq_of_heq ((backPoint_heq q).trans hq)
    obtain rfl : r = r' := eq_of_heq hr
    obtain rfl : backTrack γ = γ' := eq_of_heq ((map_backMap_heq γ).trans hγ)
    rfl
  · intro q q' r β γ γ' hγ a ha p p' r' δ ε ε' hε ha' hq hq' hr hβ h₁ h₂
    obtain rfl : backPoint q = p := eq_of_heq ((backPoint_heq q).trans hq)
    obtain rfl : backPoint q' = p' := eq_of_heq ((backPoint_heq q').trans hq')
    obtain rfl : r = r' := eq_of_heq hr
    obtain rfl : backDetour β = δ := eq_of_heq ((map_backMap_heq β).trans hβ)
    obtain rfl : backTrack γ = ε := eq_of_heq ((map_backMap_heq γ).trans h₁)
    obtain rfl : backTrack γ' = ε' := eq_of_heq ((map_backMap_heq γ').trans h₂)
    rfl
  · intro q c γ p c' γ' hq hc hγ
    obtain rfl : backPoint q = p := eq_of_heq ((backPoint_heq q).trans hq)
    obtain rfl : c = c' := eq_of_heq hc
    obtain rfl : backCoupon γ = γ' := eq_of_heq ((backCoupon_heq γ).trans hγ)
    have key : ∀ {n : Bool → ℕ} {ε : ∀ b, Fin (n b) → Bool} {Y : ∀ b, Fin (n b) → C}
        (f : baseTensor ε Y false false ⟶ baseTensor ε Y true true) (b : Bool) (hb : b = false) (h),
        turnHom f b h ≍ f := by
      rintro n ε Y f _ rfl _
      rfl
    exact (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (key _ _ (h c) _))

end Colouring

/-- If no coupon is upside down, nothing is turned. -/
theorem straighten_eq (P : ColouredMappedGraph S φ) (h : ∀ c, ¬ IsUpsideDown P.graph c) :
    straighten P = P := by
  have hT : ∀ c, upsideDown P.graph c = false := fun c => by classical exact decide_eq_false (h c)
  have key : ∀ (Q : MappedGraph X x) (_ : Q = P.toMappedGraph) (v : Colouring S φ Q.toGGraph)
      (_ : v ≍ P.colouring), (⟨Q, v⟩ : ColouredMappedGraph S φ) = P := by
    rintro _ rfl v hv
    obtain rfl := eq_of_heq hv
    rfl
  exact key _ (turnMapped_eq _ _ hT) _ (turnColouring_heq _ _ hT)

end FurtherTheorems.GraphHQFT

end
