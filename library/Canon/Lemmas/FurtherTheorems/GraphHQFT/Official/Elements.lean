/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Reading
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.UprightColouring

/-!
# Tracks of a `G`-graph and of a refinement

## Main results

* `FurtherTheorems.GraphHQFT.Refinement.quot_mul_arcElem`, `quot_mul_couponElem`: the elements by which
  tracks of a refinement and of the graph differ.
-/

open Set CategoryTheory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Refinement

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  (F : FurtherTheorems.GraphHQFT.Refinement P.toGGraph Q.toGGraph) (h : ∀ c, IsUprightAt P.graph c)
  (h' : ∀ c, IsUprightAt Q.graph c)

/-- The map off the graph, as one off the refinement. -/
def pulled : C(↥(UprightGraph.ofRibbonGraph h').supportᶜ, X) :=
  P.map.comp F.back

/-- The homotopy to this map. -/
def pull : (UprightGraph.ribbonMap h').Homotopy (F.pulled h') :=
  F.homotopy P.rep Q.rep

theorem agree : UprightGraph.Refinement.Agree F.toDiffeomorph (F.pulled h')
    (UprightGraph.ribbonMap h) := fun w _ e =>
  congrArg P.map (Subtype.ext (F.toDiffeomorph.injective ((F.coe_back w).trans e)))

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

section

variable (φ) {y z w : X} (α β : Path.Homotopic.Quotient x y)

theorem quot_mul_trans (δ : Path.Homotopic.Quotient y z) (ρ : Path.Homotopic.Quotient x z) :
    quot φ α β * quot φ (β.trans δ) ρ = quot φ (α.trans δ) ρ := by
  rw [← quot_trans φ α β δ, quot_mul]

theorem quot_mul_between (ε : Path.Homotopic.Quotient y z) (δ : Path.Homotopic.Quotient z w)
    (ρ : Path.Homotopic.Quotient x w) :
    quot φ α β * between φ (β.trans ε) δ ρ = quot φ ((α.trans ε).trans δ) ρ := by
  rw [between, Path.Homotopic.Quotient.trans_assoc, quot_mul_trans,
    Path.Homotopic.Quotient.trans_assoc]

end

/-- The middle of an arc of the refinement lies on the parallel copy of the arc of the graph. -/
theorem copyPoint_eq {r' : Fin Q.graph.arcs} {e : unitSquare}
    (he : (Q.graph.copy (.inl r') : Q.space.W) =
      F.toDiffeomorph (P.graph.copyPoint (.inl (F.arc r')) e).1) :
    e.1 = (1 / 2, ((F.toUpright h h').height r' unitHalf : ℝ)) := by
  have h₁ := (F.toUpright h h').front_eq r' unitHalf
  have h₂ := (P.graph.injOn_thick (.inl (F.arc r')))
    (show (e.1.1, e.1.2, (1 : ℝ)) ∈ box from ⟨e.2.1, e.2.2, by norm_num⟩)
    (show (1 / 2, ((F.toUpright h h').height r' unitHalf : ℝ), (1 : ℝ)) ∈ box from
      ⟨by norm_num, Subtype.property _, by norm_num⟩)
    (F.toDiffeomorph.injective (he.symm.trans h₁))
  exact Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h₂)
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₂)

/-- A track of an arc, seen at the middle of an arc of the refinement. -/
theorem exists_track_middle {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')}
    {p : P.Point} {γ : P.Track p (.inl (F.arc r'))} {a : G} (ha : F.Follows φ γ' γ a) :
    ∃ δ : Path.Homotopic.Quotient p.1 (F.back (Q.graph.copy (.inl r'))),
      GGraph.DiffersBy φ F.h F.g γ' δ a ∧
      (MappedGraph.image γ).trans (UprightGraph.startClass h (F.arc r')) =
        (MappedGraph.image δ).trans (along ((UprightGraph.ribbonMap h).comp
          ((UprightGraph.ofRibbonGraph h).front (F.arc r')))
            (s := (F.toUpright h h').height r' unitHalf) (t := 1)
              ((F.toUpright h h').map_front_eq (F.agree h h') rfl unitHalf) rfl) := by
  obtain ⟨e, δ₀, he, rfl, hD⟩ := ha
  have hw : P.graph.copyPoint (.inl (F.arc r')) e = F.back (Q.graph.copy (.inl r')) :=
    Subtype.ext (F.toDiffeomorph.injective (he.symm.trans (F.coe_back _).symm))
  have key : ∀ {w : ↥P.graph.supportᶜ} (_ : P.graph.copyPoint (.inl (F.arc r')) e = w) {t : I}
      (_ : e.1 = (1 / 2, (t : ℝ))) (hy : (UprightGraph.ribbonMap h).comp
        ((UprightGraph.ofRibbonGraph h).front (F.arc r')) t = P.map w),
      ∃ δ : Path.Homotopic.Quotient p.1 w, GGraph.DiffersBy φ F.h F.g γ' δ a ∧
        (MappedGraph.image (p := p) (δ₀.trans (.mk (P.graph.copyPath (.inl (F.arc r')) e
          RibbonGraph.centre)))).trans (UprightGraph.startClass h (F.arc r')) =
        (MappedGraph.image δ).trans (along ((UprightGraph.ribbonMap h).comp
          ((UprightGraph.ofRibbonGraph h).front (F.arc r'))) (s := t) (t := 1) hy rfl) := by
    rintro _ rfl t ht hy
    refine ⟨δ₀, hD, ?_⟩
    let β := (P.graph.copyPath (.inl (F.arc r')) e RibbonGraph.centre).map P.map.continuous
    have h₁ : Path.Homotopic.Quotient.mk β = along ((UprightGraph.ribbonMap h).comp
        ((UprightGraph.ofRibbonGraph h).front (F.arc r'))) (s := t) (t := unitHalf) hy rfl :=
      mk_eq_along _ _ _ (straight _ _) fun u => congrArg P.map (Subtype.ext
        (congrArg (P.graph.arc _) (Prod.ext ((AffineMap.fst_lineMap _ _ _).trans
          ((congrArg (fun b : ℝ × ℝ => AffineMap.lineMap b.1 (1 / 2 : ℝ) (u : ℝ)) ht).trans
            (AffineMap.lineMap_same_apply _ _))) (Prod.ext ((AffineMap.snd_lineMap _ _ _).trans
              (congrArg (fun b : ℝ × ℝ => AffineMap.lineMap b.2 (1 / 2 : ℝ) (u : ℝ)) ht)) rfl))))
    refine (congrArg (Path.Homotopic.Quotient.trans · _)
      (MappedGraph.image_trans δ₀ _)).trans ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_)
    refine congrArg (Path.Homotopic.Quotient.trans _) ?_
    exact (congrArg (Path.Homotopic.Quotient.trans · _) h₁).trans (along_trans _ _ _)
  exact key hw (F.copyPoint_eq h h' he) _

/-- The elements at an arc of a refinement. -/
theorem quot_mul_arcElem {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')}
    {p : P.Point} {r : Fin P.graph.arcs} (hr : F.arc r' = r) {γ : P.Track p (.inl r)} {a : G}
    (ha : F.Follows φ γ' γ a) (τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r'))))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    quot φ (MappedGraph.image γ') τ' * (F.toUpright h h').arcElem (F.agree h h') φ (r' := r') hr
      (follow (F.pull h') (τ'.trans (UprightGraph.startClass h' r')))
        (τ.trans (UprightGraph.startClass h r)) = a * quot φ (MappedGraph.image γ) τ := by
  subst hr
  obtain ⟨δ, hD, hδ⟩ := F.exists_track_middle h h' ha
  have e₁ := along_trans_mk (F.pull h') (θ := (UprightGraph.ofRibbonGraph h').front r')
    (s := unitHalf) (t := 1) rfl rfl rfl rfl (p := (F.pull h').evalAt _)
    (q := (F.pull h').evalAt _) (fun _ => rfl) fun _ => rfl
  have e₂ := along_comp (κ := (UprightGraph.ribbonMap h).comp
      ((UprightGraph.ofRibbonGraph h).front (F.arc r')))
    (κ' := (F.pulled h').comp ((UprightGraph.ofRibbonGraph h').front r'))
    ((F.toUpright h h').height r')
    (fun t => ((F.toUpright h h').map_front_eq (F.agree h h') rfl t).symm) (s := unitHalf) (t := 1)
    rfl rfl
  have e₃ := F.quot_follow P.rep Q.rep γ' δ hD
  rw [← quot_trans φ (MappedGraph.image γ) τ (UprightGraph.startClass h (F.arc r')), hδ, ← e₃,
    ← quot_trans φ (MappedGraph.image γ') τ' (UprightGraph.startClass h' r')]
  refine (quot_mul_between φ _ _ _ _ _).trans (Eq.trans (congrArg (quot φ · _) ?_)
    (quot_mul_trans φ _ _ _ _).symm)
  refine (congrArg (Path.Homotopic.Quotient.trans · _)
    ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans ((congrArg (Path.Homotopic.Quotient.trans _)
      (e₁.trans (congrArg (Path.Homotopic.Quotient.trans _) e₂))).trans
        (Path.Homotopic.Quotient.trans_assoc _ _ _).symm))).trans ?_
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    (congrArg (Path.Homotopic.Quotient.trans _) (along_trans _ _ _))

variable (φ) in
/-- Every track of an arc of the refinement follows every track of the arc of the graph. -/
theorem exists_follows {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))
    {p : P.Point} (γ : P.Track p (.inl (F.arc r'))) : ∃ a : G, F.Follows φ γ' γ a := by
  obtain ⟨t, ht, he⟩ := F.arc_eq r' (1 / 2, 1 / 2, 1) ⟨by norm_num, by norm_num, by norm_num⟩
  let e : unitSquare := ⟨(1 / 2, t), by norm_num, ht⟩
  refine ⟨_, e, γ.trans (.mk (P.graph.copyPath (.inl (F.arc r')) RibbonGraph.centre e)), he, ?_,
    (F.map_eq _ _ he).symm, rfl⟩
  rw [Path.Homotopic.Quotient.trans_assoc, RibbonGraph.copyPath_trans,
    ← RibbonGraph.mk_map_copyPoint _ _ (.refl RibbonGraph.centre)]
  exact Path.Homotopic.Quotient.trans_refl γ

/-- The element with which a track follows another one is determined by the images. -/
theorem follows_of_eq {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')}
    {p : P.Point} {r : Fin P.graph.arcs} (hr : F.arc r' = r) {γ : P.Track p (.inl r)} {a : G}
    {τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r')))}
    {τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
    (ha : quot φ (MappedGraph.image γ') τ' *
      (F.toUpright h h').arcElem (F.agree h h') φ (r' := r') hr
        (follow (F.pull h') (τ'.trans (UprightGraph.startClass h' r')))
          (τ.trans (UprightGraph.startClass h r)) = a * quot φ (MappedGraph.image γ) τ) :
    F.Follows φ γ' γ a := by
  subst hr
  obtain ⟨b, hb⟩ := F.exists_follows φ γ' γ
  rwa [mul_right_cancel (ha.symm.trans (F.quot_mul_arcElem h h' rfl hb τ' τ))]

/-- The elements at a coupon of both graphs. -/
theorem quot_mul_couponElem {q : Q.Point} {c : Fin P.graph.coupons}
    {γ' : Q.Track q (.inr (F.coupon c))} {p : P.Point} {γ : P.Track p (.inr c)} {a : G}
    (ha : GGraph.DiffersBy φ F.h F.g γ' γ a)
    (τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c)))))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) :
    quot φ (MappedGraph.image γ') τ' * (F.toUpright h h').couponElem (F.agree h h') φ (c := c)
      (follow (F.pull h') τ') τ = a * quot φ (MappedGraph.image γ) τ := by
  have hb : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 : ℝ)) ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hw : P.graph.copy (.inr c) = F.back (Q.graph.copy (.inr (F.coupon c))) :=
    Subtype.ext (F.toDiffeomorph.injective ((F.coupon_eq c hb).symm.trans
      (F.coe_back (Q.graph.copy (.inr (F.coupon c)))).symm))
  have key : ∀ {w : ↥P.graph.supportᶜ} (_ : P.graph.copy (.inr c) = w)
      (hy : P.map (P.graph.copy (.inr c)) = P.map w),
      ∃ δ : Path.Homotopic.Quotient p.1 w, GGraph.DiffersBy φ F.h F.g γ' δ a ∧
        MappedGraph.image γ = (MappedGraph.image δ).trans (along ((UprightGraph.ribbonMap h).comp
          ((UprightGraph.ofRibbonGraph h).couponFront c)) (s := (unitHalf, unitHalf))
            (t := (unitHalf, unitHalf)) hy rfl) := by
    rintro _ rfl hy
    exact ⟨γ, ha, ((congrArg (Path.Homotopic.Quotient.trans _) (along_self _ _)).trans
      (Path.Homotopic.Quotient.trans_refl _)).symm⟩
  obtain ⟨δ, hD, hδ⟩ := key hw
    ((F.toUpright h h').map_couponFront_eq (F.agree h h') c (unitHalf, unitHalf))
  rw [hδ, ← F.quot_follow P.rep Q.rep γ' δ hD]
  exact (quot_mul_between φ _ _ _ _ _).trans (quot_mul_trans φ _ _ _ _).symm

end FurtherTheorems.GraphHQFT.Refinement

end
