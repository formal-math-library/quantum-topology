/-
Coloured G-graphs made upright by turning coupons.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Part

/-!
# Coloured `G`-graphs with their coupons turned upright

The coupons with one arc on each base that passes upwards, like those that are inserted where an arc
crosses a surface upwards, are turned by half a turn.  Then the arcs pass them downwards.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsUpsideDown`, `IsUprightAt`: coupons that arcs pass upwards, downwards.
* `FurtherTheorems.GraphHQFT.straighten`: the graph with all coupons of the first kind turned.

## Main results

* `FurtherTheorems.GraphHQFT.isUprightAt_straighten`: the coupons of both kinds are upright then.
* `FurtherTheorems.GraphHQFT.isPart_straighten`, `colouringIso_straighten`: parts of a graph become
  parts of the straightened graph.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Graph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (c : Fin Γ.coupons)

/-- The coupon `c` has one arc on each base, which passes the coupon upwards. -/
def IsUpsideDown : Prop :=
  ∀ t, (Γ.legs c t).length = 1 ∧ ∀ i, ((Γ.legs c t).get i).2 = t

/-- The coupon `c` has as many arcs on each base, at least one, and they pass it downwards. -/
def IsUprightAt : Prop :=
  (Γ.legs c true).length = (Γ.legs c false).length ∧ 0 < (Γ.legs c false).length ∧
    ∀ t, ∀ i, ((Γ.legs c t).get i).2 = !t

open Classical in
/-- The coupons that arcs pass upwards. -/
def upsideDown : Bool :=
  decide (IsUpsideDown Γ c)

theorem isUpsideDown_of_eq {c : Fin Γ.coupons} (h : upsideDown Γ c = true) : IsUpsideDown Γ c := by
  classical exact of_decide_eq_true h

theorem length_of_upsideDown (c : Fin Γ.coupons) (h : upsideDown Γ c = true) (t : Bool) :
    (Γ.legs c t).length = 1 :=
  (isUpsideDown_of_eq Γ h t).1

/-- After the turns the coupons of both kinds are upright, and no others. -/
theorem isUprightAt_turn :
    IsUprightAt (turn Γ (upsideDown Γ) (length_of_upsideDown Γ)) c ↔
      IsUprightAt Γ c ∨ IsUpsideDown Γ c := by
  by_cases h : IsUpsideDown Γ c
  · have hT : upsideDown Γ c = true := by classical exact decide_eq_true h
    refine ⟨fun _ => .inr h, fun _ => ⟨?_, ?_, fun t i => ?_⟩⟩
    · exact (h _).1.trans (h _).1.symm
    · exact (h _).1 ▸ Nat.one_pos
    · refine ((h (upsideDown Γ c ^^ t)).2 i).trans ?_
      rw [hT, Bool.true_xor]
  · have hT : upsideDown Γ c = false := by classical exact decide_eq_false h
    have key (f : Bool → Bool) (hf : f = id) : ((Γ.legs c (f true)).length =
        (Γ.legs c (f false)).length ∧ 0 < (Γ.legs c (f false)).length ∧
          ∀ t, ∀ i, ((Γ.legs c (f t)).get i).2 = !t) ↔ IsUprightAt Γ c := by
      rw [hf]
      rfl
    exact (key _ (funext fun t => by rw [hT, Bool.false_xor]; rfl)).trans
      ⟨.inl, fun h' => h'.resolve_right h⟩

end Graph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The coloured `G`-graph `P` with the coupons that arcs pass upwards turned by half a turn. -/
def straighten (P : ColouredMappedGraph S φ) : ColouredMappedGraph S φ where
  toMappedGraph := turnMapped P.toMappedGraph (upsideDown P.graph) (length_of_upsideDown P.graph)
  colouring := turnColouring P.colouring fun _ => isUpsideDown_of_eq P.graph

/-- The coupons that arcs pass upwards or downwards are upright after the turns. -/
theorem isUprightAt_straighten (P : ColouredMappedGraph S φ) (c : Fin P.graph.coupons) :
    IsUprightAt (straighten P).graph c ↔ IsUprightAt P.graph c ∨ IsUpsideDown P.graph c :=
  isUprightAt_turn P.graph c

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

theorem upsideDown_eq (F : GGraph.IsPart P.rep Q.rep j arc coupon) :
    upsideDown P.graph = upsideDown Q.graph ∘ coupon := by
  classical
  refine funext fun c => decide_eq_decide.2 (forall_congr' fun t => ?_)
  rw [F.legs_eq c t]
  simp [Fin.forall_iff]

/-- A part of a coloured `G`-graph becomes a part of the straightened one. -/
theorem isPart_straighten (F : GGraph.IsPart P.rep Q.rep j arc coupon) :
    GGraph.IsPart (straighten P).rep (straighten Q).rep j arc coupon := by
  have key (T) (hT : T = upsideDown Q.graph ∘ coupon) (h) :
      GGraph.IsPart (turnMapped P.toMappedGraph T h).rep (straighten Q).rep j arc coupon := by
    subst hT
    exact isPart_turn (T := upsideDown Q.graph) h _ F
  exact key _ (upsideDown_eq F) _

/-- The colouring of the part of the straightened graph. -/
def colouringIso_straighten (F : GGraph.IsPart P.rep Q.rep j arc coupon)
    (w : F.ColouringIso P.colouring Q.colouring) :
    (isPart_straighten F).ColouringIso (straighten P).colouring (straighten Q).colouring := by
  have key (T) (hT : T = upsideDown Q.graph ∘ coupon) (h)
      (F' : GGraph.IsPart (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).rep
        (straighten Q).rep j arc coupon) :
      F'.ColouringIso (turnColouring P.colouring h) (straighten Q).colouring := by
    subst hT
    exact colouringIso_turn (T := upsideDown Q.graph) F w h _
  exact key _ (upsideDown_eq F) _ _

end FurtherTheorems.GraphHQFT
