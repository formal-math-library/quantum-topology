/-
Upright graphs are not changed by turning coupons.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Straight

/-!
# Upright graphs and turned coupons

If no coupon is turned, the identity is an isomorphism from a coloured `G`-graph to the graph with
turned coupons.  This is the case if all arcs pass the coupons downwards.

## Main definitions

* `FurtherTheorems.GraphHQFT.toStraighten`: the identity as a map to the straightened graph.

## Main results

* `FurtherTheorems.GraphHQFT.isUprightAt_of_isUpright`, `isUpright_of_isUprightAt`: a graph with no end
  on the boundary is upright if its coupons are.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

theorem differsBy_back_left {P Q : MappedGraph X x} {T : Fin Q.graph.coupons → Bool}
    {hT : ∀ c, T c = true → ∀ top, (Q.graph.legs c top).length = 1}
    {q : (turnMapped Q T hT).Point} {y' : ↥(turnMapped Q T hT).graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 y'} {p : P.Point} {y : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 y} {a : G}
    (h : GGraph.DiffersBy φ (turnMapped Q T hT).rep P.rep γ' γ a) :
    GGraph.DiffersBy φ Q.rep P.rep (q := backPoint q) (γ'.map backMap) γ a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, Eq.trans ?_ he⟩
  induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
  rfl

section Graph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

theorem isUprightAt_of_isUpright (h : Γ.IsUpright) (c : Fin Γ.coupons) : IsUprightAt Γ c :=
  ⟨(h.2 c).1, (h.2 c).2, fun _ i => h.end_eq (List.get_mem _ i)⟩

theorem isUpright_of_isUprightAt (hΓ : ∀ r e, ∃ c top, (r, e) ∈ Γ.legs c top)
    (h : ∀ c, IsUprightAt Γ c) : Γ.IsUpright := by
  refine ⟨fun r e => ?_, fun c => ⟨(h c).1, (h c).2.1⟩⟩
  obtain ⟨c, top, hm⟩ := hΓ r e
  obtain ⟨i, hi⟩ := List.get_of_mem hm
  have he := (h c).2.2 top i
  rw [hi] at he
  obtain rfl : e = !top := he
  exact ⟨c, by rwa [Bool.not_not]⟩

theorem IsUprightAt.not_isUpsideDown {c : Fin Γ.coupons} (h : IsUprightAt Γ c) :
    ¬IsUpsideDown Γ c := fun h' => by
  have h₁ := h.2.2 false ⟨0, h.2.1⟩
  rw [(h' false).2] at h₁
  exact Bool.false_ne_true h₁

end Graph

/-- The identity carries a `G`-graph into the graph with no coupon turned. -/
def toTurnMapped (P : MappedGraph X x) (hT) :
    P.Embedding (turnMapped P (fun _ => false) hT) id where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  isPreserving := P.space.orientation.isPreserving_id
  arc := id
  coupon := id
  legs_eq c top := by cases top <;> exact (List.map_id _).symm
  arc_eq _ _ _ := rfl
  coupon_eq _ _ _ := rfl
  map_eq _ _ h := congrArg P.map (Subtype.ext h)

/-- The identity carries a coloured `G`-graph into the graph with no coupon turned. -/
def toTurn (P : ColouredMappedGraph S φ) (hT) (hs) : ColouredMappedGraph.Embedding P
    { turnMapped P.toMappedGraph (fun _ => false) hT with
      colouring := turnColouring P.colouring hs } id where
  toGraphEmbedding := toTurnMapped P.toMappedGraph hT
  iso γ' _ _ γ hr a ha := (ColouredMappedGraph.Embedding.refl P).iso (backTrack γ') γ hr a
    (differsBy_back_left ha)
  iso_left β γ' γ'' hγ _ _ γ hr a b hb ha hba :=
    (ColouredMappedGraph.Embedding.refl P).iso_left (backDetour β) (backTrack γ') (backTrack γ'')
      ((backDetour_trans_backTrack β γ').trans (congrArg backTrack hγ)) γ hr a b
      ((elem_backDetour φ β).trans hb) _ _
  iso_right γ' _ _ _ β γ γ'' hγ hr a b hb ha hab :=
    (ColouredMappedGraph.Embedding.refl P).iso_right (backTrack γ') β γ γ'' hγ hr a b hb _ _
  hom_natural {q p c} γ' γ a ha := by
    have ha' : GGraph.DiffersBy φ P.rep P.rep (backCoupon γ') γ a := by
      have h := differsBy_cast (differsBy_back_left ha) (copy_turn c) rfl
      rwa [Path.Homotopic.Quotient.cast_rfl_rfl] at h
    let E := ColouredMappedGraph.Embedding.refl P
    have hE {r' r : Fin P.graph.arcs} {q p : P.Point} {γ' δ' : P.Track q (.inl r')}
        {γ : P.Track p (.inl r)} (h' : γ' = δ') (hr : r' = r) (ha) (ha') :
        (E.iso γ' γ hr a ha).hom ≫ (S.action.F a).map (eqToHom rfl) =
          eqToHom (congrArg P.colouring.colour h') ≫ (E.iso δ' γ hr a ha').hom := by
      subst h'
      simp
    have hl (top : Bool) (i) : GGraph.DiffersBy φ P.rep P.rep
        (GGraph.leg (backCoupon γ') (false ^^ top) i) (GGraph.leg γ top (i.cast
          (RibbonGraph.length_of_eq_map ((toTurnMapped P.toMappedGraph hT).legs_eq c top)))) a := by
      cases top <;> exact MappedGraph.DiffersBy.leg E.toGraphEmbedding ha' _ i
    have hb (top : Bool) := (signedTensorIso_eqToHom (S.action.F a)
      (RibbonGraph.length_of_eq_map ((toTurnMapped P.toMappedGraph hT).legs_eq c top))
      (ε' := fun i => legEnd P.graph c (false ^^ top) i != top)
      (ε := fun i => legEnd P.graph c top i != top)
      (X := fun i => P.colouring.colour (GGraph.leg γ top i))
      (X' := fun i => P.colouring.colour (GGraph.leg γ top i))
      (fun i => congrArg (·.2 != top) (RibbonGraph.get_of_eq_map
        ((toTurnMapped P.toMappedGraph hT).legs_eq c top) i))
      (fun i => congrArg P.colouring.colour (backTrack_leg γ' top i)) (fun i => rfl)
      (f' := fun i => E.iso _ _ (congrArg Prod.fst (RibbonGraph.get_of_eq_map
        ((toTurnMapped P.toMappedGraph hT).legs_eq c top) i)) a (hl top i))
      (fun i => hE (backTrack_leg γ' top i)
        (congrArg Prod.fst (RibbonGraph.get_of_eq_map
          ((toTurnMapped P.toMappedGraph hT).legs_eq c top) i))
        (differsBy_back_left (MappedGraph.DiffersBy.leg (toTurnMapped P.toMappedGraph hT) ha top i))
        (hl top i))).symm
    have H := E.hom_natural (backCoupon γ') γ a ha'
    have key := square_comp (hb false) (square_comp H
      (square_inv (f := eqToIso (base_turn P.colouring.toPrecolouring γ' true))
        (f' := eqToIso rfl) (hb true)))
    refine key.trans (congrArg (fun f => _ ≫ (S.action.F a).map f) ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- The identity carries a coloured `G`-graph into the straightened graph if arcs pass no coupon
upwards. -/
def toStraighten (P : ColouredMappedGraph S φ) (h : ∀ c, ¬IsUpsideDown P.graph c) :
    P.Embedding (straighten P) id := by
  have key (T) (hT : T = fun _ => false) (hs) : ColouredMappedGraph.Embedding P
      { turnMapped P.toMappedGraph T fun c hc t => (hs c hc t).1 with
        colouring := turnColouring P.colouring hs } id := by
    subst hT
    exact toTurn P _ hs
  exact key _ (funext fun c => by classical exact decide_eq_false (h c)) _

end FurtherTheorems.GraphHQFT
