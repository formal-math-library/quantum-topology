/-
Parts of coloured G-graphs with coupons turned by half a turn.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Colouring

/-!
# Parts of coloured `G`-graphs with turned coupons

If a map carries a coloured `G`-graph into another one, as the pieces of a glued graph or of a
disjoint union are, it also carries the graphs with turned coupons into each other.

## Main results

* `FurtherTheorems.GraphHQFT.isPart_turn`: the case of `G`-graphs.
* `FurtherTheorems.GraphHQFT.colouringIso_turn`: the isomorphism of the colourings.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT
variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {T : Fin Q.graph.coupons → Bool}
  {hT : ∀ c, T (coupon c) = true → ∀ top, (P.graph.legs c top).length = 1}
  {hT' : ∀ c, T c = true → ∀ top, (Q.graph.legs c top).length = 1}
  {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}

variable (hT hT') in
/-- If a map carries a `G`-graph into another one, it carries the turned graphs, too. -/
theorem isPart_turn (F : GGraph.IsPart P.rep Q.rep j arc coupon) :
    GGraph.IsPart (turnMapped P (T ∘ coupon) hT).rep (turnMapped Q T hT').rep j arc coupon :=
  ⟨fun c _ => F.1 c _, fun c _ hp => F.2.1 c (mapsTo_halfTurn _ hp), F.2.2.1, fun w w' hw =>
    F.2.2.2 (backMap w) (backMap w') hw⟩

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

theorem differsBy_back {q : (turnMapped Q T hT').Point}
    {y' : ↥(turnMapped Q T hT').graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 y'}
    {p : (turnMapped P (T ∘ coupon) hT).Point} {y : ↥(turnMapped P (T ∘ coupon) hT).graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 y} {a : G}
    (h : GGraph.DiffersBy φ (turnMapped Q T hT').rep (turnMapped P (T ∘ coupon) hT).rep γ' γ a) :
    GGraph.DiffersBy φ Q.rep P.rep (q := backPoint q) (p := backPoint p) (γ'.map backMap)
      (γ.map backMap) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, Eq.trans ?_ he⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

theorem differsBy_cast {P Q : GGraph X x} {g' : Q.mapClass.Rep} {g : P.mapClass.Rep} {q : Q.Point}
    {y' z' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 y'} {p : P.Point}
    {y z : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 y} {a : G}
    (h : GGraph.DiffersBy φ g' g γ' γ a) (h' : z' = y') (h'' : z = y) :
    GGraph.DiffersBy φ g' g (γ'.cast rfl h') (γ.cast rfl h'') a := by
  subst h' h''
  rwa [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]

theorem colouringIso_comp_eqToHom {F : GGraph.IsPart P.rep Q.rep j arc coupon}
    {u : Colouring S φ P.toGGraph} {v : Colouring S φ Q.toGGraph} (w : F.ColouringIso u v)
    {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' δ' : Q.Track q (.inl r')} {p : P.Point}
    {r : Fin P.graph.arcs} {γ δ : P.Track p (.inl r)} (h' : γ' = δ') (h : γ = δ) (hr : r' = arc r)
    (a : G) (ha ha') : (w.iso γ' γ hr a ha).hom ≫
        (S.action.F a).map (eqToHom (congrArg u.colour h)) =
      eqToHom (congrArg v.colour h') ≫ (w.iso δ' δ hr a ha').hom := by
  subst h h'
  simp

/-- If a map carries a coloured `G`-graph into another one, it carries the turned graphs, too. -/
def colouringIso_turn (F : GGraph.IsPart P.rep Q.rep j arc coupon)
    {u : Colouring S φ P.toGGraph} {v : Colouring S φ Q.toGGraph} (w : F.ColouringIso u v)
    (hs : ∀ c, T (coupon c) = true →
      ∀ t, (P.graph.legs c t).length = 1 ∧ ∀ i, legEnd P.graph c t i = t)
    (hs' : ∀ c, T c = true →
      ∀ t, (Q.graph.legs c t).length = 1 ∧ ∀ i, legEnd Q.graph c t i = t) :
    (isPart_turn hT hT' F).ColouringIso (turnColouring u hs) (turnColouring v hs') where
  iso γ' _ _ γ hr a ha := w.iso (backTrack γ') (backTrack γ) hr a (differsBy_back ha)
  iso_detour β γ' γ'' hγ _ _ γ hr a b hb ha hba :=
    w.iso_detour (backDetour β) (backTrack γ') (backTrack γ'')
      ((backDetour_trans_backTrack β γ').trans (congrArg backTrack hγ)) (backTrack γ) hr a b
      ((elem_backDetour φ β).trans hb) _ _
  iso_detour' γ' _ _ _ β γ γ'' hγ hr a b hb ha hab :=
    w.iso_detour' (backTrack γ') (backDetour β) (backTrack γ) (backTrack γ'')
      ((backDetour_trans_backTrack β γ).trans (congrArg backTrack hγ)) hr a b
      ((elem_backDetour φ β).trans hb) _ _
  hom_comp {q p c} γ' γ a ha := by
    have hl (b : Bool) := F.legs_eq c b
    have ha' : GGraph.DiffersBy φ Q.rep P.rep (backCoupon γ') (backCoupon γ) a :=
      differsBy_cast (differsBy_back ha) _ _
    have hb (top : Bool) := (signedTensorIso_eqToHom (S.action.F a)
      (RibbonGraph.length_of_eq_map (hl (T (coupon c) ^^ top)))
      (ε' := fun i => legEnd Q.graph (coupon c) (T (coupon c) ^^ top) i != top)
      (ε := fun i => legEnd P.graph c (T (coupon c) ^^ top) i != top)
      (fun i => congrArg (·.2 != top) (RibbonGraph.get_of_eq_map (hl _) i))
      (fun i => congrArg v.colour (backTrack_leg γ' top i))
      (fun i => congrArg u.colour (backTrack_leg γ top i))
      fun i => colouringIso_comp_eqToHom w (backTrack_leg γ' top i) (backTrack_leg γ top _)
        (congrArg Prod.fst (RibbonGraph.get_of_eq_map (hl _) i)) a
        (differsBy_back ((isPart_turn hT hT' F).differsBy_leg ha top i))
        (F.differsBy_leg ha' _ i)).symm
    have H := turnHom_natural (S.action.F a) (ε := legEnd P.graph c)
      (X := legColour u.toPrecolouring (backCoupon γ)) (δ := legEnd Q.graph (coupon c))
      (Y := legColour v.toPrecolouring (backCoupon γ'))
      (fun b => RibbonGraph.length_of_eq_map (hl b))
      (fun b i => congrArg Prod.snd (RibbonGraph.get_of_eq_map (hl b) i))
      (fun b i => w.iso (GGraph.leg (backCoupon γ') b i) (GGraph.leg (backCoupon γ) b _)
        (congrArg Prod.fst (RibbonGraph.get_of_eq_map (hl b) i)) a (F.differsBy_leg ha' b i))
      (w.hom_comp (backCoupon γ') (backCoupon γ) a ha') (T (coupon c)) (hs c) (hs' (coupon c))
    exact square_comp (hb false) (square_comp H
      (square_inv (f := eqToIso (base_turn v.toPrecolouring γ' true))
        (f' := eqToIso (base_turn u.toPrecolouring γ true)) (hb true)))

end FurtherTheorems.GraphHQFT
