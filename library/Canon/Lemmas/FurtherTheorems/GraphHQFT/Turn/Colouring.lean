/-
Coloured G-graphs some of whose coupons are turned by half a turn.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Graph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Hom

/-!
# Coloured `G`-graphs with turned coupons

If a coupon with one arc on each base, which passes upwards, is turned by half a turn, the graph
keeps its points, its tracks and the colours of its arcs.  The coupon carried a morphism between
the duals of two colours, and the turned one carries the mate of this morphism.

## Main definitions

* `FurtherTheorems.GraphHQFT.turnMapped`: a `G`-graph with some coupons turned.
* `FurtherTheorems.GraphHQFT.backTrack`, `backCoupon`: its tracks as tracks of the graph.
* `FurtherTheorems.GraphHQFT.turnColouring`: the colouring of the graph with turned coupons.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT CategoryTheory MonoidalCategory TensorCat
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Mapped

variable (P : MappedGraph X x) (T : Fin P.graph.coupons → Bool)
  (hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1)

/-- The `G`-graph `P` with the coupons in `T` turned by half a turn. -/
def turnMapped : MappedGraph X x where
  space := P.space
  graph := turn P.graph T hT
  points := P.points
  point_mem p hp := by
    rw [support_turn]
    exact P.point_mem p hp
  existsUnique_point w hw := P.existsUnique_point w (support_turn P.graph T hT ▸ hw)
  map := P.map.comp ⟨complement P.graph T hT, (complement P.graph T hT).continuous⟩
  map_basepoint p hp := P.map_basepoint _ hp
  mapClass := .mk ⟨P.map.comp ⟨complement P.graph T hT, (complement P.graph T hT).continuous⟩,
    fun p hp => P.map_basepoint _ hp⟩
  mk_map := rfl

variable {P T hT}

/-- A point off the turned graph is one off the graph. -/
def backMap : C(↥(turnMapped P T hT).graph.supportᶜ, ↥P.graph.supportᶜ) :=
  ⟨complement P.graph T hT, (complement P.graph T hT).continuous⟩

/-- A base point of the turned graph is one of the graph. -/
def backPoint (p : (turnMapped P T hT).Point) : P.Point :=
  ⟨backMap p.1, p.2⟩

/-- A detour off the turned graph is one off the graph. -/
def backDetour {p q : (turnMapped P T hT).Point} (β : (turnMapped P T hT).Detour p q) :
    P.Detour (backPoint p) (backPoint q) :=
  β.map backMap

/-- A track of an arc of the turned graph is one of the graph. -/
def backTrack {p : (turnMapped P T hT).Point} {r : Fin P.graph.arcs}
    (γ : (turnMapped P T hT).Track p (.inl r)) : P.Track (backPoint p) (.inl r) :=
  γ.map backMap

theorem copy_turn (c : Fin P.graph.coupons) : P.graph.copy (.inr c) =
    backMap ((turnMapped P T hT).graph.copy (.inr c)) := by
  refine Subtype.ext (congrArg (P.graph.coupon c) (a₂ := halfTurn (T c) (1 / 2, 1 / 2, 1)) ?_)
  cases T c
  · rfl
  · refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> norm_num [halfTurn, subBox, RibbonGraph.centre]

/-- A track of a coupon of the turned graph is one of the graph. -/
def backCoupon {p : (turnMapped P T hT).Point} {c : Fin P.graph.coupons}
    (γ : (turnMapped P T hT).Track p (.inr c)) : P.Track (backPoint p) (.inr c) :=
  (γ.map backMap).cast rfl (copy_turn c)

theorem quotientMap_trans {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {p q w : Y} (β : Path.Homotopic.Quotient p q) (γ : Path.Homotopic.Quotient q w) :
    (β.trans γ).map f = (β.map f).trans (γ.map f) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _)

theorem quotientMap_symm {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z))
    {p w : Y} (γ : Path.Homotopic.Quotient p w) : γ.symm.map f = (γ.map f).symm := by
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  rfl

theorem backDetour_trans_backTrack {p q : (turnMapped P T hT).Point} {r : Fin P.graph.arcs}
    (β : (turnMapped P T hT).Detour p q) (γ : (turnMapped P T hT).Track q (.inl r)) :
    (backDetour β).trans (backTrack γ) = backTrack (p := p) (β.trans γ) :=
  (quotientMap_trans _ _ _).symm

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem elem_backDetour {p q : (turnMapped P T hT).Point} (β : (turnMapped P T hT).Detour p q) :
    GGraph.elem φ (backDetour β) = GGraph.elem φ β := by
  rw [MappedGraph.elem_eq, MappedGraph.elem_eq]
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  rfl

theorem degree_backTrack {p : (turnMapped P T hT).Point} {r : Fin P.graph.arcs}
    (γ : (turnMapped P T hT).Track p (.inl r)) :
    GGraph.degree φ (backTrack γ) = GGraph.degree φ γ := by
  refine Eq.trans (congrArg (GGraph.elem φ) ?_) (elem_backDetour φ (p := p) (q := p)
    ((γ.trans (.mk ((turnMapped P T hT).graph.meridian r))).trans γ.symm))
  have h : backTrack (p := p) ((γ.trans (.mk ((turnMapped P T hT).graph.meridian r)))) =
      (backTrack γ).trans (.mk (P.graph.meridian r)) := quotientMap_trans _ _ _
  refine Eq.trans ?_ (quotientMap_trans backMap _ _).symm
  exact congrArg₂ Path.Homotopic.Quotient.trans h.symm (quotientMap_symm backMap γ).symm

theorem backTrack_leg {p : (turnMapped P T hT).Point} {c : Fin P.graph.coupons}
    (γ : (turnMapped P T hT).Track p (.inr c)) (top : Bool)
    (i : Fin ((turnMapped P T hT).graph.legs c top).length) :
    backTrack (GGraph.leg γ top i) = GGraph.leg (backCoupon γ) (T c ^^ top) i := by
  have h := cast_trans (copy_turn (hT := hT) c) rfl (γ.map backMap)
    (((turnMapped P T hT).graph.legPath c top i).map backMap.continuous)
    (P.graph.legPath c (T c ^^ top) i)
    fun s => Subtype.ext (legPath_turn P.graph T hT c top i s).symm
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h
  exact (quotientMap_trans backMap _ _).trans h.symm

end Mapped

section Colouring

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {P : MappedGraph X x} (T : Fin P.graph.coupons → Bool)
  (hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1)

/-- The colours of the arcs of the turned graph are those of the graph. -/
def turnPrecolouring (u : Precolouring S φ P.toGGraph) :
    Precolouring S φ (turnMapped P T hT).toGGraph where
  colour {_ _} γ := u.colour (backTrack γ)
  colour_mem {_ _} γ := degree_backTrack φ γ ▸ u.colour_mem (backTrack γ)
  iso {_ _ _} β γ γ' hγ a ha := u.iso (backDetour β) (backTrack γ) (backTrack γ')
    ((backDetour_trans_backTrack β γ).trans (congrArg backTrack hγ)) a
    ((elem_backDetour φ β).trans ha)
  iso_refl {_ _} γ _ _ := u.iso_refl (backTrack γ) _ _
  iso_trans {p q q' _} β δ γ γ' γ'' a b hβ hδ hβδ ha hb hab := by
    have h : backDetour (p := p) (q := q') (β.trans δ) = (backDetour β).trans (backDetour δ) :=
      quotientMap_trans _ _ _
    have key := u.iso_trans (backDetour β) (backDetour δ) (backTrack γ) (backTrack γ')
      (backTrack γ'') a b ((backDetour_trans_backTrack β γ').trans (congrArg backTrack hβ))
      ((backDetour_trans_backTrack δ γ).trans (congrArg backTrack hδ))
      (h ▸ (backDetour_trans_backTrack (β.trans δ) γ).trans (congrArg backTrack hβδ))
      ((elem_backDetour φ β).trans ha) ((elem_backDetour φ δ).trans hb)
      (h ▸ (elem_backDetour φ (p := p) (q := q') (β.trans δ)).trans hab)
    refine Eq.trans ?_ key
    congr 1

variable [RightRigidCategory C] {T hT}

section Base

variable (u : Precolouring S φ P.toGGraph) {p q : (turnMapped P T hT).Point}
  {c : Fin P.graph.coupons}

/-- The end with which an arc is attached to a base of a coupon. -/
abbrev legEnd (Γ : RibbonGraph P.space) (c : Fin Γ.coupons) (b : Bool)
    (i : Fin (Γ.legs c b).length) : Bool :=
  ((Γ.legs c b).get i).2

/-- The colours of the arcs on the bases of a coupon. -/
abbrev legColour {p : P.Point} (γ : P.Track p (.inr c)) (b : Bool)
    (i : Fin (P.graph.legs c b).length) : C :=
  u.colour (GGraph.leg γ b i)

/-- The object of a base of a turned coupon is that of the other base, with other signs. -/
theorem base_turn (γ : (turnMapped P T hT).Track p (.inr c)) (top : Bool) :
    (turnPrecolouring T hT u).base γ top =
      baseTensor (legEnd P.graph c) (legColour u (backCoupon γ)) (T c ^^ top) top :=
  congrArg (signedTensor _) (funext fun i => congrArg u.colour (backTrack_leg γ top i))

variable (β : (turnMapped P T hT).Detour p q) (γ : (turnMapped P T hT).Track q (.inr c))
  (γ' : (turnMapped P T hT).Track p (.inr c)) (hγ : β.trans γ = γ') (a : G)
  (ha : GGraph.elem φ β = a)

omit [RightRigidCategory C] in
include hγ in
theorem backDetour_trans_backCoupon :
    (backDetour β).trans (backCoupon γ) = backCoupon γ' := by
  subst hγ
  exact MappedGraph.map_trans_cast _ _ _ _

omit [RightRigidCategory C] in
theorem iso_comp_eqToHom {P : GGraph X x} (u : Precolouring S φ P) {p q : P.Point}
    {r : Fin P.graph.arcs} (β : P.Detour p q) {γ δ : P.Track q (.inl r)}
    {γ' δ' : P.Track p (.inl r)} (h : γ = δ) (h' : γ' = δ') (hγ : β.trans γ = γ')
    (hδ : β.trans δ = δ') (a : G) (ha : GGraph.elem φ β = a) :
    (u.iso β γ γ' hγ a ha).hom ≫ (S.action.F a).map (eqToHom (congrArg u.colour h)) =
      eqToHom (congrArg u.colour h') ≫ (u.iso β δ δ' hδ a ha).hom := by
  subst h h'
  simp

/-- The isomorphisms of the objects of the bases for a detour. -/
theorem baseIso_turn (top : Bool) :
    eqToHom (base_turn u γ' top) ≫ (baseTensorIso (S.action.F a) (fun _ => rfl) (fun _ _ => rfl)
        (fun b i => u.iso (backDetour β) (GGraph.leg (backCoupon γ) b i)
          (GGraph.leg (backCoupon γ') b i) (by
            rw [GGraph.trans_leg, backDetour_trans_backCoupon β γ γ' hγ]) a
          ((elem_backDetour φ β).trans ha)) (T c ^^ top) top).hom =
      ((turnPrecolouring T hT u).baseIso β γ γ' hγ a ha top).hom ≫
        (S.action.F a).map (eqToHom (base_turn u γ top)) :=
  (signedTensorIso_eqToHom (S.action.F a) rfl (fun _ => rfl)
    (fun i => congrArg u.colour (backTrack_leg γ' top i))
    (fun i => congrArg u.colour (backTrack_leg γ top i))
    fun i => iso_comp_eqToHom u _ (backTrack_leg γ top i) (backTrack_leg γ' top i) _ _ _ _).symm

end Base

/-- The colouring of the graph with turned coupons: the colours of the arcs stay, and the morphisms
of the turned coupons are replaced by their mates. -/
def turnColouring (u : Colouring S φ P.toGGraph)
    (hs : ∀ c, T c = true → ∀ t, (P.graph.legs c t).length = 1 ∧ ∀ i, legEnd P.graph c t i = t) :
    Colouring S φ (turnMapped P T hT).toGGraph where
  toPrecolouring := turnPrecolouring T hT u.toPrecolouring
  hom {_ c} γ := eqToHom (base_turn u.toPrecolouring γ false) ≫
    turnHom (ε := legEnd P.graph c) (X := legColour u.toPrecolouring (backCoupon γ))
      (u.hom (backCoupon γ)) (T c) (hs c) ≫
    eqToHom (base_turn u.toPrecolouring γ true).symm
  hom_natural {_ _ _} β γ γ' hγ a ha :=
    square_comp (baseIso_turn u.toPrecolouring β γ γ' hγ a ha false)
      (square_comp (turnHom_natural (S.action.F a) (fun _ => rfl) (fun _ _ => rfl) _
        (u.hom_natural (backDetour β) (backCoupon γ) (backCoupon γ')
          (backDetour_trans_backCoupon β γ γ' hγ) a ((elem_backDetour φ β).trans ha)) _ _ _)
        (square_inv (f := eqToIso (base_turn u.toPrecolouring γ' true))
          (f' := eqToIso (base_turn u.toPrecolouring γ true))
          (baseIso_turn u.toPrecolouring β γ γ' hγ a ha true)))

end Colouring

end FurtherTheorems.GraphHQFT
