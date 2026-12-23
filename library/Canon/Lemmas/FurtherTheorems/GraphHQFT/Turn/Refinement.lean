/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Refinement
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Turn.Inserted

/-!
# Refinements of coloured cobordisms with turned coupons

If a coloured cobordism is a refinement of another one, it is so, too, after the coupons that arcs
pass upwards have been turned in both.

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.turn`: the refinement of the turned `G`-graphs.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.turn`: the isomorphism of the colourings.

## Main results

* `FurtherTheorems.GraphHQFT.GraphCobordism.IsRefinement.straightened`: the case of cobordisms.
* `FurtherTheorems.GraphHQFT.GraphCobordism.IsRefinement.isStraight_iff`: arcs pass the coupons in one
  direction in a refinement if and only if they do so in the given cobordism.
-/

open Set RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

section Rep

variable {P : MappedGraph X x} {T : Fin P.graph.coupons → Bool}
  {hT : ∀ c, T c = true → ∀ top, (P.graph.legs c top).length = 1}

/-- A map in the class of a `G`-graph as one in the class of the turned graph. -/
def turnRep (g : P.mapClass.Rep) : (turnMapped P T hT).mapClass.Rep :=
  ⟨⟨g.1.1.comp backMap, fun p hp => g.1.2 (backMap p) hp⟩, by
    have h := congrArg (HQFT.BasedMap.HomotopyClass.comap (backMap (T := T) (hT := hT))
      (S := Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) (fun _ hp => hp))
      (g.2.trans P.mk_map.symm)
    exact h⟩

end Rep

open FieldTheoryResults.SurgeryHQFT (box)

/-- Where a coupon in an arc is turned, the arc runs on in it from the other base. -/
theorem joint_not (e : Bool) (s t z : ℝ) :
    halfTurn true (joint 1 0 (!e) false s t z) =
      joint 1 0 e false s (t + bif e then 1 / 3 else -1 / 3) z := by
  rw [joint_halfTurn true (fun _ => ⟨rfl, rfl⟩)]
  cases e <;> refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [joint, level] <;> ring

/-- An inserted coupon that is turned continues the arc as well. -/
theorem IsInserted.turn {P Q : GGraph X x} {j : P.space.W → Q.space.W}
    {r : Fin P.graph.arcs} {e : Bool} {c : Fin Q.graph.coupons}
    (h : IsInserted j (r, e) c false (Icc 0 1)) {s t z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : (joint 1 0 (!e) false s t 0).2.1 ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∃ t' ∈ Icc (0 : ℝ) 1, Q.graph.coupon c (halfTurn true (joint 1 0 (!e) false s t z)) =
      j (P.graph.arc r (s, t', z)) := by
  rw [joint_not]
  refine h s hs _ ?_ z hz
  rw [← joint_not]
  exact ⟨by simpa [halfTurn, subBox] using ht.2, by simpa [halfTurn, subBox] using ht.1⟩

variable {P Q : MappedGraph X x} {T : Fin Q.graph.coupons → Bool}
  (F : Refinement P.toGGraph Q.toGGraph)
  (hT : ∀ c, T (F.coupon c) = true → ∀ top, (P.graph.legs c top).length = 1)
  (hT' : ∀ c, T c = true → ∀ top, (Q.graph.legs c top).length = 1)

/-- A refinement of a `G`-graph after coupons have been turned in both graphs. -/
def Refinement.turn : Refinement (turnMapped P (T ∘ F.coupon) hT).toGGraph
    (turnMapped Q T hT').toGGraph where
  toIso := F.toIso
  mapsTo_support := by
    have h := F.mapsTo_support
    rw [← support_turn P.graph (T ∘ F.coupon) hT, ← support_turn Q.graph T hT'] at h
    exact h
  g := turnRep F.g
  h := turnRep F.h
  map_eq w w' hw := F.map_eq (backMap w) (backMap w') hw
  arc := F.arc
  arc_eq := F.arc_eq
  coupon := F.coupon
  coupon_eq c _ hp := F.coupon_eq c (mapsTo_halfTurn _ hp)
  legs_eq c top := F.legs_eq c (T (F.coupon c) ^^ top)
  inserted c hc := by
    obtain ⟨r₀, r₁, e, h₀, h₁, hr, hI⟩ := F.inserted c hc
    rcases hb : T c with _ | _
    · refine ⟨r₀, r₁, e, ?_, ?_, hr, fun s hs t ht z hz => ?_⟩
      · exact (congrArg (fun b => Q.graph.legs c (b ^^ false)) hb).trans h₀
      · exact (congrArg (fun b => Q.graph.legs c (b ^^ true)) hb).trans h₁
      · obtain ⟨t', ht', h⟩ := hI s hs t ht z hz
        exact ⟨t', ht', (congrArg (fun b => Q.graph.coupon c (halfTurn b _)) hb).trans h⟩
    · refine ⟨r₁, r₀, !e, ?_, ?_, hr.symm, fun s hs t ht z hz => ?_⟩
      · exact (congrArg (fun b => Q.graph.legs c (b ^^ false)) hb).trans h₁
      · exact (congrArg (fun b => Q.graph.legs c (b ^^ true)) hb).trans
          (h₀.trans (congrArg (fun b => [(r₀, b)]) (Bool.not_not e).symm))
      · obtain ⟨t', ht', h⟩ := hI.turn hs ht hz
        exact ⟨t', ht', (congrArg (fun b => Q.graph.coupon c (halfTurn b _)) hb).trans
          (h.trans (congrArg (fun r => F.toDiffeomorph (P.graph.arc r _)) hr))⟩

variable {F hT hT'}

/-- Classes of paths that differ by an element off the turned graphs do so off the graphs. -/
theorem differsBy_turnRep {q : (turnMapped Q T hT').Point}
    {y' : ↥(turnMapped Q T hT').graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 y'}
    {p : (turnMapped P (T ∘ F.coupon) hT).Point}
    {y : ↥(turnMapped P (T ∘ F.coupon) hT).graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 y}
    {a : G} (h : GGraph.DiffersBy φ (turnRep F.h) (turnRep F.g) γ' γ a) :
    GGraph.DiffersBy φ F.h F.g (q := backPoint q) (p := backPoint p) (γ'.map backMap)
      (γ.map backMap) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, Eq.trans ?_ he⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  induction γ' using Path.Homotopic.Quotient.ind with | mk γ' =>
  rfl

namespace Refinement

/-- A track off the turned graphs that follows an arc does so off the graphs. -/
theorem Follows.back {q : (turnMapped Q T hT').Point} {r' : Fin Q.graph.arcs}
    {γ' : (turnMapped Q T hT').Track q (.inl r')} {p : (turnMapped P (T ∘ F.coupon) hT).Point}
    {r : Fin P.graph.arcs} {γ : (turnMapped P (T ∘ F.coupon) hT).Track p (.inl r)} {a : G}
    (h : (F.turn hT hT').Follows φ γ' γ a) :
    F.Follows φ (backTrack γ') (backTrack γ) a := by
  obtain ⟨e, δ, he, hδ, ha⟩ := h
  refine ⟨e, δ.map backMap, he, ?_, differsBy_turnRep ha⟩
  subst hδ
  exact (quotientMap_trans backMap δ (.mk ((turnMapped P (T ∘ F.coupon) hT).graph.copyPath
    (.inl r) e RibbonGraph.centre))).symm

/-- A track of a turned coupon that follows an arc is one of the coupon. -/
theorem Follows.backCoupon {q : (turnMapped Q T hT').Point} {c : Fin Q.graph.coupons}
    {γ' : (turnMapped Q T hT').Track q (.inr c)} {p : (turnMapped P (T ∘ F.coupon) hT).Point}
    {r : Fin P.graph.arcs} {γ : (turnMapped P (T ∘ F.coupon) hT).Track p (.inl r)} {a : G}
    (h : (F.turn hT hT').Follows φ γ' γ a) :
    F.Follows φ (GraphHQFT.backCoupon γ') (backTrack γ) a := by
  obtain ⟨e, δ, he, hδ, ha⟩ := h
  refine ⟨e, δ.map backMap, (congrArg Subtype.val (copy_turn (hT := hT') c)).trans he, ?_, ?_⟩
  · subst hδ
    exact (quotientMap_trans backMap δ (.mk ((turnMapped P (T ∘ F.coupon) hT).graph.copyPath
      (.inl r) e RibbonGraph.centre))).symm
  · exact (congrArg (GGraph.DiffersBy φ F.h F.g (p := backPoint p) (GraphHQFT.backCoupon γ') · a)
      (Path.Homotopic.Quotient.cast_rfl_rfl (δ.map backMap))).mp
        (differsBy_cast (differsBy_turnRep ha) (copy_turn (hT := hT') c) rfl)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {u : Colouring S φ P.toGGraph} {v : Colouring S φ Q.toGGraph}

/-- The isomorphisms of the colours are compatible with equalities of tracks. -/
theorem iso_comp_eqToHom (Φ : F.ColouringIso u v) {q : Q.Point} {r' : Fin Q.graph.arcs}
    {γ' δ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs} {γ δ : P.Track p (.inl r)}
    (h' : γ' = δ') (h : γ = δ) (a : G) (ha ha') : (Φ.iso γ' γ a ha).hom ≫
        (S.action.F a).map (eqToHom (congrArg u.colour h)) =
      eqToHom (congrArg v.colour h') ≫ (Φ.iso δ' δ a ha').hom := by
  subst h h'
  simp

/-- The isomorphisms of the colours are compatible with an equality of tracks in the refinement. -/
theorem eqToIso_trans_iso (Φ : F.ColouringIso u v) {q : Q.Point} {r' : Fin Q.graph.arcs}
    {γ' δ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)}
    (h : γ' = δ') (a : G) (ha ha') :
    eqToIso (congrArg v.colour h) ≪≫ Φ.iso δ' γ a ha' = Φ.iso γ' γ a ha := by
  subst h
  exact Iso.refl_trans _

/-- Arcs are attached to a coupon with the same ends in a refinement. -/
theorem legEnd_eq (F : Refinement P.toGGraph Q.toGGraph) (c : Fin P.graph.coupons) (b : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) b).length) :
    legEnd Q.graph (F.coupon c) b i = legEnd P.graph c b (i.cast (F.length_legs c b)) :=
  (congrArg Prod.snd (RibbonGraph.get_of_eq_map (F.legs_eq c b) (i.cast (F.length_legs c b)))).symm

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Isomorphisms through a third object are inverted by exchanging the two bases. -/
theorem turnIso_trans_symm {n : Bool → ℕ} {X : ∀ b, Fin (n b) → C} {Z : C} (h : n false = n true)
    (g : ∀ b i, X b i ≅ Z) : ∀ (b : Bool) (h' : n (b ^^ false) = n (b ^^ true)) (i),
      turnIso h (fun i => g false i ≪≫ (g true (i.cast h)).symm) b h' i =
        g (b ^^ false) i ≪≫ (g (b ^^ true) (i.cast h')).symm
  | false, _, _ => rfl
  | true, _, _ => rfl

/-- The isomorphism of the colourings of the turned graphs. -/
def ColouringIso.turn (Φ : F.ColouringIso u v)
    (hs : ∀ c, T (F.coupon c) = true →
      ∀ t, (P.graph.legs c t).length = 1 ∧ ∀ i, legEnd P.graph c t i = t)
    (hs' : ∀ c, T c = true →
      ∀ t, (Q.graph.legs c t).length = 1 ∧ ∀ i, legEnd Q.graph c t i = t) :
    (F.turn hT hT').ColouringIso (turnColouring u hs) (turnColouring v hs') where
  iso γ' _ _ γ a ha := Φ.iso (backTrack γ') (backTrack γ) a ha.back
  iso_detour β γ' γ'' hγ _ _ γ a b hb ha hba :=
    Φ.iso_detour (backDetour β) (backTrack γ') (backTrack γ'')
      ((backDetour_trans_backTrack β γ').trans (congrArg backTrack hγ)) (backTrack γ) a b
      ((elem_backDetour φ β).trans hb) _ _
  iso_detour' γ' _ _ _ β γ γ'' hγ a b hb ha hab :=
    Φ.iso_detour' (backTrack γ') (backDetour β) (backTrack γ) (backTrack γ'')
      ((backDetour_trans_backTrack β γ).trans (congrArg backTrack hγ)) a b
      ((elem_backDetour φ β).trans hb) _ _
  hom_comp {q p c} γ' γ a ha := by
    have ha' : GGraph.DiffersBy φ F.h F.g (backCoupon γ') (backCoupon γ) a :=
      differsBy_cast (differsBy_turnRep ha) _ _
    have hb (top : Bool) := (signedTensorIso_eqToHom (S.action.F a)
      (F.length_legs c (T (F.coupon c) ^^ top))
      (ε' := fun i => legEnd Q.graph (F.coupon c) (T (F.coupon c) ^^ top) i != top)
      (ε := fun i => legEnd P.graph c (T (F.coupon c) ^^ top) i != top)
      (fun i => congrArg (· != top) (F.legEnd_eq c _ i))
      (fun i => congrArg v.colour (backTrack_leg γ' top i))
      (fun i => congrArg u.colour (backTrack_leg γ top i))
      fun i => iso_comp_eqToHom Φ (backTrack_leg γ' top i) (backTrack_leg γ top _) a
        ((F.turn hT hT').follows_leg ha top i).back (F.follows_leg ha' _ i)).symm
    have H := turnHom_natural (S.action.F a) (ε := legEnd P.graph c)
      (X := legColour u.toPrecolouring (backCoupon γ)) (δ := legEnd Q.graph (F.coupon c))
      (Y := legColour v.toPrecolouring (backCoupon γ'))
      (F.length_legs c) (F.legEnd_eq c)
      (fun b i => Φ.iso (GGraph.leg (backCoupon γ') b i) (GGraph.leg (backCoupon γ) b _) a
        (F.follows_leg ha' b i))
      (Φ.hom_comp (backCoupon γ') (backCoupon γ) a ha') (T (F.coupon c)) (hs c)
      (hs' (F.coupon c))
    exact square_comp (hb false) (square_comp H
      (square_inv (f := eqToIso (base_turn v.toPrecolouring γ' true))
        (f' := eqToIso (base_turn u.toPrecolouring γ true)) (hb true)))
  hom_inserted {q c} hc γ' p r γ a ha := by
    obtain ⟨e, h⟩ : ∃ e : Bool, ∀ b, (Q.graph.legs c b).length = 1 ∧
        ∀ i, legEnd Q.graph c b i = (e ^^ b) := by
      obtain ⟨r₀, r₁, e, h₀, h₁, -⟩ := F.inserted c hc
      refine ⟨e, fun b => ?_⟩
      obtain ⟨r, hr⟩ : ∃ r, Q.graph.legs c b = [(r, e ^^ b)] := by
        cases b
        exacts [⟨r₀, h₀.trans (by rw [Bool.xor_false])⟩, ⟨r₁, h₁.trans (by rw [Bool.xor_true])⟩]
      simp [legEnd, hr]
    have hc' := (h false).1.trans (h true).1.symm
    have h' := (h (T c ^^ false)).1.trans (h (T c ^^ true)).1.symm
    have ha' (b : Bool) (i) := F.follows_leg_of_notMem hc ha.backCoupon b i
    refine (hom_turnColouring v hs' γ' hc' (fun i => ?_) _
      (Φ.hom_inserted hc (backCoupon γ') (backTrack γ) a ha.backCoupon) h' fun i => ?_).trans
        (congrArg (fun f => (signedTensorIso (𝟭 C) h' _ f).hom) (funext fun i => ?_))
    · rw [(h _).2, (h _).2]
      cases e <;> rfl
    · rw [(h _).2, (h _).2]
      cases e <;> cases T c <;> rfl
    · rw [turnIso_trans_symm hc' (fun b i => Φ.iso (GGraph.leg (backCoupon γ') b i) (backTrack γ) a
        (ha' b i)) (T c) h' i]
      have aux {A A' B B' D : C} (e : A ≅ A') (f : A' ≅ D) (e' : B ≅ B') (f' : B' ≅ D) :
          e ≪≫ (f ≪≫ f'.symm) ≪≫ e'.symm = (e ≪≫ f) ≪≫ (e' ≪≫ f').symm := by
        ext
        simp
      have hb (b : Bool) (i) := eqToIso_trans_iso Φ (backTrack_leg γ' b i) a
        ((F.turn hT hT').follows_leg_of_notMem hc ha b i).back (ha' _ i)
      exact (aux _ _ _ _).trans (congrArg₂ (fun f g => f ≪≫ Iso.symm g) (hb false i) (hb true _))

/-- Coupons are turned in a refinement if they are turned in the graph. -/
theorem upsideDown_eq {P Q : GGraph X x} (F : Refinement P Q) :
    upsideDown P.graph = upsideDown Q.graph ∘ F.coupon := by
  classical
  refine funext fun c => decide_eq_decide.2 (forall_congr' fun t => ?_)
  rw [F.legs_eq c t]
  simp [Fin.forall_iff]

/-- Arcs pass a coupon downwards in a refinement if they do so in the graph. -/
theorem isUprightAt_iff {P Q : GGraph X x} (F : Refinement P Q) (c : Fin P.graph.coupons) :
    IsUprightAt P.graph c ↔ IsUprightAt Q.graph (F.coupon c) := by
  simp [IsUprightAt, F.legs_eq c, Fin.forall_iff]

/-- Arcs pass an inserted coupon downwards or upwards. -/
theorem isUprightAt_or_isUpsideDown {P Q : GGraph X x} (F : Refinement P Q)
    {c : Fin Q.graph.coupons} (hc : c ∉ range F.coupon) :
    IsUprightAt Q.graph c ∨ IsUpsideDown Q.graph c := by
  obtain ⟨r₀, r₁, e, h₀, h₁, -⟩ := F.inserted c hc
  cases e
  · exact .inr (by simp [IsUpsideDown, h₀, h₁])
  · exact .inl (by simp [IsUprightAt, h₀, h₁])

/-- A refinement of a coloured `G`-graph gives one of the straightened graph, with the same
isomorphisms of the colours. -/
theorem exists_straighten {P Q : ColouredMappedGraph S φ} (F : Refinement P.toGGraph Q.toGGraph)
    (Φ : F.ColouringIso P.colouring Q.colouring) :
    ∃ (F' : Refinement (straighten P).toGGraph (straighten Q).toGGraph)
      (Φ' : F'.ColouringIso (straighten P).colouring (straighten Q).colouring),
      (∀ w, F'.toDiffeomorph w = F.toDiffeomorph w) ∧
      ∀ {q : (straighten Q).Point} {r'} (γ' : (straighten Q).Track q (.inl r'))
        {p : (straighten P).Point} {r} (γ : (straighten P).Track p (.inl r)) (a : G)
        (ha : F'.Follows φ γ' γ a), ∃ ha' : F.Follows φ (backTrack γ') (backTrack γ) a,
          Φ'.iso γ' γ a ha = Φ.iso (backTrack γ') (backTrack γ) a ha' := by
  have key (T) (hT : T = upsideDown Q.graph ∘ F.coupon) (h) :
      ∃ (F' : Refinement (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).toGGraph
          (straighten Q).toGGraph)
        (Φ' : F'.ColouringIso (turnColouring P.colouring h) (straighten Q).colouring),
        (∀ w, F'.toDiffeomorph w = F.toDiffeomorph w) ∧
        ∀ {q : (straighten Q).Point} {r'} (γ' : (straighten Q).Track q (.inl r'))
          {p : (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).Point} {r}
          (γ : (turnMapped P.toMappedGraph T fun c hc t => (h c hc t).1).Track p (.inl r)) (a : G)
          (ha : F'.Follows φ γ' γ a), ∃ ha' : F.Follows φ (backTrack γ') (backTrack γ) a,
            Φ'.iso γ' γ a ha = Φ.iso (backTrack γ') (backTrack γ) a ha' := by
    subst hT
    exact ⟨_, Φ.turn (T := upsideDown Q.graph) h fun _ => isUpsideDown_of_eq Q.graph, fun _ => rfl,
      fun γ' _ _ γ a ha => ⟨ha.back, rfl⟩⟩
  exact key _ F.upsideDown_eq _

/-- The isomorphisms for equal base points are compatible with equalities of tracks. -/
theorem eqToIso_trans_iso_one {P Q : GGraph X x} {F : Refinement P Q} {u : Colouring S φ P}
    {v : Colouring S φ Q} (Φ : F.ColouringIso u v) {q : Q.Point} {r' : Fin Q.graph.arcs}
    {γ' δ' : Q.Track q (.inl r')} {p : P.Point} {r : Fin P.graph.arcs} {γ δ : P.Track p (.inl r)}
    (h' : γ' = δ') (h : γ = δ) (ha ha') {Z : C} (e : u.colour δ ≅ Z) :
    eqToIso (congrArg v.colour h') ≪≫ Φ.iso δ' δ 1 ha' ≪≫ S.action.unitIso.app _ ≪≫ e =
      Φ.iso γ' γ 1 ha ≪≫ S.action.unitIso.app _ ≪≫ eqToIso (congrArg u.colour h) ≪≫ e := by
  subst h h'
  rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans]

/-- A refinement of straightened graphs respects the coloured surfaces if the given one does. -/
theorem ColouringIso.Carries.straighten {P Q : ColouredMappedGraph S φ}
    {F : Refinement P.toGGraph Q.toGGraph} {Φ : F.ColouringIso P.colouring Q.colouring}
    {F' : Refinement (FurtherTheorems.GraphHQFT.straighten P).toGGraph
      (FurtherTheorems.GraphHQFT.straighten Q).toGGraph}
    {Φ' : F'.ColouringIso (FurtherTheorems.GraphHQFT.straighten P).colouring
      (FurtherTheorems.GraphHQFT.straighten Q).colouring}
    (hF : ∀ w, F'.toDiffeomorph w = F.toDiffeomorph w)
    (hΦ : ∀ {q : (FurtherTheorems.GraphHQFT.straighten Q).Point} {r'}
      (γ' : (FurtherTheorems.GraphHQFT.straighten Q).Track q (.inl r'))
      {p : (FurtherTheorems.GraphHQFT.straighten P).Point} {r}
      (γ : (FurtherTheorems.GraphHQFT.straighten P).Track p (.inl r)) (a : G)
      (ha : F'.Follows φ γ' γ a), ∃ ha' : F.Follows φ (backTrack γ') (backTrack γ) a,
        Φ'.iso γ' γ a ha = Φ.iso (backTrack γ') (backTrack γ) a ha')
    {M : LabelledSurface S φ} {B B' : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2}
    {i : B.M → P.space.W} {i' : B'.M → Q.space.W} {f : {m // i m ∉ P.graph.support} → X}
    {f' : {m // i' m ∉ Q.graph.support} → X} {o : Bool} {E : M.EndIso P.colouring B i f o}
    {E' : M.EndIso Q.colouring B' i' f' o} (h : Φ.Carries E E') (g hg g' hg') :
    Φ'.Carries (E.straighten g hg) (E'.straighten g' hg') := by
  refine ⟨fun m => (hF _).trans (h.1 m), fun γ hγ p' r' γ' hγ' h₁ => ?_⟩
  obtain ⟨h₂, h₃⟩ := hΦ γ'.track γ.track 1 h₁
  have h₄ : F.Follows φ (backTip γ').track (backTip γ).track 1 :=
    (congrArg₂ (F.Follows φ · · 1) (track_backTip γ').symm (track_backTip γ).symm).mp h₂
  have key := h.2 (backTip γ) (carries_backTip hγ) (backTip γ') (carries_backTip hγ') h₄
  refine (congrArg (eqToIso _ ≪≫ ·) key).trans ?_
  refine (eqToIso_trans_iso_one Φ (track_backTip γ').symm (track_backTip γ).symm h₂ h₄ _).trans ?_
  exact congrArg (· ≪≫ _) h₃.symm

end Refinement

namespace GraphCobordism

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {M N : LabelledSurface S φ} {W W' : GraphCobordism M N}

/-- **A refinement of a coloured cobordism** gives one of the straightened cobordism. -/
theorem IsRefinement.straightened (h : W.IsRefinement W') (g : W.Rep) (g' : W'.Rep) :
    (W.straightened g).IsRefinement (W'.straightened g') := by
  obtain ⟨F, Φ, hs, ht⟩ := h
  obtain ⟨F', Φ', hF, hΦ⟩ :=
    Refinement.exists_straighten (P := W.withMap g) (Q := W'.withMap g') F Φ
  exact ⟨F', Φ',
    hs.straighten (P := W.withMap g) (Q := W'.withMap g') hF hΦ _ (fun m h _ => g.2.1 ⟨m, h⟩) _
      fun m h _ => g'.2.1 ⟨m, h⟩,
    ht.straighten (P := W.withMap g) (Q := W'.withMap g') hF hΦ _ (fun m h _ => g.2.2 ⟨m, h⟩) _
      fun m h _ => g'.2.2 ⟨m, h⟩⟩

/-- Refinements do not change whether arcs pass each coupon in one direction. -/
theorem IsRefinement.isStraight_iff (h : W.IsRefinement W') : W.IsStraight ↔ W'.IsStraight := by
  obtain ⟨F, -⟩ := h
  have key (c) : IsUprightAt W.graph c ∨ IsUpsideDown W.graph c ↔
      IsUprightAt W'.graph (F.coupon c) ∨ IsUpsideDown W'.graph (F.coupon c) :=
    or_congr (F.isUprightAt_iff c) (by
      classical exact decide_eq_decide.1 (congrFun F.upsideDown_eq c))
  refine ⟨fun h c => ?_, fun h c => (key c).2 (h _)⟩
  by_cases hc : c ∈ range F.coupon
  · obtain ⟨c, rfl⟩ := hc
    exact (key c).1 (h c)
  · exact F.isUprightAt_or_isUpsideDown hc

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
