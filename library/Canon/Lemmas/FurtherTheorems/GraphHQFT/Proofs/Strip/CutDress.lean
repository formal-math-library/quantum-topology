/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.CutWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.PartTurn

/-!
# The colours of a composite

The graph of a composite is composed of those of both parts.  The colours of both parts are turned
in the composite by the elements at the copies of the strata.  If they are turned back, then the
dress of the composite is composed of those of both parts.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.splitting`: the graph of a composite.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.leftTurn`, `rightTurn`: the colours of
  both parts are turned.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Choice.dressSplitting`: the dress of a
  composite whose colours are turned back.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT RibbonGraphB

universe w w' v' v u

noncomputable section

theorem TensorCat.GroupAction.unitIso_trans_oneIso {G : Type w} [Group G] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] (T : GroupAction G C) {d : G} (h : 1 * 1 = d)
    (h' : 1 = d) (X : C) :
    T.compIso h (T.unitIso.app X).symm (T.unitIso.app X).symm ≪≫ (T.oneIso h' X).symm =
      Iso.refl X := by
  subst h'
  rw [unitIso_compIso]
  ext
  simp [GroupAction.oneIso, GroupAction.congrIso]

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}

section

variable {W W₀ W₁ : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {Γ₀ : RibbonGraph W₀}
  {Γ₁ : RibbonGraph W₁} {L M N : Type} {tip₀ : L ⊕ M → Fin Γ₀.arcs × Bool}
  {tip₁ : M ⊕ N → Fin Γ₁.arcs × Bool} (K : RibbonGraph.Splitting Γ tip₀ tip₁) (a : M)

theorem RibbonGraph.Splitting.get_bottom (i) :
    (Γ.legs (K.junction a) false).get i = Prod.map K.arc₀ id (tip₀ (.inr a)) := by
  simp [K.legs_bottom]

theorem RibbonGraph.Splitting.get_top (i) :
    (Γ.legs (K.junction a) true).get i = Prod.map K.arc₁ id (tip₁ (.inl a)) := by
  simp [K.legs_top]

end

/-- **A coupon that has isomorphisms of the colours** of its arcs, after a change. -/
theorem GDress.hom_gauge {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {ι : Type}
    {tip : ι → Fin Γ.arcs × Bool} (D : GDress S Γ tip) (u : Γ.Stratum → G) {c : Fin Γ.coupons}
    (h : (Γ.legs c false).length = (Γ.legs c true).length)
    (ψ : ∀ i, D.near (.inl ⟨c, false, i⟩) ≅ D.near (.inl ⟨c, true, i.cast h⟩))
    (hs : ∀ i, (((Γ.legs c false).get i).2 != false) =
      (((Γ.legs c true).get (i.cast h)).2 != true))
    (H : D.hom c = (tensorIso (𝟭 _)
      (Y := fun i => signed (((Γ.legs c true).get i).2 != true) (D.near (.inl ⟨c, true, i⟩))) h
        fun i => signedIso (𝟭 _) (ψ i) (hs i)).hom) :
    (D.gauge u).hom c = (tensorIso (𝟭 _)
      (Y := fun i => signed (((Γ.legs c true).get i).2 != true)
        ((D.gauge u).near (.inl ⟨c, true, i⟩))) h
        fun i => signedIso (𝟭 _) ((S.action.F (u (.inr c))).mapIso (ψ i)) (hs i)).hom := by
  have h₁ (s s' : Fin _ → Bool) (hs : ∀ i, s i = s' (i.cast h)) :
      moveIso (S := S) (u (.inr c)) s (fun i => D.near (.inl ⟨c, false, i⟩)) ≪≫
        (S.action.F (u (.inr c))).mapIso (tensorIso (𝟭 _)
          (Y := fun i => signed (s' i) (D.near (.inl ⟨c, true, i⟩))) h
            fun i => signedIso (𝟭 _) (ψ i) (hs i)) =
      tensorIso (𝟭 _) (Y := fun i => signed (s' i)
          ((S.action.F (u (.inr c))).obj (D.near (.inl ⟨c, true, i⟩)))) h
        (fun i => signedIso (𝟭 _) ((S.action.F (u (.inr c))).mapIso (ψ i)) (hs i)) ≪≫
          moveIso (u (.inr c)) s' _ := by
    refine (transIso_leftUnitor _ _).symm.trans
      ((tensorIso_transIso (Functor.leftUnitor (S.action.F _)) rfl h h _ _).symm.trans
        (Eq.trans ?_ ((tensorIso_transIso (S.action.F _).rightUnitor h rfl h _ _).trans
          (transIso_rightUnitor _ _))))
    refine congrArg (tensorIso _ h) (funext fun i => ?_)
    refine (signedIso_transIso (Functor.leftUnitor (S.action.F _)) _ _ rfl (hs i)
      (hs i)).symm.trans (Eq.trans ?_
        (signedIso_transIso (S.action.F _).rightUnitor _ _ (hs i) rfl (hs i)))
    refine congrArg (signedIso _ · _) ?_
    rw [transIso_leftUnitor, transIso_rightUnitor]
    exact (Iso.refl_trans _).trans (Iso.trans_refl _).symm
  exact (congrArg (fun f => _ ≫ (S.action.F _).map f ≫ _) H).trans
    ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 (congrArg Iso.hom
      (h₁ (fun i => ((Γ.legs c false).get i).2 != false)
        (fun i => ((Γ.legs c true).get i).2 != true) hs))))

namespace ColouredCobordism.Composite

open RibbonGraph

variable {T : PointedEilenbergMacLaneOne G X x} {L M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism L M} {P' : ColouredCobordism M N} {Q : ColouredCobordism L N}
  (D : P.Composite P' Q)

/-- **The graph of a composite** is composed of those of both parts. -/
def splitting : Splitting Q.graph P.tip P'.tip where
  arc₀ := D.part₀.arc
  arc₁ := D.part₁.arc
  coupon₀ := D.part₀.coupon
  coupon₁ := D.part₁.coupon
  junction m := (D.junction m).coupon
  legs₀ := D.part₀.isPart.legs_eq
  legs₁ := D.part₁.isPart.legs_eq
  legs_bottom m := (D.junction m).legs_bottom
  legs_top m := (D.junction m).legs_top
  bijective_arc := D.bijective_arc
  bijective_coupon := D.bijective_coupon
  sign_eq m := by
    have h := (P.target.sign_eq m).symm.trans (P'.source.sign_eq m)
    change (P'.source.tip m).2 = !(P.target.tip m).2
    cases h₁ : (P'.source.tip m).2 <;> cases h₂ : (P.target.tip m).2 <;> simp_all

namespace Choice

variable [RightRigidCategory C] [PivotalCategoryB C] {D} {a : Frame L} {b : Frame M} {c : Frame N}
  (d : D.Choice a b c) (ha : P.source.Fits a) (hb : P.target.Fits b) (hb' : P'.source.Fits b)
  (hc : P'.target.Fits c) (ha' : Q.source.Fits a) (hc' : Q.target.Fits c)
  (hA : ∀ h, ∀ p ∈ stripBox, block ((D.part₀.arc h.1, h.2), false)
    ((d.whole.strips.map (D.part₀.arc h.1, h.2) p).1, 0,
      (d.whole.strips.map (D.part₀.arc h.1, h.2) p).2) =
    D.j₀ (block (h, false) ((d.left.strips.map h p).1, 0, (d.left.strips.map h p).2)))
  (hA' : ∀ h, ∀ p ∈ stripBox, block ((D.part₁.arc h.1, h.2), false)
    ((d.whole.strips.map (D.part₁.arc h.1, h.2) p).1, 0,
      (d.whole.strips.map (D.part₁.arc h.1, h.2) p).2) =
    D.j₁ (block (h, false) ((d.right.strips.map h p).1, 0, (d.right.strips.map h p).2)))

/-- **The colours of the first part** are turned in the composite. -/
def leftTurn : d.left.gdress.Turn d.whole.gdress D.splitting.legs₀ D.splitting.free₀
    (fun s => d.turn (s.map D.part₀.arc D.part₀.coupon))
    (Sum.elim (fun _ => 1) fun m => d.turn (.inr (D.junction m).coupon)) :=
  have hL l := D.part₀.differsBy_one D.source_eq.1 ha ha' (d.left.source.mapsTrack l)
    (d.whole.source.mapsTrack l)
  have hM m := congrArg Prod.fst (D.splitting.get_bottom m (D.splitting.bottom m).2.2)
  turnOfPart D.part₀ d.left d.whole d.differsBy_arc_left d.differsBy_coupon_left
    (Sum.rec (fun l => D.part₀.tip_eq D.source_eq.1 l) fun m => D.splitting.get_bottom m _)
    (Sum.rec (fun l => (S.action.unitIso.app (a.object l)).symm)
      fun m => D.part₀.colourIso _ (d.left.target.track m) (hM m) _
          (d.differsBy_junction_left hb hA m _) ≪≫
        (S.action.F _).mapIso ((P.target.colourIso (b.track m) (d.left.target.track m)
          (d.left.target.mapsTrack m)).symm ≪≫ b.objectIso m))
    (Sum.rec (fun l => D.part₀.passDegree_mul (differsBy_track D.part₀ d.left d.whole
        d.differsBy_arc_left (congrArg Prod.fst (D.part₀.tip_eq D.source_eq.1 l))) (hL l))
      fun m => D.part₀.passDegree_mul (differsBy_track D.part₀ d.left d.whole
        d.differsBy_arc_left (hM m)) (d.differsBy_junction_left hb hA m _))
    (Sum.rec (fun l => D.part₀.compIso_outer (d.left.source.mapsTrack l) (a.objectIso l)
        D.source_eq (d.whole.source.mapsTrack l) (hL l) _ _ _ _)
      fun _ => D.part₀.compIso_inner _ _ _ _ _ _ _)

/-- **The colours of the second part** are turned in the composite. -/
def rightTurn : d.right.gdress.Turn d.whole.gdress D.splitting.legs₁ D.splitting.free₁
    (fun s => d.turn (s.map D.part₁.arc D.part₁.coupon))
    (Sum.elim (fun m => d.turn (.inr (D.junction m).coupon)) fun _ => 1) :=
  have hN n := D.part₁.differsBy_one D.target_eq.1 hc hc' (d.right.target.mapsTrack n)
    (d.whole.target.mapsTrack n)
  have hM m := congrArg Prod.fst (D.splitting.get_top m (D.splitting.top m).2.2)
  turnOfPart D.part₁ d.right d.whole d.differsBy_arc_right d.differsBy_coupon_right
    (Sum.rec (fun m => D.splitting.get_top m _) fun n => D.part₁.tip_eq D.target_eq.1 n)
    (Sum.rec (fun m => D.part₁.colourIso _ (d.right.source.track m) (hM m) _
          (d.differsBy_junction_right hb' hA' m _) ≪≫
        (S.action.F _).mapIso ((P'.source.colourIso (b.track m) (d.right.source.track m)
          (d.right.source.mapsTrack m)).symm ≪≫ b.objectIso m))
      fun n => (S.action.unitIso.app (c.object n)).symm)
    (Sum.rec (fun m => D.part₁.passDegree_mul (differsBy_track D.part₁ d.right d.whole
        d.differsBy_arc_right (hM m)) (d.differsBy_junction_right hb' hA' m _))
      fun n => D.part₁.passDegree_mul (differsBy_track D.part₁ d.right d.whole
        d.differsBy_arc_right (congrArg Prod.fst (D.part₁.tip_eq D.target_eq.1 n))) (hN n))
    (Sum.rec (fun _ => D.part₁.compIso_inner _ _ _ _ _ _ _)
      fun n => D.part₁.compIso_outer (d.right.target.mapsTrack n) (c.objectIso n)
        D.target_eq (d.whole.target.mapsTrack n) (hN n) _ _ _ _)

/-- The isomorphism of the colours of both arcs at an inserted coupon. -/
def junctionIso (m : M.marks) (i : Fin (Q.graph.legs (D.splitting.junction m) false).length) :
    d.whole.gdress.near (.inl ⟨_, false, i⟩) ≅
      d.whole.gdress.near (.inl ⟨_, true, i.cast (D.splitting.length_eq m)⟩) :=
  D.part₀.colourIso _ (d.left.target.track m) (congrArg Prod.fst (D.splitting.get_bottom m i)) _
      (d.differsBy_junction_left hb hA m i) ≪≫
    (S.action.F _).mapIso ((P.target.colourIso _ _ (d.left.target.mapsTrack m)).symm ≪≫
      P'.source.colourIso _ _ (d.right.source.mapsTrack m)) ≪≫
    (D.part₁.colourIso _ (d.right.source.track m) (congrArg Prod.fst (D.splitting.get_top m _)) _
      (d.differsBy_junction_right hb' hA' m _)).symm

omit [RightRigidCategory C] [PivotalCategoryB C] in
theorem hom_junction (m : M.marks) : d.whole.gdress.hom (D.junction m).coupon = (tensorIso (𝟭 _)
    (Y := fun i => signed (((Q.graph.legs (D.junction m).coupon true).get i).2 != true)
      (d.whole.gdress.near (.inl ⟨_, _, i⟩)))
    (D.splitting.length_eq m) fun i => signedIso (𝟭 _) (d.junctionIso hb hb' hA hA' m i)
      (D.splitting.sign_eq_get m i)).hom :=
  (D.junction m).hom_eq (b.track m) (d.left.target.track m) (d.left.target.mapsTrack m)
    (d.right.source.track m) (d.right.source.mapsTrack m) (d.whole.track (.inr _)) _
    (d.differsBy_junction_left hb hA m) (d.differsBy_junction_right hb' hA' m)

variable [PivotalCategoryB γ.GCentre] (hS : IsGCentreConstruction γ S)

/-- **The dress of a composite** whose colours are turned back is composed of those of both
parts. -/
def dressSplitting : Dress.Splitting D.splitting (d.left.gdress.toDress hS)
    (d.right.gdress.toDress hS) ((d.whole.gdress.gauge fun s => (d.turn s)⁻¹).toDress hS) where
  part₀ := ((d.leftTurn ha hb ha' hA).gauge fun s => (d.turn s)⁻¹).toPart hS
    (fun _ => (inv_mul_cancel _).symm) (Sum.rec (fun _ => (one_mul 1).symm)
      fun _ => (inv_mul_cancel _).symm)
  part₁ := ((d.rightTurn hb' hc hc' hA').gauge fun s => (d.turn s)⁻¹).toPart hS
    (fun _ => (inv_mul_cancel _).symm) (Sum.rec (fun _ => (inv_mul_cancel _).symm)
      fun _ => (one_mul 1).symm)
  near₀ _ := ⟨rfl, S.action.unitIso_trans_oneIso _ _ _⟩
  near₁ _ := ⟨rfl, S.action.unitIso_trans_oneIso _ _ _⟩
  near_eq _ := rfl
  hom_eq m := ⟨fun i => (S.action.F _).mapIso (d.junctionIso hb hb' hA hA' m i),
    d.whole.gdress.hom_gauge (fun s => (d.turn s)⁻¹) (D.splitting.length_eq m) _
      (D.splitting.sign_eq_get m) (d.hom_junction hb hb' hA hA' m), by
    have key : ∀ {g : G} (h : g⁻¹ * g = g⁻¹ * g) {X₀ X₁ Y₀ Y₁ U : γ.GCentre}
        (f₀ : X₀ ≅ (S.action.F g).obj Y₀) (f₁ : X₁ ≅ (S.action.F g).obj Y₁) (i₀ : Y₀ ≅ U)
        (i₁ : Y₁ ≅ U) (k : Y₀ ≅ Y₁), k ≪≫ i₁ = i₀ →
        (S.action.F g⁻¹).mapIso (f₀ ≪≫ (S.action.F g).mapIso k ≪≫ f₁.symm) ≪≫
          S.action.compIso h (Iso.refl _) (f₁ ≪≫ (S.action.F g).mapIso i₁) ≪≫
            (S.action.oneIso (inv_mul_cancel g).symm _).symm =
          (S.action.compIso h (Iso.refl _) (f₀ ≪≫ (S.action.F g).mapIso i₀) ≪≫
            (S.action.oneIso (inv_mul_cancel g).symm _).symm) ≪≫ eqToIso rfl := by
      rintro g h X₀ X₁ Y₀ Y₁ U f₀ f₁ _ i₁ k rfl
      ext1
      simp [GroupAction.compIso, transIso]
    exact key _ _ _ _ _ _ ((Iso.trans_assoc _ _ _).trans
      (congrArg (_ ≪≫ ·) (Iso.self_symm_id_assoc _ _)))⟩

end Choice

end ColouredCobordism.Composite

end FurtherTheory.GraphHQFT

end
