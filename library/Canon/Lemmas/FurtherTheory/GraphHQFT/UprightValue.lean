/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageHom
import Canon.Lemmas.FurtherTheory.GraphHQFT.RowRename
import Canon.Lemmas.FurtherTheory.GraphHQFT.UprightLabels

/-!
# The value of an upright graph

All strands of an upright graph run down, and no arc turns.  So the value of a drawing is the
invariant of the closed braid with the coupons of the graph, where labels need no signs.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.plainHom`: the colours of the coupons in a drawing.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.endScalar_graphValue`: the value of a drawing.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (layerTop layerBottom couponBraidTrace)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C} {P : ColouredXGraph S φ}
  (hP : P.graph.IsUpright)

namespace ColouredXGraph

variable (t : P.TrackSystem) {l : ℕ} (V : Fin l → C)

variable (P) in
/-- The colours of the arcs along their tracks, and `V` on a link. -/
def plainColour : Fin P.graph.arcs ⊕ Fin l → C :=
  Sum.elim (fun r => P.colouring.colour (t (.inl r)).2) V

/-- The product of the colours of the arcs on a base of a coupon, along the track of the coupon, is
that of the labels on this base. -/
def plainBaseIso (top : Bool) (c : Fin P.graph.coupons) :
    P.colouring.base (t (.inr c)).2 top ≅
      rowObj S (P.plainColour t V) (GGraph.plainLabels φ t top (.inl c)) :=
  rowIso S (P.plainColour t V) rfl fun i =>
    eqToIso (by rw [hP.end_eq (List.get_mem (P.graph.legs c top) i)]; cases top <;> rfl) ≪≫
      P.colouring.iso _ _ _ (by rw [Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]; rfl) _ rfl

/-- The colour of a coupon in a drawing, from the row of the strands below it to that above it. -/
def plainHom (c : Fin P.graph.coupons) :
    rowObj S (P.plainColour t V) (GGraph.plainLabels φ t false (.inl c)) ⟶
      rowObj S (P.plainColour t V) (GGraph.plainLabels φ t true (.inl c)) :=
  (plainBaseIso hP t V false c).inv ≫ P.colouring.hom (t (.inr c)).2 ≫
    (plainBaseIso hP t V true c).hom

end ColouredXGraph

namespace SurgeryPresentation

variable {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ) (V : Fin Q.components → C)

theorem Drawing.baseIso_heq (top : Bool) (c : Fin P.graph.coupons) :
    D.baseIso V top c ≍ ColouredXGraph.plainBaseIso hP D.tracks V top c := by
  have he (i : Fin (P.graph.legs c top).length) :
      (((P.graph.legs c top).get i).2 != top) = true := by
    rw [hP.end_eq (List.get_mem (P.graph.legs c top) i)]
    cases top <;> rfl
  have key : ∀ {ε : Bool} (_ : ε = true) {A B : C} {F : C ⥤ C} [F.Monoidal] (f : A ≅ F.obj B)
      (h : signed ε A = A), signedIso F f (rfl : ε = ε) ≍ eqToIso h ≪≫ f := by
    rintro _ rfl A B F _ f h
    exact heq_of_eq (Iso.refl_trans f).symm
  exact rowIso_rename (V' := D.colour V) (fun a => (a, true)) (fun _ => rfl) rfl rfl
    (fun i => Prod.ext rfl (Prod.ext rfl (he i))) fun i => key (he i) _ _

variable [PivotalCategoryB C]

/-- The colours of the coupons in a drawing. -/
theorem Drawing.boxHom_heq (c : Fin P.graph.coupons) :
    D.boxHom V (.inl (.inl c)) ≍ ColouredXGraph.plainHom hP D.tracks V c := by
  have h (top : Bool) : D.edge V top (.inl (.inl c)) =
      rowObj S (P.plainColour D.tracks V) (GGraph.plainLabels φ D.tracks top (.inl c)) := by
    refine (congrArg (rowObj S (D.colour V))
      (GGraph.labels_of_isUpright φ D.tracks hP D.turn top (.inl c))).trans ?_
    exact FieldTheoryResults.SurgeryHQFT.rowObj_map S (D.colour V) (fun a => (a, true)) _
  have h' (top : Bool) := D.baseIso_heq hP V top c
  exact comp_heq (h false) rfl (h true) (iso_inv_heq rfl (h false) (h' false))
    (comp_heq rfl rfl (h true) .rfl (iso_hom_heq rfl (h true) (h' true)))

/-- **The value of a drawing** of an upright graph, where `page` is its page without signs. -/
theorem endScalar_graphValue (hS : S.IsGRibbon) (hV)
    {page : List ((Fin P.graph.coupons ⊕ Fin Q.components) ⊕
      (G × (Fin P.graph.arcs ⊕ Fin Q.components)))}
    (hp : page.map (Sum.map (Sum.map .inl id) (Prod.map id fun a => (a, true))) = D.page) (hd h') :
    endScalar k (Q.graphValue D V hS hV) =
      couponBraidTrace S (P.plainColour D.tracks V)
        (fun c => GGraph.plainLabels φ D.tracks false (.inl c))
        (fun c => GGraph.plainLabels φ D.tracks true (.inl c)) (fun _ => 1)
        (ColouredXGraph.plainHom hP D.tracks V) (Q.degree φ D.tracks D.linkTrack) hd D.word
        (page.map (passLink fun i => (1, .inr i))) h' := by
  let sign : Fin P.graph.arcs ⊕ Fin Q.components → (Fin P.graph.arcs ⊕ Fin Q.components) × Bool :=
    fun a => (a, true)
  have hl (top : Bool) (c : Fin P.graph.coupons) :
      (GGraph.plainLabels φ D.tracks (l := Q.components) top (.inl c)).map (Prod.map id sign) =
        GGraph.labels φ D.tracks D.turn top (.inl (.inl c)) :=
    (GGraph.labels_of_isUpright φ D.tracks hP D.turn top (.inl c)).symm
  have h : List.Forall₂ (SameItem (D.boxHom V) fun c => D.boxHom V (.inl (.inl c))) D.page
      ((page.map (passLink fun i => (1, .inr i))).map (Sum.map id (Prod.map id sign))) := by
    rw [← hp, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    rintro ((c | i) | a) _ <;> exact ⟨rfl, rfl, .rfl⟩
  obtain ⟨hi, ho, -⟩ := pageHom_heq h
  have e := congrArg (PivotalCategoryB.scalarTrace k) (couponBraidHom_congr
    (D.colour_mem V hS hV) D.word h D.label D.row_eq D.wordRow_eq (hi.symm.trans D.row_eq)
      ((congrArg (wordRow _ _) ho).symm.trans D.wordRow_eq))
  refine e.trans ((scalarTrace_couponBraidHom (h'' := ?_) ..).trans (couponBraidTrace_eq S sign
    (fun _ => rfl) (fun _ => rfl) (hl false) (hl true)
    (fun c => D.boxHom_heq hP V c) hd (D.colour_mem V hS hV) D.word rfl h' _))
  exact (congrArg (wordRow _ _) (layerBottom_one _)).trans ((congrArg (wordRow _ _) ho).symm.trans
    (D.wordRow_eq.trans (((layerTop_one _).trans hi.symm).trans D.row_eq).symm))

end SurgeryPresentation

end FurtherTheory.GraphHQFT

end
