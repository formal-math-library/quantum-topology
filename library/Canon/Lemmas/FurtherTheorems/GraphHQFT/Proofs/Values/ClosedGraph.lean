/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfInputs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight

/-!
# Fillings as coloured graphs without cut arcs

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.ofUncut`: an upright graph in the interior as a graph without cut
  arcs.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.ofFilling`: a filling as a coloured graph without cut
  arcs.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.sheet_ofUncut`, `FurtherTheorems.GraphHQFT.CutGraph.corner_uncut`:
  the sheets at the coupons and their corners are the same.
-/

open Set CategoryTheory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT (box LiesAlong meridianLoop)
open FieldTheoryResults.CutExterior
open FurtherProofs.HQFTComparison HQFTExterior
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph W)

/-- An upright graph in the interior as a graph without cut arcs. -/
def ofUncut : CutGraph W where
  coupons := Γ.coupons
  size := Γ.size
  size_pos := Γ.size_pos
  perm := Γ.perm
  cut := ∅
  coupon := Γ.coupon
  arc a _ := Γ.arc a
  isThick_coupon c := .of_isBoxEmbedding (Γ.isBoxEmbedding_coupon c)
  isThick_arc a e := by
    rw [show {i | a ∈ (∅ : Set Γ.Arc) ∧ i = e} = ∅ from eq_empty_of_forall_notMem fun _ h => h.1]
    exact .of_isBoxEmbedding (Γ.isBoxEmbedding_arc a)
  arc_eq _ _ := rfl
  arc_start := Γ.arc_start
  arc_end := Γ.arc_end
  coupon_disjoint := Γ.coupon_disjoint
  arc_disjoint a a' _ _ := Γ.arc_disjoint a a'
  cut_disjoint _ h := h.elim
  arc_coupon a _ c p hp q hq h := (Γ.arc_coupon a c p hp q hq h).imp
    (fun h => ⟨h.1, h.2, fun h => h.elim⟩) fun h => ⟨h.1, h.2, fun h => h.elim⟩

theorem notMem_cut_ofUncut (a : Γ.Arc) : a ∉ (ofUncut Γ).cut :=
  notMem_empty a

/-- The graphs have the same points. -/
theorem support_ofUncut : (ofUncut Γ).support = Γ.support :=
  congrArg (_ ∪ ·) (iUnion_congr fun a => iUnion_const (Γ.arc a '' _))

theorem body_ofUncut : (ofUncut Γ).body = graphBody Γ :=
  congrArg (_ ∪ ·) (iUnion_congr fun a => iUnion_const (Γ.arc a '' box))

theorem exterior_ofUncut : (ofUncut Γ).exterior = (interior (graphBody Γ))ᶜ := by
  rw [exterior, body_ofUncut]

theorem half_ofUncut (a : Γ.Arc) (e : Bool) : (ofUncut Γ).half a e = Γ.arc a :=
  funext fun p => (ofUncut Γ).half_of_notMem (notMem_cut_ofUncut Γ a) e p

/-- The sheets are the same. -/
theorem sheet_ofUncut (c : Fin Γ.coupons) (b : Bool) (z : couponPage (Γ.size c)) :
    (ofUncut Γ).sheet c b z = rimSheet Γ c b z := by
  show sheetMap (Γ.size_pos c) (Γ.coupon c)
    (fun j => (ofUncut Γ).half ((ofUncut Γ).sideArc c b j) b) b z = rimPoint Γ c b z
  rcases rimPoint_cases Γ c b z.2 with ⟨j, hj, h⟩ | ⟨hj, h⟩
  · rw [h, sheetMap_of_lt _ _ _ _ hj]
    exact congrFun (half_ofUncut Γ _ b) _
  · rw [h, sheetMap_of_forall_le _ _ _ _ hj]

/-- The arc of a strand. -/
def uncutArc (r : (ofUncut Γ).Strand) : Γ.Arc :=
  r.1.1

/-- The strands are the arcs. -/
def uncutStrand : Γ.Arc ≃ (ofUncut Γ).Strand where
  toFun a := ⟨(a, false), fun h => (Bool.false_ne_true h).elim⟩
  invFun := uncutArc Γ
  left_inv _ := rfl
  right_inv r := Subtype.ext (Prod.ext rfl (Bool.eq_false_iff.2 fun h => r.2 h).symm)

theorem strand_ofUncut (a : Γ.Arc) (e : Bool) : (ofUncut Γ).strand a e = uncutStrand Γ a :=
  dif_neg (notMem_cut_ofUncut Γ a)

/-- The corner of the sheets of a graph without cut arcs. -/
def uncutCorner : RimVertex Γ → (ofUncut Γ).Corner :=
  Sum.map id (Prod.map (uncutStrand Γ) id)

theorem endPlace_ofUncut (a : Γ.Arc) (b : Bool) :
    (ofUncut Γ).endPlace (uncutStrand Γ a) b = endBox b :=
  Prod.ext rfl (Prod.ext (if_neg (notMem_cut_ofUncut Γ a)) rfl)

theorem slitLevel_ofUncut (a : Γ.Arc) : (ofUncut Γ).slitLevel (uncutStrand Γ a) = 1 / 2 :=
  if_neg (notMem_cut_ofUncut Γ a)

theorem corner_uncut (v : RimVertex Γ) : (ofUncut Γ).corner (uncutCorner Γ v) = rimVertex Γ v := by
  rcases v with ⟨c, b⟩ | ⟨a, b⟩
  · rfl
  · exact congrArg (Γ.arc a) (endPlace_ofUncut Γ a b)

/-- The curves from the corners are the same. -/
theorem isCarried_uncut (v : RimVertex Γ) :
    IsCarried id (rimCurve Γ v) ((ofUncut Γ).cornerCurve (uncutCorner Γ v)) := by
  rcases v with ⟨c, _ | _⟩ | ⟨a, _ | _⟩
  · exact fun t => rfl
  · exact IsCarried.trans (IsCarried.cast (fun t => rfl) _ _ _ _) (IsCarried.trans
      (IsCarried.trans (fun t => rfl) (IsCarried.trans (fun t => rfl) fun t => rfl))
        (IsCarried.cast (fun t => rfl) _ _ _ _))
  · intro t
    show Γ.arc a (boxMix ((ofUncut Γ).endPlace (uncutStrand Γ a) false) _ t) = _
    rw [endPlace_ofUncut]
    rfl
  · refine IsCarried.trans (fun t => ?_) fun t => ?_
    · show Γ.arc a (boxMix ((ofUncut Γ).endPlace (uncutStrand Γ a) true)
        (1, (ofUncut Γ).slitLevel (uncutStrand Γ a), 1) t) = _
      rw [endPlace_ofUncut, slitLevel_ofUncut]
      rfl
    · show Γ.arc a (boxMix (1, (ofUncut Γ).slitLevel (uncutStrand Γ a), 1) _ t) = _
      rw [slitLevel_ofUncut]
      rfl

end CutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

open FieldTheoryResults.SurgeryHQFT (Filling portPlace rowObj_map)

namespace ColouredCutGraph

variable (P : Filling S φ)

/-- The map of a filling off its graph. -/
def uncutMap : C(↥(CutGraph.ofUncut P.graph).supportᶜ, X) :=
  P.map.comp ⟨_, (Homeomorph.setCongr (congrArg _ (CutGraph.support_ofUncut P.graph))).continuous⟩

theorem liesAlong_uncutMap {c : ℝ → P.bare.W} {a b : X} {p : Path a b} (h : LiesAlong P.map c p) :
    LiesAlong (uncutMap P) c p := fun s =>
  let ⟨h₁, h₂⟩ := h s
  ⟨fun h => h₁ ((CutGraph.support_ofUncut P.graph).subset h), h₂⟩

/-- The track of a strand. -/
def uncutTrack (r : (CutGraph.ofUncut P.graph).Strand) :
    Path x (uncutMap P ((CutGraph.ofUncut P.graph).strandBase r)) :=
  P.colouring.arcTrack (CutGraph.uncutArc P.graph r)

theorem exists_inElem (c : Fin P.graph.coupons) (i : Fin (P.graph.size c))
    {r : (CutGraph.ofUncut P.graph).Strand} (hr : r = CutGraph.uncutStrand P.graph ⟨c, i⟩) :
    ∃ p : Path (uncutMap P ((CutGraph.ofUncut P.graph).couponBase c))
        (uncutMap P ((CutGraph.ofUncut P.graph).strandBase r)),
      LiesAlong (uncutMap P) (fun s => (CutGraph.ofUncut P.graph).coupon c ((1 - s) / 2 +
        s * portPlace (P.graph.size c) i (1 / 2), (1 - s) / 2, 1)) p ∧
      φ (FundamentalGroup.Concat.mk (((P.colouring.couponTrack c).trans p).trans
        (uncutTrack P r).symm)) = P.colouring.inElem c i := by
  subst hr
  obtain ⟨p, hp, h⟩ := P.colouring.inElem_eq c i
  exact ⟨p, liesAlong_uncutMap P hp, h⟩

theorem exists_outElem (c : Fin P.graph.coupons) (i : Fin (P.graph.size c))
    {r : (CutGraph.ofUncut P.graph).Strand}
    (hr : r = CutGraph.uncutStrand P.graph (P.graph.perm.symm ⟨c, i⟩)) :
    ∃ (y : X) (p : Path (uncutMap P ((CutGraph.ofUncut P.graph).couponBase c)) y)
        (q : Path y (uncutMap P ((CutGraph.ofUncut P.graph).strandBase r))),
      LiesAlong (uncutMap P) (fun s => (CutGraph.ofUncut P.graph).coupon c ((1 - s) / 2 +
        s * portPlace (P.graph.size c) i (1 / 2), (1 + s) / 2, 1)) p ∧
      LiesAlong (uncutMap P) (fun s => (CutGraph.ofUncut P.graph).thick r (1 / 2, s, 1)) q ∧
      φ (FundamentalGroup.Concat.mk (((P.colouring.couponTrack c).trans (p.trans q)).trans
        (uncutTrack P r).symm)) = P.colouring.outElem c i := by
  subst hr
  obtain ⟨y, p, q, hp, hq, h⟩ := P.colouring.outElem_eq c i
  exact ⟨y, p, q, liesAlong_uncutMap P hp, liesAlong_uncutMap P hq, h⟩

theorem inputs_uncut (c : Fin P.graph.coupons) :
    (List.ofFn fun i => (P.colouring.inElem c i, (CutGraph.ofUncut P.graph).strand ⟨c, i⟩ false)) =
      (P.colouring.inputs c).map (Prod.map id (CutGraph.uncutStrand P.graph)) := by
  rw [FieldTheoryResults.SurgeryHQFT.Colouring.inputs, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext rfl (CutGraph.strand_ofUncut _ _ _))

theorem outputs_uncut (c : Fin P.graph.coupons) :
    (List.ofFn fun i => (P.colouring.outElem c i,
        (CutGraph.ofUncut P.graph).strand (P.graph.perm.symm ⟨c, i⟩) true)) =
      (P.colouring.outputs c).map (Prod.map id (CutGraph.uncutStrand P.graph)) := by
  rw [FieldTheoryResults.SurgeryHQFT.Colouring.outputs, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext rfl (CutGraph.strand_ofUncut _ _ _))

/-- The colour of a strand. -/
def uncutColour (r : (CutGraph.ofUncut P.graph).Strand) : C :=
  P.colouring.colour (CutGraph.uncutArc P.graph r)

theorem rowObj_uncut {l : List (G × (CutGraph.ofUncut P.graph).Strand)}
    {l' : List (G × P.graph.Arc)} (h : l = l'.map (Prod.map id (CutGraph.uncutStrand P.graph))) :
    rowObj S (uncutColour P) l = rowObj S P.colouring.colour l' :=
  h ▸ rowObj_map S (uncutColour P) _ l'

/-- **A filling as a coloured graph without cut arcs.** -/
def ofFilling : ColouredCutGraph S φ where
  space := P.bare.toCobordism
  graph := CutGraph.ofUncut P.graph
  map := uncutMap P
  colouring :=
    { strandTrack := uncutTrack P
      couponTrack := P.colouring.couponTrack
      degree r := P.colouring.degree (CutGraph.uncutArc P.graph r)
      degree_eq r := by
        obtain ⟨y, p, l, hp, hl, h⟩ := P.colouring.degree_eq (CutGraph.uncutArc P.graph r)
        exact ⟨y, p, l, liesAlong_uncutMap P hp, liesAlong_uncutMap P hl, h⟩
      colour := uncutColour P
      colour_mem r := P.colouring.colour_mem (CutGraph.uncutArc P.graph r)
      inElem := P.colouring.inElem
      inElem_eq c i := exists_inElem P c i (CutGraph.strand_ofUncut _ _ _)
      outElem := P.colouring.outElem
      outElem_eq c i := exists_outElem P c i (CutGraph.strand_ofUncut _ _ _)
      hom c := eqToHom (rowObj_uncut P (inputs_uncut P c)) ≫ P.colouring.hom c ≫
        eqToHom (rowObj_uncut P (outputs_uncut P c)).symm }

theorem hom_ofFilling_heq (c : Fin P.graph.coupons) :
    (ofFilling P).colouring.hom c ≍ P.colouring.hom c :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
