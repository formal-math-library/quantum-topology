/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrackFilling
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedGraph
import Canon.FurtherTheorems.GraphHQFT.Plexus

/-!
# Colours of arcs at coupons

A coloured graph is read along a system of tracks as a filling. The colour of an arc along the track
of a coupon at its end is the image of the colour of a strand of the filling, under the action of
the element by which the tracks differ, and so the coupons of the graph and of the filling have the
same morphisms.

## Main definitions

* `FurtherTheory.GraphHQFT.legLabel`: the element and the strand at a place on a coupon.
* `FurtherTheory.GraphHQFT.legIso`, `FurtherTheory.GraphHQFT.strandIso`: the comparison of the
  colours.

## Main results

* `FurtherTheory.GraphHQFT.hom_comp_rowIso`: the comparison of the morphisms of the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT
open FurtherTheorems.GraphHQFT (CutGraph ColouredCutGraph)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

section

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)
  {g : C(↥(CutGraph.ofUncut h.byInputs).supportᶜ, X)}
  (u : (CutGraph.ofUncut h.byInputs).Colouring S φ g)

/-- The label of an arc at its place on a coupon: the element by which its track differs from that
of the coupon, and the strand. -/
def legLabel : Γ.Leg → G × (CutGraph.ofUncut h.byInputs).Strand
  | ⟨c, false, j⟩ => (u.inElem c j, (CutGraph.ofUncut h.byInputs).strand ⟨c, j⟩ false)
  | ⟨c, true, j⟩ => (u.outElem c (j.cast (h.2 c).1), (CutGraph.ofUncut h.byInputs).strand
      ((CutGraph.ofUncut h.byInputs).perm.symm ⟨c, j.cast (h.2 c).1⟩) true)

/-- The strand at a place on a coupon. -/
theorem legEquiv_legLabel (l : Γ.Leg) :
    h.legEquiv false (CutGraph.uncutArc h.byInputs (legLabel h u l).2) = l.tip.1 := by
  obtain ⟨c, _ | _, i⟩ := l
  · exact congrArg (fun r => h.legEquiv false (CutGraph.uncutArc h.byInputs r))
      (CutGraph.strand_ofUncut h.byInputs ⟨c, i⟩ false)
  · exact (congrArg (fun r => h.legEquiv false (CutGraph.uncutArc h.byInputs r))
      (CutGraph.strand_ofUncut h.byInputs _ true)).trans (h.legEquiv_false_perm_symm c i)

include h in
theorem tip_bne (l : Γ.Leg) : (l.tip.2 != l.2.1) = true := by
  obtain ⟨c, top, i⟩ := l
  refine (congrArg (· != top) (h.end_eq (List.get_mem (Γ.legs c top) i))).trans ?_
  cases top <;> rfl

end

variable [RightRigidCategory C] (P : ColouredXGraph S φ) (g : P.mapClass.Rep) {t : P.TrackSystem}
  (hP : P.IsFilling)
  {A : ∀ r, Path x (g.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image g (t (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap g).toMappedGraph) r)))
  {T : ∀ c, Path x (g.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image g (t (.inr c)).2)

/-- The colouring of the filling that is read along a system of tracks. -/
abbrev trackColouring : (CutGraph.ofUncut hP.2.byInputs).Colouring S φ
    (ColouredCutGraph.ofFilling
      (ColouredMappedGraph.trackFilling (P := P.withMap g) hP hA hT)).map :=
  (ColouredCutGraph.ofFilling
    (ColouredMappedGraph.trackFilling (P := P.withMap g) hP hA hT)).colouring

/-- The element at a place on a coupon. -/
theorem elem_legLabel (l : P.graph.Leg) :
    GGraph.elem φ ((GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2).trans (t (.inl l.tip.1)).2.symm) =
      (legLabel hP.2 (trackColouring P g hP hA hT) l).1 := by
  obtain ⟨c, _ | _, i⟩ := l
  · exact ColouredMappedGraph.elem_leg_track (P := P.withMap g) t c false i
  · exact ColouredMappedGraph.elem_leg_track (P := P.withMap g) t c true i

theorem colour_legLabel (l : P.graph.Leg) : P.colouring.colour (t (.inl l.tip.1)).2 =
    (trackColouring P g hP hA hT).colour (legLabel hP.2 (trackColouring P g hP hA hT) l).2 :=
  congrArg (fun r => P.colouring.colour (t (.inl r)).2) (legEquiv_legLabel hP.2 _ l).symm

/-- The comparison of the colour of an arc along the track of a coupon with that along its own. -/
def legIso (l : P.graph.Leg) : P.colouring.colour (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2) ≅
    (S.action.F (legLabel hP.2 (trackColouring P g hP hA hT) l).1).obj
      (P.colouring.colour (t (.inl l.tip.1)).2) :=
  P.colouring.iso _ _ _ (MappedGraph.trans_symm_trans (P := (P.withMap g).toMappedGraph) _ _) _
    (elem_legLabel P g hP hA hT l)

/-- The comparison of the colour of an arc along the track of a coupon with that of a strand. -/
def strandIso (l : P.graph.Leg) : signed (l.tip.2 != l.2.1)
      (P.colouring.colour (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2)) ≅
    (S.action.F (legLabel hP.2 (trackColouring P g hP hA hT) l).1).obj
      ((trackColouring P g hP hA hT).colour (legLabel hP.2 (trackColouring P g hP hA hT) l).2) :=
  eqToIso (congrArg (signed · _) (tip_bne hP.2 l)) ≪≫ legIso P g hP hA hT l ≪≫
    eqToIso (congrArg (S.action.F _).obj (colour_legLabel P g hP hA hT l))

theorem strandIso_heq (l : P.graph.Leg) :
    strandIso P g hP hA hT l ≍ legIso P g hP hA hT l := by
  have key : ∀ {A B D E : C} (p : A = B) (f : B ≅ D) (q : D = E),
      eqToIso p ≪≫ f ≪≫ eqToIso q ≍ f := by
    rintro A _ D _ rfl f rfl
    exact heq_of_eq (by simp)
  exact key _ _ _

theorem legIso_heq (l : P.graph.Leg) : legIso P g hP hA hT l ≍
    P.colouring.iso ((GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2).trans (t (.inl l.tip.1)).2.symm)
      (t (.inl l.tip.1)).2 (GGraph.leg (t (.inr l.1)).2 l.2.1 l.2.2)
      (MappedGraph.trans_symm_trans (P := (P.withMap g).toMappedGraph) _ _) _ rfl := by
  have key : ∀ {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
      (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') {a a' : G} (ha : GGraph.elem φ β = a)
      (ha' : GGraph.elem φ β = a'),
      P.colouring.iso β γ γ' hγ a ha ≍ P.colouring.iso β γ γ' hγ a' ha' := by
    rintro p q r β γ γ' hγ _ _ rfl rfl
    rfl
  exact key _ _ _ _ _ _

/-- The comparison of a base of a coupon with its row in the filling. -/
theorem rowIso_heq (c : Fin P.graph.coupons) (top : Bool) {n : ℕ}
    (h : (P.graph.legs c top).length = n) {l : Fin n → G × hP.2.byInputs.Arc}
    {l' : Fin n → G × (CutGraph.ofUncut hP.2.byInputs).Strand}
    (hl : ∀ i : Fin (P.graph.legs c top).length, l' (i.cast h) =
      Prod.map id (CutGraph.uncutStrand hP.2.byInputs) (l (i.cast h)))
    (e : ∀ i, signed (((P.graph.legs c top).get i).2 != top)
      ((S.action.F (quot φ (MappedGraph.imageLeg (P := (P.withMap g).toMappedGraph)
          (GGraph.image g (t (.inr c)).2) top i)
        (GGraph.image g (t (.inl _)).2))).obj (P.colouring.colour (t (.inl _)).2)) =
      (S.action.F (l (i.cast h)).1).obj
        (P.colouring.colour (t (.inl (hP.2.legEquiv false (l (i.cast h)).2))).2))
    {θ : ∀ i, signed (((P.graph.legs c top).get i).2 != top)
      (P.colouring.colour (GGraph.leg (t (.inr c)).2 top i)) ≅
        (S.action.F (l' (i.cast h)).1).obj
          ((trackColouring P g hP hA hT).colour (l' (i.cast h)).2)}
    (hθ : ∀ i, θ i ≍ legIso P g hP hA hT ⟨c, top, i⟩) :
    (Colouring.baseIsoOfTracks (P := (P.withMap g).toMappedGraph) P.colouring
        (fun e => (t e).2) c top ≪≫ S.action.unitIso.app _ ≪≫
      rowIso S (fun a => P.colouring.colour (t (.inl (hP.2.legEquiv false a))).2) h
        (fun i => eqToIso (e i))) ≍ rowIso S (trackColouring P g hP hA hT).colour h θ := by
  have key : ∀ {ε : Bool} (_ : ε = true) {A B B' B'' : C} (x : A ≅ (S.action.F 1).obj B)
      {y : A ≅ B''} (_ : x ≪≫ S.action.unitIso.app B ≍ y) (_ : B = B'')
      (h : signed ε B = B'), signedIso (S.action.F 1) x (rfl : ε = ε) ≪≫
        S.action.unitIso.app (signed ε B) ≪≫ eqToIso h ≍ y := by
    rintro _ rfl A B B' B'' x y hy rfl h
    obtain rfl : B = B' := h
    obtain rfl := eq_of_heq hy
    exact heq_of_eq (congrArg (x ≪≫ ·) (Iso.trans_refl _))
  refine (heq_of_eq (tensorIso_unitIso_rowIso _ h _ _)).trans (rowIso_rename
    (V' := (trackColouring P g hP hA hT).colour) (CutGraph.uncutStrand hP.2.byInputs) (fun _ => rfl)
      h h hl fun i => ((hθ i).trans (legIso_heq P g hP hA hT ⟨c, top, i⟩)).trans (key ?_ _
        (ColouredMappedGraph.leg_heq (P := P.withMap g) t c top i) ?_ _).symm).symm
  · exact tip_bne hP.2 ⟨c, top, i⟩
  · exact congrArg (fun a => (S.action.F a).obj _) (ColouredMappedGraph.elem_leg_track
      (P := P.withMap g) t c top i).symm

/-- **The morphism of a coupon along its track is that of the coupon in the filling.** -/
theorem hom_comp_rowIso (c : Fin P.graph.coupons) :
    P.colouring.hom (t (.inr c)).2 ≫
        (rowIso S (trackColouring P g hP hA hT).colour (hP.2.2 c).1
          (l := fun j => ((trackColouring P g hP hA hT).outElem c j, _))
          fun i => strandIso P g hP hA hT ⟨c, true, i⟩).hom =
      (rowIso S (trackColouring P g hP hA hT).colour rfl
          (l := fun j => ((trackColouring P g hP hA hT).inElem c j, _))
          fun i => strandIso P g hP hA hT ⟨c, false, i⟩).hom ≫
        (trackColouring P g hP hA hT).hom c := by
  have key : ∀ {A A' B B' D D' R T : C} {b : A ≅ (S.action.F 1).obj B}
      {b' : A' ≅ (S.action.F 1).obj B'} {i : B ≅ D} {o : B' ≅ D'} {I : A ≅ R} {O : A' ≅ T}
      (m : A ⟶ A') {f : R ⟶ T} (_ : b ≪≫ S.action.unitIso.app B ≪≫ i ≍ I)
      (_ : b' ≪≫ S.action.unitIso.app B' ≪≫ o ≍ O) (_ : D = R) (_ : D' = T)
      (_ : f ≍ i.inv ≫ (S.action.unitIso.inv.app B ≫ b.inv ≫ m ≫ b'.hom ≫
        S.action.unitIso.hom.app B') ≫ o.hom), m ≫ O.hom = I.hom ≫ f := by
    rintro A A' B B' D D' _ _ b b' i o I O m f hI hO rfl rfl hf
    obtain rfl := eq_of_heq hI
    obtain rfl := eq_of_heq hO
    obtain rfl := eq_of_heq hf
    simp
  let Q := ColouredMappedGraph.trackFilling (P := P.withMap g) hP hA hT
  refine key _ (rowIso_heq P g hP hA hT c false rfl (fun i => ?_) _ fun i => ?_)
    (rowIso_heq P g hP hA hT c true (hP.2.2 c).1 (fun i => ?_) _ fun i => ?_) ?_ ?_
      (ColouredCutGraph.hom_ofFilling_heq Q c)
  · exact Prod.ext rfl (CutGraph.strand_ofUncut _ _ _)
  · exact strandIso_heq P g hP hA hT _
  · exact Prod.ext rfl (CutGraph.strand_ofUncut _ _ _)
  · exact strandIso_heq P g hP hA hT _
  · exact (ColouredCutGraph.rowObj_uncut Q (ColouredCutGraph.inputs_uncut Q c)).symm
  · exact (ColouredCutGraph.rowObj_uncut Q (ColouredCutGraph.outputs_uncut Q c)).symm

end FurtherTheory.GraphHQFT

end
