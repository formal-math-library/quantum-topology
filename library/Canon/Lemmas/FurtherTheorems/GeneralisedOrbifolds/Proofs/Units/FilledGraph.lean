/-
Graphs with added ribbons of the unit colour look the same in a strict model.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.DropUnits
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ErasedFigure
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.LiftedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.Stubs

/-!
# Graphs with added ribbons of the unit colour

To a ribbon graph in a bordism ribbons of the unit colour can be added, which may end at its coupons
or at new marked points of the unit colour.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsFilledGraph`: a graph with such ribbons.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.IsFilledGraph.eraseFigure_eq`: in a strict model of the
  category they are not seen.
-/

open CategoryTheory DefectTQFT DGGPR MonoidalCategory RibbonGraphB Set
open DefectTQFT.RT.Recolour (liftMark)
open LatticeConjectures.Skein (IsStrictOnObjects mapFigure)
open FurtherNotions.KirbyPlug (IsStrict)

universe v u v' u'

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {A : Set (MarkedPoint C S.surface)}
  {A' : Set (MarkedPoint C S'.surface)} {hA : A ⊆ S.marks} {hA' : A' ⊆ S'.marks}
  {W : BordismB S.surface S'.surface}

/-- The graph `G'` is the graph `G` with more ribbons of the unit colour, also at the coupons, whose
legs all point upwards. -/
structure IsFilledGraph
    (G : CobordismGraph (S := partSurface S A hA) (S' := partSurface S' A' hA') W)
    (G' : CobordismGraph (S := S) (S' := S') W) : Prop where
  mem_iff : ∀ z, z.2.2.2 ≠ 𝟙_ C → (z ∈ G.figure.1 ↔ z ∈ G'.figure.1)
  exists_coupon : ∃ q : Fin G.diagram.graph.coupons ≃ Fin G'.diagram.graph.coupons, ∀ c,
    (∃ h h', IsSameCoupon (G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c))
      (G'.chart h' ∘ unitSquare.domRestrict (G'.diagram.plaque (q c)))) ∧
    ∃ x : Bool → List (Option C),
      IsFilled (x false) (x true) (Arrow.mk (G.diagram.colouring.coupon c))
        (Arrow.mk (G'.diagram.colouring.coupon (q c))) ∧
      ∀ top, (∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b !top) ∧
        (∀ b ∈ G'.diagram.graph.legs (q c) top, G'.diagram.graph.upward b !top) ∧
        (G.diagram.graph.legs c top).map (G.diagram.colouring.ribbon ·.1) = (x top).reduceOption ∧
        (G'.diagram.graph.legs (q c) top).map (G'.diagram.colouring.ribbon ·.1) =
          (x top).map (·.getD (𝟙_ C))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A base whose legs point upwards carries the product of their colours. -/
theorem baseColour_eq_of_upward {B : Type u'} [Category.{v'} B] [MonoidalCategory B]
    [RightRigidCategory B] {Γ : RibbonGraphB} {s : C → B} {col : Fin Γ.ribbons → C}
    {c : Fin Γ.coupons} {top : Bool} (h : ∀ b ∈ Γ.legs c top, Γ.upward b !top) {L : List C}
    (hL : (Γ.legs c top).map (col ·.1) = L) :
    Γ.baseColour (fun r => s (col r)) c top = tensorList (L.map s) := by
  subst hL
  rw [List.map_map]
  exact congrArg tensorList (List.map_congr_left fun b hb => if_pos (h b hb))

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V] [IsStrict V]
  {F : V ⥤ C} [F.Monoidal] [F.Full] [F.Faithful] {s : C → IsoGraph F}

/-- **Added ribbons of the unit colour are not seen in a strict model.** -/
theorem IsFilledGraph.eraseFigure_eq
    {G : CobordismGraph (S := partSurface S A hA) (S' := partSurface S' A' hA') W}
    {G' : CobordismGraph (S := S) (S' := S') W} (h : IsFilledGraph G G')
    (hF : IsStrictOnObjects (IsoGraph.snd : IsoGraph F ⥤ C))
    (hs : ∀ c, IsoGraph.snd.obj (s c) = c) (hs1 : s (𝟙_ C) = 𝟙_ (IsoGraph F)) :
    eraseFigure (mapFigure IsoGraph.fst (liftGraph hF hs G).figure) =
      eraseFigure (mapFigure IsoGraph.fst (liftGraph hF hs G').figure) := by
  obtain ⟨hmem, q, hq⟩ := h
  have hcolour : ∀ {c : C}, IsoGraph.fst.obj (s c) ≠ 𝟙_ V → c ≠ 𝟙_ C := fun h e =>
    h (congrArg IsoGraph.left ((congrArg s e).trans hs1))
  have hget : ∀ L : List (Option C), (L.map (·.getD (𝟙_ C))).map s =
      (L.map (Option.map s)).map (·.getD (𝟙_ (IsoGraph F))) := fun L => by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    cases a
    exacts [hs1, rfl]
  have hsnd : ∀ L : List (Option C), (L.map (Option.map s)).map (Option.map IsoGraph.snd.obj) =
      L := fun L => by
    rw [List.map_map]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id L)
    cases a
    exacts [rfl, congrArg some (hs _)]
  have harrow : ∀ c, IsoGraph.fst.mapArrow.obj
      (Arrow.mk ((liftGraph hF hs G).diagram.colouring.coupon c)) = IsoGraph.fst.mapArrow.obj
        (Arrow.mk ((liftGraph hF hs G').diagram.colouring.coupon (q c))) := fun c => by
    obtain ⟨-, x, hx, hlegs⟩ := hq c
    have hl (top : Bool) := (baseColour_eq_of_upward (s := s) (hlegs top).1 (hlegs top).2.2.1).trans
      (congrArg tensorList List.reduceOption_map.symm)
    have hl' (top : Bool) := (baseColour_eq_of_upward (s := s) (hlegs top).2.1
      (hlegs top).2.2.2).trans (congrArg tensorList (hget (x top)))
    exact mapArrow_fst_eq_of_isFilled (hl false) (hl true) (hl' false) (hl' true)
      ((congr (congr (congrArg₂ IsFilled (hsnd _) (hsnd _)) (mapArrow_coupon_liftGraph hF hs G c))
        (mapArrow_coupon_liftGraph hF hs G' (q c))).mpr hx)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨_, hy, rfl⟩, hz⟩
    obtain ⟨y, h, rfl⟩ := (fst_figure_liftGraph hF hs G).le hy
    exact ⟨⟨_, (fst_figure_liftGraph hF hs G').ge ⟨y, (hmem y (hcolour hz)).1 h, rfl⟩, rfl⟩, hz⟩
  · rintro ⟨⟨_, hy, rfl⟩, hz⟩
    obtain ⟨y, h, rfl⟩ := (fst_figure_liftGraph hF hs G').le hy
    exact ⟨⟨_, (fst_figure_liftGraph hF hs G).ge ⟨y, (hmem y (hcolour hz)).2 h, rfl⟩, rfl⟩, hz⟩
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    obtain ⟨_, _, ⟨c, rfl⟩, e, hc⟩ := ((liftGraph hF hs G).mem_figure_snd_iff w).1 hw
    obtain ⟨⟨_, h', hsame⟩, -⟩ := hq c
    exact ⟨⟨(w.1, _), ((liftGraph hF hs G').mem_figure_snd_iff _).2
      ⟨h', _, ⟨q c, rfl⟩, rfl, hsame.symm.trans hc⟩, Prod.ext rfl ((harrow c).symm.trans
        (congrArg IsoGraph.fst.mapArrow.obj e.symm))⟩, hz⟩
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    obtain ⟨_, _, ⟨c, rfl⟩, e, hc⟩ := ((liftGraph hF hs G').mem_figure_snd_iff w).1 hw
    obtain ⟨c, rfl⟩ := q.surjective c
    obtain ⟨⟨h, _, hsame⟩, -⟩ := hq c
    exact ⟨⟨(w.1, _), ((liftGraph hF hs G).mem_figure_snd_iff _).2
      ⟨h, _, ⟨c, rfl⟩, rfl, hsame.trans hc⟩, Prod.ext rfl ((harrow c).trans
        (congrArg IsoGraph.fst.mapArrow.obj e.symm))⟩, hz⟩

end FurtherTheorems.GeneralisedOrbifolds

end
