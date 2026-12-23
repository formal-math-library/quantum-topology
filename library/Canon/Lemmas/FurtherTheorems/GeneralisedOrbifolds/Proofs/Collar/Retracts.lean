/-
Bigger colours at the glued faces of a coloured system.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Legs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Map

/-!
# Bigger colours at glued faces

A system of tetrahedra coloured by pairs of an object and a retract of it has two images, with the
small and with the big colours.  They have one map in every Reshetikhin–Turaev theory, when the
small coupons are the big ones between the retracts and every glued face with two different colours
lies at a tetrahedron whose big coupon is the small one extended by zero.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.smallData`,
  `FurtherTheorems.GeneralisedOrbifolds.RetractPair.bigData`: the two images.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.isGraphMap_smallData_iff`: they have one map.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapFigure)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {W : Type} [TopologicalSpace W]
  {B : Set W} {T : TetraSystem W B}

/-- The system with the small colours. -/
def smallData (D : T.DualData (RetractPair C)) : T.DualData C where
  obj a := (D.obj a).fst
  obj_mate a b h := congrArg fst (D.obj_mate a b h)
  coupon t := (D.coupon t).1

/-- The system with the big colours. -/
def bigData (D : T.DualData (RetractPair C)) : T.DualData C where
  obj a := (D.obj a).snd
  obj_mate a b h := congrArg snd (D.obj_mate a b h)
  coupon t := (D.coupon t).2

variable [RightRigidCategory C]

/-- The coupons of the dual graph are those of the system. -/
theorem arrow_coupon (d : T.DualData C) (t : Fin T.card) :
    Arrow.mk (d.colouring.coupon t) = Arrow.mk (d.coupon t) :=
  (Arrow.arrow_mk_eqToHom_comp _ _).trans (Arrow.arrow_mk_comp_eqToHom _ _)

end Data

/-- Equal arrows are cut and extended alike. -/
theorem isCut_congr {C : Type u} [Category.{v} C] {X Y X' Y' : RetractPair C} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) :
    (IsCut f ↔ IsCut g) ∧ (IsExtended f ↔ IsExtended g) := by
  cases h
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Every glued face is at a leg of the coupon on either side. -/
theorem exists_mem_legs {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    {a b : Fin T.card × Fin 4} (ha : T.IsArc a) (hb : T.mate a = some b) :
    (T.arcEquiv ⟨a, ha⟩, false) ∈ T.dualGraph.legs a.1 true ∧
      (T.arcEquiv ⟨a, ha⟩, true) ∈ T.dualGraph.legs b.1 false := by
  have hout : T.outgoing a = true := ha.resolve_right (by simp [hb])
  have hout' : T.outgoing b = false := by simpa [hout] using T.outgoing_mate hb
  have hb' : ¬ T.IsArc b := by simp [IsArc, hout', T.mate_symm _ _ hb]
  obtain ⟨i, hi⟩ := T.exists_port a
  obtain ⟨j, hj⟩ := T.exists_port b
  rw [hout] at hi
  rw [hout'] at hj
  refine ⟨T.mem_legs_iff.2 ⟨i, ?_⟩, T.mem_legs_iff.2 ⟨j, ?_⟩⟩
  · rw [baseAt, hi, Prod.mk.eta, T.arcOf_of_isArc ha]
    rfl
  · rw [baseAt, hj, Prod.mk.eta,
      show T.arcOf b = ⟨a, ha⟩ from Subtype.ext (T.arcOf_val_of_not hb' (T.mate_symm _ _ hb))]
    rfl

section Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- The figure of the dual graph with the colours carried along a functor. -/
theorem mapFigure_ribbons (F : RetractPair C ⥤ C) {D : T.DualData (RetractPair C)}
    {d : T.DualData C} (hobj : ∀ a, F.obj (D.obj a) = d.obj a)
    (hc : ∀ t, F.mapArrow.obj (Arrow.mk (D.coupon t)) = Arrow.mk (d.coupon t)) (hT : T.IsRegular)
    (hD : D.MarksMatch (S := surface const S) (S' := surface const S') (W := V))
    (hd : d.MarksMatch (S := S) (S' := S') (W := V)) :
    mapFigure F (D.ribbons (S := surface const S) (S' := surface const S') (W := V) hT hD).figure =
      (d.ribbons hT hd).figure := by
  have hcol (t) : F.mapArrow.obj (Arrow.mk (D.colouring.coupon t)) =
      Arrow.mk (d.colouring.coupon t) :=
    (congrArg F.mapArrow.obj (arrow_coupon D t)).trans ((hc t).trans (arrow_coupon d t).symm)
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, hint, Sigma.ext rfl (heq_of_eq (Prod.ext rfl
      (Prod.ext rfl (hobj _))))⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩, Sigma.ext rfl (heq_of_eq (Prod.ext rfl
      (Prod.ext rfl (hobj _))))⟩
  · rintro ⟨⟨x, y⟩, ⟨c, rfl, h⟩, rfl⟩
    exact ⟨c, hcol c, h⟩
  · rintro ⟨c, hw, h⟩
    exact ⟨(w.1, Arrow.mk (D.colouring.coupon c)), ⟨c, rfl, h⟩,
      Prod.ext rfl ((hcol c).trans hw.symm)⟩

omit [RightRigidCategory C] in
/-- Marked points match with constant pairs at the free faces when they match with the colours. -/
theorem marksMatch_iff {D : T.DualData (RetractPair C)} {d : T.DualData C}
    (h : ∀ a, T.mate a = none → D.obj a = const.obj (d.obj a)) :
    D.MarksMatch (S := surface const S) (S' := surface const S') (W := V) ↔
      d.MarksMatch (S := S) (S' := S') (W := V) := by
  refine ⟨fun hD => ⟨fun a ha => ?_, fun p hp => hD.bottom _ ⟨p, hp, rfl⟩,
    fun p hp => hD.top _ ⟨p, hp, rfl⟩⟩, fun hd => ⟨fun a ha => ?_, ?_, ?_⟩⟩
  · rcases hD.free a ha with ⟨_, ⟨p, hp, rfl⟩, h₁, h₂⟩ | ⟨_, ⟨p, hp, rfl⟩, h₁, h₂⟩
    exacts [Or.inl ⟨p, hp, congrArg fst (h₁.trans (h a ha)), h₂⟩,
      Or.inr ⟨p, hp, congrArg fst (h₁.trans (h a ha)), h₂⟩]
  · rcases hd.free a ha with ⟨p, hp, h₁, h₂⟩ | ⟨p, hp, h₁, h₂⟩
    exacts [Or.inl ⟨_, ⟨p, hp, rfl⟩, (congrArg const.obj h₁).trans (h a ha).symm, h₂⟩,
      Or.inr ⟨_, ⟨p, hp, rfl⟩, (congrArg const.obj h₁).trans (h a ha).symm, h₂⟩]
  · rintro _ ⟨p, hp, rfl⟩
    exact hd.bottom p hp
  · rintro _ ⟨p, hp, rfl⟩
    exact hd.top p hp

end Figures

section Theory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

/-- **Bigger colours at glued faces keep the map.** -/
theorem isGraphMap_smallData_iff (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {D : T.DualData (RetractPair C)} (hcut : ∀ t, IsCut (D.coupon t))
    (hfree : ∀ a, T.mate a = none → D.obj a = const.obj (D.obj a).fst)
    (hext : ∀ a b, T.mate a = some b → ¬ IsIso (D.obj a).retract.i →
      IsExtended (D.coupon a.1) ∨ IsExtended (D.coupon b.1)) {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (smallData D).IsGraphMap Z.map n m ↔ (bigData D).IsGraphMap Z.map n m := by
  have hfree' (a) (ha : T.mate a = none) : D.obj a = const.obj (D.obj a).snd :=
    (hfree a ha).trans (congrArg const.obj (congrArg snd (hfree a ha)).symm)
  have key : ∀ (e : V.carrier ≃ₜ V.carrier)
      (hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
      (q : ℝ → S.surface.carrier → S.surface.carrier)
      (q' : ℝ → S'.surface.carrier → S'.surface.carrier) (hT : (T.map e hB).IsRegular)
      (hD : (D.map e hB).MarksMatch (S := surface const S) (S' := surface const S') (W := V)),
      IsSmoothingTrack S q → IsSmoothingTrack S' q' → (∀ y, e (V.inEnd y) = V.inEnd (q 1 y)) →
        (∀ y, e (V.outEnd y) = V.outEnd (q' 1 y)) →
          ∃ m' : Z.obj S ⟶ Z.obj S', (smallData D).IsGraphMap Z.map n m' ∧
            (bigData D).IsGraphMap Z.map n m' := by
    intro e hB q q' hT hD hq hq' hin hout
    let R := (D.map e hB).ribbons (S := surface const S) (S' := surface const S') (W := V) hT hD
    obtain ⟨F⟩ := R.exists_reading
    let M : DecoratedCobordism (surface const S) (surface const S') := ⟨V, F.cobordismGraph, n⟩
    have hM : IsRecoloured M.graph.figure := by
      refine isRecoloured_of_exists_leg F.cobordismGraph
        (fun t => (isCut_congr (arrow_coupon (D.map e hB) t)).1.2 (hcut t)) fun r hi => ?_
      obtain ⟨⟨a, ha⟩, rfl⟩ := (T.map e hB).arcEquiv.surjective r
      have hcol : F.cobordismGraph.diagram.colouring.ribbon ((T.map e hB).arcEquiv ⟨a, ha⟩) =
          D.obj a := congrArg (fun c : (T.map e hB).Arc => D.obj c.1)
        ((T.map e hB).arcEquiv.symm_apply_apply ⟨a, ha⟩)
      rw [hcol] at hi
      cases hm : T.mate a with
      | none =>
        rw [hfree a hm] at hi
        exact absurd (inferInstanceAs (IsIso (𝟙 (D.obj a).fst))) hi
      | some b =>
        obtain ⟨h₁, h₂⟩ := exists_mem_legs (T.map e hB) ha hm
        obtain h | h := hext a b hm hi
        · exact ⟨_, _, _, h₁, (isCut_congr (arrow_coupon (D.map e hB) a.1)).2.2 h⟩
        · exact ⟨_, _, _, h₂, (isCut_congr (arrow_coupon (D.map e hB) b.1)).2.2 h⟩
    have hs : ((smallData D).map e hB).MarksMatch (S := S) (S' := S') (W := V) :=
      (marksMatch_iff hfree).1 hD
    have hb : ((bigData D).map e hB).MarksMatch (S := S) (S' := S') (W := V) :=
      (marksMatch_iff hfree').1 hD
    refine ⟨Z.map (smallImage M), ⟨e, hB, q, q', hT, hs, (smallImage M).graph, hq, hq', hin, hout,
      ?_, rfl⟩, e, hB, q, q', hT, hb, (bigImage M).graph, hq, hq', hin, hout, ?_,
        map_small_eq_map_big hθ hr Z M hM⟩
    · exact (figure_graph _ _).trans ((congrArg (mapFigure small) F.figure_cobordismGraph).trans
        (mapFigure_ribbons small (fun _ => rfl) (fun _ => rfl) hT hD hs))
    · exact (figure_graph _ _).trans ((congrArg (mapFigure big) F.figure_cobordismGraph).trans
        (mapFigure_ribbons big (fun _ => rfl) (fun _ => rfl) hT hD hb))
  constructor
  · intro h
    obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, -, -⟩ := id h
    obtain ⟨m', h₁, h₂⟩ := key e hB q q' hT ((marksMatch_iff hfree).2 hd) hq hq' hin hout
    exact h.eq Z.isGraphTQFT.1 h₁ ▸ h₂
  · intro h
    obtain ⟨e, hB, q, q', hT, hd, G, hq, hq', hin, hout, -, -⟩ := id h
    obtain ⟨m', h₁, h₂⟩ := key e hB q q' hT ((marksMatch_iff hfree').2 hd) hq hq' hin hout
    exact h.eq Z.isGraphTQFT.1 h₂ ▸ h₁

end Theory

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
