import Canon.Bridge.Proofs.BarNatan.Exist.SlidSubtangle
import Canon.Lemmas.Links3.Proofs.Khovanov.RecordMoves

/-!
# Third moves of codes are moves of records

A triangle of a planar code is a small tangle of a record of the diagram, once its face has been
cleared, and the record with the third move inside that tangle has the code with the triangle slid.

## Main result

* `Published3.Links.MovieSteps.isRecordStep_of_isReidemeisterThree`
-/

open BarNatan ArcDiagram OrientedTangleDiagram OrientedPlanarArcCode
open Canon (LinkDiagram UnorientedDiagram)

namespace Published3.Links.MovieSteps

section Slide

variable {D E : LinkDiagram} (M : D.Relabelling E) (z : Fin 3 → Fin D.numCrossings × Fin 4)
  (x : Fin D.numCrossings × Fin 4)

/-- A renumbering carries the sides of a triangle along. -/
theorem isSideOf_map : E.IsSideOf (fun k => Prod.map M.crossing id (z k))
    (Prod.map M.crossing id x) ↔ D.IsSideOf z x := by
  have hinj := M.crossing.injective.prodMap (Function.injective_id (α := Fin 4))
  refine exists_congr fun k => or_congr hinj.eq_iff ?_
  rw [← M.edge_eq]
  exact hinj.eq_iff

/-- A renumbering carries the slide of a triangle along. -/
theorem slideMove_map : E.slideMove (fun k => Prod.map M.crossing id (z k))
    (Prod.map M.crossing id x) = Prod.map M.crossing id (D.slideMove z x) := by
  have hs := isSideOf_map M z
  unfold LinkDiagram.slideMove
  by_cases h₁ : D.IsSideOf z x
  · rw [if_pos h₁, if_pos ((hs x).2 h₁), ← M.edge_eq]
    rfl
  rw [if_neg h₁, if_neg (mt (hs x).1 h₁), show E.opposite (Prod.map M.crossing id x) =
    Prod.map M.crossing id (D.opposite x) from rfl]
  by_cases h₂ : D.IsSideOf z (D.opposite x)
  · rw [if_pos h₂, if_pos ((hs _).2 h₂), M.edge_eq]
  · rw [if_neg h₂, if_neg (mt (hs _).1 h₂)]

/-- Sliding a triangle of a code and the same triangle of a renumbered code gives the same code. -/
theorem isIso_of_slide {D' E' : LinkDiagram} {φ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (F : D.SlidTriangle (D.edgeAlong φ)) (hl : D'.numFreeCircles = D.numFreeCircles)
    (hp : ∀ x, D'.isPositive (φ x) = D.isPositive x)
    {leave : Fin 3 → Fin E.numCrossings × Fin 4}
    (hleave : ∀ k, Prod.map M.crossing id (F.leave k) = leave k)
    {e : Fin E.numCrossings ≃ Fin E'.numCrossings} (hl' : E'.numFreeCircles = E.numFreeCircles)
    (hp' : ∀ x, E'.isPositive (e x) = E.isPositive x)
    (he : ∀ x, Prod.map e id (E.slideMove leave (E.edge x)) =
      E'.edge (Prod.map e id (E.slideMove leave x))) : E'.IsIso D' := by
  refine LinkDiagram.IsIso.symm ⟨?_, φ.symm.trans (M.crossing.trans e), fun y => ?_, fun y => ?_⟩
  · exact hl.trans ((isIso_of_relabelling M).1.trans hl'.symm)
  · obtain ⟨x, rfl⟩ := φ.surjective y
    simp [hp, hp', M.isPositive_eq]
  · obtain ⟨x, rfl⟩ : ∃ x, Prod.map φ id x = y :=
      ⟨(φ.symm y.1, y.2), Prod.ext (φ.apply_symm_apply _) rfl⟩
    have hφ : ∀ z : Fin D.numCrossings × Fin 4, Prod.map (φ.symm.trans (M.crossing.trans e)) id
        (Prod.map φ id z) = Prod.map e id (Prod.map M.crossing id z) := fun z =>
      congrArg (fun c => (e (M.crossing c), z.2)) (φ.symm_apply_apply z.1)
    have hslide : ∀ x, Prod.map M.crossing id (D.slideMove F.leave x) =
        E.slideMove leave (Prod.map M.crossing id x) := fun x => by
      rw [← slideMove_map, funext hleave]
    rw [← LinkDiagram.map_edgeAlong, F.slide, hφ, hφ, hslide, M.edge_eq, he, ← hslide, F.move_move]

end Slide

/-- The slot of the code at a marked point. -/
theorem dartSlot_eq_of_slotEnd {U : OrientedTangleDiagram []} {c : Fin U.numCrossings} {p : Fin 4}
    {x : Fin U.numCrossings × Fin 4}
    (h : (Sum.inr ⟨c, p⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) = slotEnd U x) :
    U.dartSlot c p = x := by
  obtain ⟨x, q⟩ := x
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr_injective h)
  obtain rfl := eq_of_heq h
  exact (Equiv.symm_apply_eq (U.toPD.slotDart U.toOrientation)).2 rfl

/-- If the triangle of a third move is in a record and its slide gives a second code, the two codes
are those of a third move and of its inverse. -/
theorem isRecordStep_of_slide {h : Equiv.Perm (Fin 3)} {a b c : Bool} {U : OrientedTangleDiagram []}
    (S : Subtangle U (triangle h a b c)) {leave : Fin 3 → Fin U.linkCode.numCrossings × Fin 4}
    (hleave : ∀ j, S.dart (triangleSideStart j) = slotEnd U (leave j)) {E : LinkDiagram}
    (hl : E.numFreeCircles = U.linkCode.numFreeCircles)
    {e : Fin U.linkCode.numCrossings ≃ Fin E.numCrossings}
    (hp : ∀ x, E.isPositive (e x) = U.linkCode.isPositive x)
    (he : ∀ x, Prod.map e id (U.linkCode.slideMove leave (U.linkCode.edge x)) =
      E.edge (Prod.map e id (U.linkCode.slideMove leave x))) :
    IsRecordStep .reidemeister U.linkCode E ∧ IsRecordStep .reidemeister E U.linkCode := by
  have hL := isCutShape_triangle h a b c
  let D := S.code hL
  let T := S.restPieces
  obtain ⟨m, J, hJ⟩ := D.exists_isRegionGluing (withActive (triangle' h a b c) T)
  let ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T) := (Fintype.equivFin _).symm
  let M : (S.record hL).linkCode.Relabelling U.linkCode :=
    OrientedTangleDiagram.IsRelabelling.relabelling (S.isRelabelling_record hL)
  have hM : ∀ j, Prod.map M.crossing id (sideSlot D T (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) j) = leave j := fun j =>
    ((S.isRelabelling_record hL).dartSlot_map _ _).symm.trans (dartSlot_eq_of_slotEnd
      ((S.relabel_recordEnd hL 0 (triangleSideStart j)).trans (hleave j)))
  let F := slidTriangle D T (S.fillRegion hL) (S.fillOrder hL) (S.isRegionGluing_fillRegion hL)
    J ν hJ
  have hl' := Fintype.card_congr (loopTransfer D (triangleTransfer h a b c) T
    (J := S.fillRegion hL) (ν := S.fillOrder hL) (hJ := S.isRegionGluing_fillRegion hL)
    (J' := J) (ν' := ν) (hJ' := hJ)).symm
  rw [Fintype.card_fin, Fintype.card_fin] at hl'
  have hE : E.IsIso (secondRecord D T J ν hJ).linkCode := isIso_of_slide M F hl'
    (isPositive_triangleCrossing D T _ _ _ J ν hJ) hM hl hp he
  exact ⟨⟨_, _, MovieStep.act D (.r3 h a b c) T (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL) J ν hJ, (isIso_of_relabelling M).symm, hE, rfl⟩,
    ⟨_, _, MovieStep.act D (.r3Inv h a b c) T J ν hJ (S.fillRegion hL) (S.fillOrder hL)
      (S.isRegionGluing_fillRegion hL), hE, (isIso_of_relabelling M).symm, rfl⟩⟩

variable {D D' : LinkDiagram}

/-- A triangle of a planar code can be slid in a record. -/
theorem isRecordStep_of_isReidemeisterThree (hD : D.IsPlanar) (h : D.IsReidemeisterThree D') :
    IsRecordStep .reidemeister D D' ∧ IsRecordStep .reidemeister D' D := by
  obtain ⟨U, hU⟩ := exists_record hD
  obtain ⟨hl, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h₁, h₂, h₃, hs, ht⟩, hp, he⟩ :=
    OrientedMoveCodes.isReidemeisterThree_congr hU (LinkDiagram.isIso_refl _) h
  -- the triangle in the record
  let leave : Fin 3 → Fin U.linkCode.numCrossings × Fin 4 := ![(a, s), (b, t + 1), (c, u + 1)]
  let f : Fin 3 → Fin U.numCrossings := ![a, c, b]
  let k : Fin 3 → Fin 4 := ![s - 1, u - 1, t - 2]
  have hleave : ∀ j, (f (triangleSideStart j).1,
      (triangleSideStart j).2 + k (triangleSideStart j).1) = leave j := by
    intro j
    fin_cases j
    · exact Prod.ext rfl ((by decide : ∀ s : Fin 4, (1 : Fin 4) + (s - 1) = s) s)
    · exact Prod.ext rfl ((by decide : ∀ s : Fin 4, (3 : Fin 4) + (s - 2) = s + 1) t)
    · exact Prod.ext rfl ((by decide : ∀ s : Fin 4, (2 : Fin 4) + (s - 1) = s + 1) u)
  have hside : ∀ j, U.linkCode.edge (leave j) = ((leave (j + 1)).1, (leave (j + 1)).2 - 1) := by
    intro j
    fin_cases j
    · exact h₁.trans (Prod.ext rfl (add_sub_cancel_right _ _).symm)
    · exact h₂.trans (Prod.ext rfl (add_sub_cancel_right _ _).symm)
    · exact h₃.trans (Prod.ext rfl ((by decide : ∀ s : Fin 4, s + 3 = s - 1) s))
  have hend : ∀ j, (f (triangleSideStart j).1,
      (triangleSideStart j).2 - 1 + k (triangleSideStart j).1) = ((leave j).1, (leave j).2 - 1) :=
    fun j => by
      rw [← hleave j]
      exact Prod.ext rfl (sub_add_eq_add_sub _ _ _)
  obtain ⟨h, -, hh⟩ := exists_triangle_oddOver ![true, decide (u - 1 = 0 ∨ u - 1 = 2), false]
    ⟨0, rfl, rfl⟩
  obtain ⟨a', b', c', habc⟩ := exists_triangle_start fun j => U.linkCode.isOutgoing (leave j)
  let L := triangle h a' b' c'
  have hedge : ∀ y y', L.arcs.pair (Sum.inr y) = Sum.inr y' →
      U.linkCode.edge (f y.1, y.2 + k y.1) = (f y'.1, y'.2 + k y'.1) := by
    intro y y' hy
    obtain ⟨i, rfl | hi⟩ := (isSide_triangle_iff h a' b' c' y).2 ⟨y', hy⟩
    · obtain rfl := Sum.inr_injective ((pair_triangleSideStart h a' b' c' i).symm.trans hy)
      exact (congrArg _ (hleave i)).trans ((hside i).trans (hend (i + 1)).symm)
    · obtain rfl : triangleSideStart i = y' := Sum.inr_injective
        (((L.arcs.pair_pair _).symm.trans (congrArg L.arcs.pair hi)).trans hy)
      obtain rfl := Sum.inr_injective ((pair_triangleSideStart h a' b' c' i).symm.trans hi)
      refine (congrArg _ ((hend (i + 1)).trans (hside i).symm)).trans ?_
      exact (U.linkCode.edge_edge _).trans (hleave i).symm
  have hstart : ∀ y, L.start (Sum.inr y) = U.linkCode.isOutgoing (f y.1, y.2 + k y.1) := by
    have k₀ : ∀ j, L.start (Sum.inr (triangleSideStart j)) = U.linkCode.isOutgoing (leave j) :=
      habc
    have k₁ : ∀ j, L.start (Sum.inr ⟨(triangleSideStart (j + 1)).1,
        (triangleSideStart (j + 1)).2 - 1⟩) =
          U.linkCode.isOutgoing ((leave (j + 1)).1, (leave (j + 1)).2 - 1) := fun j => by
      rw [← hside, U.linkCode.isOutgoing_edge, ← k₀, ← L.start_pair]
      exact congrArg L.start (pair_triangleSideStart h a' b' c' j).symm
    have k₂ : ∀ y : Σ _ : Fin 3, Fin 4,
        L.start (Sum.inr y) = U.linkCode.isOutgoing (f y.1, y.2 + k y.1) →
          L.start (Sum.inr ⟨y.1, y.2 + 2⟩) =
            U.linkCode.isOutgoing (f y.1, y.2 + 2 + k y.1) := fun y hy => by
      rw [add_right_comm]
      exact (L.start_opp y.1 y.2).trans
        ((congrArg (! ·) hy).trans (U.linkCode.isOutgoing_opposite _).symm)
    have k₃ := fun j => (k₀ j).trans (congrArg U.linkCode.isOutgoing (hleave j).symm)
    have k₄ := fun j => (k₁ j).trans (congrArg U.linkCode.isOutgoing (hend (j + 1)).symm)
    intro y
    obtain ⟨j, rfl | rfl | rfl | rfl⟩ := triangle_dart_cases y
    · exact k₃ j
    · exact k₄ j
    · exact k₂ _ (k₃ j)
    · have := k₂ _ (k₄ j)
      rwa [show ∀ p : Fin 4, p - 1 + 2 = p + 1 from by decide] at this
  obtain ⟨S, hS, hSd⟩ := exists_subtangle U (L := L) (isCutShape_triangle h a' b' c') (f := f)
    (k := k) (fun i j hij => by
      change Fin 3 at i j
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd hij hca.symm, absurd hij hab, absurd hij hca, rfl, absurd hij hbc.symm,
        absurd hij hab.symm, absurd hij hbc, rfl]) hedge
    (fun i => by
      refine (congrFun hh i).trans ?_
      change Fin 3 at i
      fin_cases i
      · exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 1 → true = decide (s - 1 = 0 ∨ s - 1 = 2))
          s hs
      · rfl
      · exact (by decide : ∀ s : Fin 4, (s : ℕ) % 2 = 1 → false = decide (s - 2 = 0 ∨ s - 2 = 2))
          t ht) hstart (y₀ := triangleSideStart 0) (by
      show ∀ q : Fin 6, firstRegion (Sum.inl q) ≠ firstRegion (Sum.inr (triangleSideStart 0))
      decide +kernel)
  -- the slide of the code
  let T₀ : U.linkCode.SlidTriangle fun x =>
      U.linkCode.slideMove leave (U.linkCode.edge (U.linkCode.slideMove leave x)) :=
    ⟨leave, 1, .inl rfl, fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [rfl, absurd hij hab, absurd hij hca.symm, absurd hij hab.symm, rfl, absurd hij hbc,
        absurd hij hca, absurd hij hbc.symm, rfl], hside, fun _ => rfl⟩
  have hslide : ∀ x, U.linkCode.triangleSlide a b c s t u x = U.linkCode.slideMove leave x :=
    fun x => by
      have h := T₀.triangleSlide_eq_slideMove rfl x
      rwa [show U.linkCode.edge (T₀.leave 0) = (b, t) from h₁,
        show U.linkCode.edge (T₀.leave 1) = (c, u) from h₂] at h
  have he' : ∀ x, Prod.map e id (U.linkCode.slideMove leave (U.linkCode.edge x)) =
      D'.edge (Prod.map e id (U.linkCode.slideMove leave x)) := fun x => by
    rw [← hslide, ← hslide]
    exact he x
  have key := isRecordStep_of_slide S (E := D') (leave := leave) (fun j =>
    (hSd (triangleSideStart j)).trans (congrArg (slotEnd U) (hleave j))) hl hp he'
  exact ⟨key.1.congr hU (LinkDiagram.isIso_refl _), key.2.congr (LinkDiagram.isIso_refl _) hU⟩

end Published3.Links.MovieSteps
