/-
Seams that stay on the strands in the hole of an interaction.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleRing
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.StrandSeams

/-!
# The seams of an interaction stay on the pictures of the whole diagrams

If the seams in the hole of an interaction stay on the strands of the two pictures of the disk,
glued along its ends, then all seams of the interaction stay on the strands of the pictures of the
diagrams before and after it, outside the hole being vertical.

## Main results

* `FurtherTheory.staysOnPictures_actMate`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD _root_.ClarkMorrisonWalker Function Relation
  Sum

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- A function that the arcs of a smoothing keep has one value at the darts of a mark. -/
theorem apply_eq_markDart {P : PD} {o : P.Orientation} {s : P.State} {β : Type*} {F : P.Dart → β}
    (hs : ∀ y, F (P.smooth s y) = F y) (x : P.StateMark o s) {y : P.Dart} (hy : y.1 = x.1.1)
    (ho : o.out y = !x.2) (b : Bool) : F y = F (P.markDart o s (x, b)).1 := by
  obtain ⟨b', rfl⟩ : ∃ b', (P.markDart o s (x, b')).1 = y := by
    refine ⟨o.out (P.rot y), (markDart_eq_sideDart P o s (x, _)).trans ?_⟩
    dsimp only
    rw [← hy]
    exact (P.eq_sideDart o ho rfl).symm
  obtain rfl | rfl : b' = b ∨ b' = !b := by cases b <;> cases b' <;> simp
  · rfl
  · rw [← hs, smooth_eq_markDart, markSide_markDart, Bool.not_not]

/-- Seams stay on the pictures if they do so at the marks. -/
theorem staysOnPictures_of_markPoint {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {s : P.State} {s' : P'.State} {join : TwoPoint P P' → TwoPoint P P' → Prop}
    {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}
    (h : ∀ m b, Quot.mk (PictureStep s s' join) (markPoint m b) =
      Quot.mk _ (markPoint (mate m) b)) : StaysOnPictures join mate := by
  refine fun p => Quot.eqvGen_exact ?_
  rcases p with (d | l) | (d | l)
  · by_cases hd : P.IsDisorientedAt o s d.1
    · have := h (inl (P.markSide o s ⟨d, hd⟩).1) (P.markSide o s ⟨d, hd⟩).2
      simpa [pointSeam, hd, markPoint, markDart_markSide] using this
    · simp [pointSeam, hd]
  · rfl
  · by_cases hd : P'.IsDisorientedAt o' s' d.1
    · have := h (inr (P'.markSide o' s' ⟨d, hd⟩).1) (P'.markSide o' s' ⟨d, hd⟩).2
      simpa [pointSeam, hd, markPoint, markDart_markSide] using this
    · simp [pointSeam, hd]
  · rfl

/-- The composite keeps the directions outside the hole. -/
theorem out_outsideCrossing (y : Σ j, Fin (T j).numCrossings) (p : ZMod 4) :
    (D.composite (withActive L T) J ν hJ).toCode.2.out ((holeCrossing L T).symm (inr y), p) =
      (T y.1).start (inr ⟨y.2, p⟩) :=
  congrArg (fun z : Σ i, Fin (withActive L T i).numCrossings =>
    (withActive L T z.1).start (inr ⟨z.2, p⟩)) (finSigmaFinEquiv.symm_apply_apply
      (⟨y.1.succ, y.2⟩ : Σ i, Fin (withActive L T i).numCrossings))

/-- The mark at a crossing that the state resolves in the disoriented way. -/
theorem markAt_eq_some {X : OrientedTangleDiagram []} {a : Fin X.numCrossings → Bool}
    {c : Fin X.numCrossings} (h : IsDisoriented X a c) (t : Bool) :
    markAt X a c t = some (⟨c, h⟩, t) :=
  dif_pos h

variable {mate : HoleMark L L' → HoleMark L L'}

/-- **Seams that stay on the strands in the hole stay on the pictures of the whole diagrams.** -/
theorem staysOnPictures_actMate
    (hs : StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate) :
    StaysOnPictures (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')) := by
  let C := (D.composite (withActive L T) J ν hJ).toCode
  let C' := (D.composite (withActive L' T) J' ν' hJ').toCode
  let join := ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False
  let F : TwoPoint C.1 C'.1 → Quot (PictureStep a a' join) := Quot.mk _
  have step : ∀ p q, PictureStep a a' join p q → F p = F q := fun _ _ h => Quot.sound h
  let f : CodePoint C → Quot (PictureStep a a' join) := fun u => F (inl u)
  let f' : CodePoint C' → Quot (PictureStep a a' join) := fun v => F (inr v)
  have he : ∀ y, f (inl (C.1.edge y)) = f (inl y) := fun y =>
    (step (inl (inl y)) _ (.inl rfl)).symm
  have he' : ∀ y, f' (inl (C'.1.edge y)) = f' (inl y) := fun y =>
    (step (inr (inl y)) _ (.inl rfl)).symm
  have hsm : ∀ y, f (inl (C.1.smooth a y)) = f (inl y) := fun y =>
    (step (inl (inl y)) _ (.inr (.inl rfl))).symm
  have hsm' : ∀ y, f' (inl (C'.1.smooth a' y)) = f' (inl y) := fun y =>
    (step (inr (inl y)) _ (.inr (.inl rfl))).symm
  let V : DiskPoint L L' → Quot (PictureStep a a' join) :=
    Sum.elim (fun x => placeValue f (inr ⟨0, x⟩)) fun x => placeValue f' (inr ⟨0, x⟩)
  have hV : ∀ {p q}, EqvGen (ClarkMorrisonWalker.StrandStep L L' (holeState L T a)
      (holeState L' T a')) p q → V p = V q := by
    intro p q h
    induction h with
    | rel p q h =>
      rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ | ⟨c, i, rfl, rfl⟩ |
        ⟨e, rfl, rfl⟩
      · exact (placeValue_pair he x).symm
      · exact (placeValue_pair he' x).symm
      · exact (placeValue_smoothing he hsm c i).symm
      · exact (placeValue_smoothing he' hsm' c i).symm
      · obtain ⟨u, hu⟩ := exists_isAtPlace D (withActive L T) J ν hJ (inl (inr ⟨0, e⟩))
        obtain ⟨v, hv⟩ := exists_isAtPlace D (withActive L' T) J' ν' hJ' (inl (inr ⟨0, e⟩))
        have seam : ∀ K, (pieceSetoid D (withActive K T)).r (inl (inr ⟨0, e⟩)) (inr ⟨0, inl e⟩) :=
          fun K => curveSetoid_seam _ _ (inr ⟨0, inl e⟩ : PiecePoint (withActive K T))
        refine (placeValue_eq he (hu.congr (seam L))).trans (Eq.trans ?_
          (placeValue_eq he' (hv.congr (seam L'))).symm)
        exact step (inl u) (inr v) (.inr (.inr (.inl ⟨u, v, _, rfl, rfl,
          (isAtMarkedPoint_iff u _).2 hu, (isAtMarkedPoint_iff v _).2 hv⟩)))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine staysOnPictures_of_markPoint fun n b => ?_
  let E : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a' → Quot (PictureStep a a' join) :=
    fun n => F (markPoint n b)
  show E n = E (actMate D T J ν hJ J' ν' hJ' mate n)
  -- the value at a mark in the hole is the one at its darts
  have low : ∀ x {c : Fin L.numCrossings} {p : Fin 4}, x.1.1 = (holeCrossing L T).symm (inl c) →
      L.start (inr ⟨c, p⟩) = !x.2 → V (inl (inr ⟨c, p⟩)) = E (inl x) := fun x c p hx hp =>
    (placeValue_holeDart he c p).trans (apply_eq_markDart (F := fun y => f (inl y)) hsm x hx.symm
      ((out_holeDart D T J ν hJ (c, p)).trans hp) b)
  have up : ∀ x {c : Fin L'.numCrossings} {p : Fin 4}, x.1.1 = (holeCrossing L' T).symm (inl c) →
      L'.start (inr ⟨c, p⟩) = !x.2 → V (inr (inr ⟨c, p⟩)) = E (inr x) := fun x c p hx hp =>
    (placeValue_holeDart he' c p).trans (apply_eq_markDart (F := fun y => f' (inl y)) hsm' x hx.symm
      ((out_holeDart D T J' ν' hJ' (c, p)).trans hp) b)
  -- the mark at the other end of a seam in the hole
  have hole : ∀ w (n : HoleMark L L') y,
      LiesAtDart L L' (holeState L T a) (holeState L' T a') n y →
      V y = E (holeMarkOr D T J ν hJ J' ν' hJ' w n) := by
    rintro w (⟨c, t⟩ | ⟨c, t⟩) y ⟨hc, p, rfl, hp⟩
    · have hd := (isDisorientedAt_holeCrossing D T J ν hJ (a := a) c).2 hc
      rw [holeMarkOr, markAt_eq_some hd]
      exact low (⟨_, hd⟩, t) rfl hp
    · have hd := (isDisorientedAt_holeCrossing D T J' ν' hJ' (a := a') c).2 hc
      rw [holeMarkOr, markAt_eq_some hd]
      exact up (⟨_, hd⟩, t) rfl hp
  have outside : ∀ {x x' y}, x.1.1 = (holeCrossing L T).symm (inr y) →
      x'.1.1 = (holeCrossing L' T).symm (inr y) → x.2 = x'.2 → E (inl x) = E (inr x') := by
    intro x x' y hx hx' ht
    let p := (C.1.markDart C.2 a (x, b)).1.2
    have e : (C.1.markDart C.2 a (x, b)).1 = ((holeCrossing L T).symm (inr y), p) :=
      Prod.ext ((congrArg Prod.fst (markDart_eq_sideDart C.1 C.2 a (x, b))).trans hx) rfl
    have e' : (C'.1.markDart C'.2 a' (x', b)).1 = ((holeCrossing L' T).symm (inr y), p) := by
      refine (markDart_eq_sideDart C'.1 C'.2 a' (x', b)).trans ?_
      dsimp only
      rw [hx', ← ht]
      have h := C.1.out_sideDart C.2 x.1.1 x.2 b
      rw [← markDart_eq_sideDart C.1 C.2 a (x, b), e] at h
      exact (C'.1.eq_sideDart C'.2 ((out_outsideCrossing y p).trans
        ((out_outsideCrossing y p).symm.trans h.1)) ((out_outsideCrossing y (p + 1)).trans
        ((out_outsideCrossing y (p + 1)).symm.trans h.2))).symm
    refine step _ _ (.inr (.inr (.inr (.inl ⟨inl ⟨y.1, y.2, p⟩, ?_, ?_⟩))))
    · exact congrArg (fun d => inl (inl d)) e
    · exact congrArg (fun d => inr (inl d)) e'
  have dart : ∀ {K : OrientedTangleDiagram s₀} (c : Fin K.numCrossings) (t : Bool),
      ∃ p : Fin 4, K.start (inr ⟨c, p⟩) = !t := fun {K} c t => by
    rcases Bool.eq_or_eq_not (K.start (inr ⟨c, (0 : Fin 4)⟩)) (!t) with h | h
    · exact ⟨0, h⟩
    · exact ⟨0 + 2, (K.start_opp c 0).trans (by rw [h, Bool.not_not])⟩
  rcases n with x | x
  · rcases hh : holeCrossing L T x.1.1 with c | y <;>
      simp only [actMate, hh, Sum.elim_inl, Sum.elim_inr]
    · have hx := ((holeCrossing L T).symm_apply_eq.2 hh.symm).symm
      obtain ⟨p, hp⟩ := dart c x.2
      obtain ⟨y, hy, h⟩ := hs (inl (c, x.2)) (inl (inr ⟨c, p⟩))
        ⟨(isDisorientedAt_holeCrossing D T J ν hJ c).1 (hx ▸ x.1.2), p, rfl, hp⟩
      exact (low x hx hp).symm.trans ((hV h).trans (hole _ _ y hy))
    · by_cases hd : IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
          ((holeCrossing L' T).symm (inr y))
      · rw [markAt_eq_some hd]
        exact outside ((holeCrossing L T).symm_apply_eq.2 hh.symm).symm rfl rfl
      · rw [show markAt _ _ _ _ = none from dif_neg hd]
        rfl
  · rcases hh : holeCrossing L' T x.1.1 with c | y <;>
      simp only [actMate, hh, Sum.elim_inl, Sum.elim_inr]
    · have hx := ((holeCrossing L' T).symm_apply_eq.2 hh.symm).symm
      obtain ⟨p, hp⟩ := dart c x.2
      obtain ⟨y, hy, h⟩ := hs (inr (c, x.2)) (inr (inr ⟨c, p⟩))
        ⟨(isDisorientedAt_holeCrossing D T J' ν' hJ' c).1 (hx ▸ x.1.2), p, rfl, hp⟩
      exact (up x hx hp).symm.trans ((hV h).trans (hole _ _ y hy))
    · by_cases hd : IsDisoriented (D.composite (withActive L T) J ν hJ) a
          ((holeCrossing L T).symm (inr y))
      · rw [markAt_eq_some hd]
        exact (outside rfl ((holeCrossing L' T).symm_apply_eq.2 hh.symm).symm rfl).symm
      · rw [show markAt _ _ _ _ = none from dif_neg hd]
        rfl

end FurtherTheory
