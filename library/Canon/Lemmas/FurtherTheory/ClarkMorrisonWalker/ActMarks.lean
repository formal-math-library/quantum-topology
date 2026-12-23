/-
The marks and the seams of interactions inside diagrams.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCurves
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OuterCurves

/-!
# The marks and the seams of an interaction

The marks between which the seams of an interaction inside a diagram run lie in its hole or outside.
In the hole the seams are given, outside they are vertical.  So they pair all marks if they pair
those in the hole.

## Main results

* `FurtherTheory.isSeamPairing_actMate`: seams that pair the marks in the hole pair all marks.
* `FurtherTheory.apply_markPoint_actMate`: functions of the points that are constant along seams.
-/

noncomputable section

namespace FurtherTheory

open BarNatan Diagram Diagram.PD _root_.ClarkMorrisonWalker Function OutsideEntries Sum

section Mark

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {s : P.State} {s' : P'.State}
  {M : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}

/-- At a side of a mark the seam leads to the same side of the mark at its other end. -/
theorem pointSeam_markPoint (n : P.StateMark o s ⊕ P'.StateMark o' s') (b : Bool) :
    pointSeam M (markPoint n b) = markPoint (M n) b := by
  rcases n with x | x
  · show pointSeam M (inl (inl (P.markDart o s (x, b)).1)) = _
    simp only [pointSeam]
    rw [dif_pos (P.markDart o s (x, b)).2, markSide_markDart]
  · show pointSeam M (inr (inl (P'.markDart o' s' (x, b)).1)) = _
    simp only [pointSeam]
    rw [dif_pos (P'.markDart o' s' (x, b)).2, markSide_markDart]

/-- A function keeps its value across seams if it does so at the marks. -/
theorem apply_pointSeam {β : Type*} {F : TwoPoint P P' → β}
    (h : ∀ n b, F (markPoint (M n) b) = F (markPoint n b)) (p : TwoPoint P P') :
    F (pointSeam M p) = F p := by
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

/-- The dart at a side of a mark is told by its directions. -/
theorem markPoint_left_eq {x : P.StateMark o s} {b : Bool} {p : ZMod 4}
    (hx : o.out (x.1.1, p) = !x.2) (hb : o.out (x.1.1, p + 1) = b) :
    markPoint (D' := P') (o' := o') (s' := s') (inl x) b = inl (inl (x.1.1, p)) :=
  congrArg (fun d => inl (inl d)) ((P.markDart_eq_sideDart o s (x, b)).trans
    (P.eq_sideDart o hx hb).symm)

theorem markPoint_right_eq {x : P'.StateMark o' s'} {b : Bool} {p : ZMod 4}
    (hx : o'.out (x.1.1, p) = !x.2) (hb : o'.out (x.1.1, p + 1) = b) :
    markPoint (D := P) (o := o) (s := s) (inr x) b = inr (inl (x.1.1, p)) :=
  congrArg (fun d => inr (inl d)) ((P'.markDart_eq_sideDart o' s' (x, b)).trans
    (P'.eq_sideDart o' hx hb).symm)

/-- An involution of the marks of two states is a seam pairing if it pairs the sinks below and the
sources above with the other marks. -/
theorem isSeamPairing_stateMate
    (h : ∀ n, M (M n) = n ∧ Sum.elim (fun x => x.2) (fun x => !x.2) (M n) =
      !Sum.elim (fun x => x.2) (fun x => !x.2) n) : IsSeamPairing (stateMate M) := by
  have hentry : ∀ n : P.StateMark o s ⊕ P'.StateMark o' s',
      EndMark.isEntry (Sum.map (P.markEquiv o s) (P'.markEquiv o' s') n) =
        Sum.elim (fun x => x.2) (fun x => !x.2) n := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) <;> cases t <;> rfl
  have key : ∀ m, ∃ n, Sum.map (P.markEquiv o s) (P'.markEquiv o' s') n = m := fun m =>
    ⟨Sum.map (P.markEquiv o s).symm (P'.markEquiv o' s').symm m, by simp [Sum.map_map]⟩
  refine ⟨fun m => ?_, fun m => ?_⟩ <;> obtain ⟨n, rfl⟩ := key m
  · simp [stateMate, Sum.map_map, (h n).1]
  · rw [hentry, ← (h n).2, ← hentry]
    simp [stateMate, Sum.map_map]

end Mark

section Act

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
  {mate : HoleMark L L' → HoleMark L L'}

theorem holeMarkOr_left (w) {c : Fin L.numCrossings}
    (hc : IsDisorientedIn L (holeState L T a) c) (t : Bool) :
    holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w (inl (c, t)) =
      inl (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c).2 hc⟩, t) := by
  rw [holeMarkOr, markAt_eq_some ((isDisorientedAt_holeCrossing D T J ν hJ c).2 hc)]
  rfl

theorem holeMarkOr_right (w) {c : Fin L'.numCrossings}
    (hc : IsDisorientedIn L' (holeState L' T a') c) (t : Bool) :
    holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w (inr (c, t)) =
      inr (⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c).2 hc⟩, t) := by
  rw [holeMarkOr, markAt_eq_some ((isDisorientedAt_holeCrossing D T J' ν' hJ' c).2 hc)]
  rfl

/-- The mark at a present mark in the hole. -/
theorem exists_holeMarkOr_eq {n₀ : HoleMark L L'}
    (hn₀ : IsPresentMark L L' (holeState L T a) (holeState L' T a') n₀) :
    ∃ n, ∀ w, holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w n₀ = n := by
  rcases n₀ with ⟨c, t⟩ | ⟨c, t⟩
  exacts [⟨_, fun w => holeMarkOr_left w hn₀ t⟩, ⟨_, fun w => holeMarkOr_right w hn₀ t⟩]

/-- The mark at the other end of a seam in the hole. -/
theorem holeMarkOr_mate {n₀ : HoleMark L L'}
    (hn₀ : IsPresentMark L L' (holeState L T a) (holeState L' T a') n₀)
    (hn₁ : IsPresentMark L L' (holeState L T a) (holeState L' T a') (mate n₀)) {n}
    (e : ∀ w, holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w n₀ = n) (w) :
    holeMarkOr D T J ν hJ J' ν' hJ' w (mate n₀) = actMate D T J ν hJ J' ν' hJ' mate n := by
  obtain ⟨n₁, h₁⟩ := exists_holeMarkOr_eq (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
    (hJ' := hJ') hn₁
  rw [h₁ w, ← h₁ n, eq_comm]
  rcases n₀ with ⟨c, t⟩ | ⟨c, t⟩
  · obtain rfl := (holeMarkOr_left n hn₀ t).symm.trans (e n)
    simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl]
  · obtain rfl := (holeMarkOr_right n hn₀ t).symm.trans (e n)
    simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl]

/-- The value at a dart in the hole is the one at its side of the mark there. -/
theorem apply_markPoint_holeMarkOr {β : Type*}
    {F : TwoPoint (D.composite (withActive L T) J ν hJ).toCode.1
      (D.composite (withActive L' T) J' ν' hJ').toCode.1 → β} {V : DiskPoint L L' → β}
    (h : ∀ c p, V (inl (inr ⟨c, p⟩)) = F (inl (inl ((holeCrossing L T).symm (inl c), p))))
    (h' : ∀ c p, V (inr (inr ⟨c, p⟩)) = F (inr (inl ((holeCrossing L' T).symm (inl c), p))))
    {n : HoleMark L L'} {x : DiskPoint L L'}
    (hx : LiesAtDart L L' (holeState L T a) (holeState L' T a') n x) (w) :
    F (markPoint (holeMarkOr D T J ν hJ J' ν' hJ' (a := a) (a' := a') w n) (dartSide L L' x)) =
      V x := by
  rcases n with ⟨c, t⟩ | ⟨c, t⟩ <;> obtain ⟨hc, p, rfl, hp⟩ := hx
  · rw [holeMarkOr_left w hc, h]
    exact congrArg F (markPoint_left_eq ((out_holeDart D T J ν hJ (c, p)).trans hp)
      (out_holeDart D T J ν hJ (c, (show ZMod 4 from p) + 1)))
  · rw [holeMarkOr_right w hc, h']
    exact congrArg F (markPoint_right_eq ((out_holeDart D T J' ν' hJ' (c, p)).trans hp)
      (out_holeDart D T J' ν' hJ' (c, (show ZMod 4 from p) + 1)))

/-- A mark lies in the hole or outside. -/
theorem exists_eq_holeMarkOr_or (n : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a') :
    (∃ n₀, IsPresentMark L L' (holeState L T a) (holeState L' T a') n₀ ∧
      ∀ w, holeMarkOr D T J ν hJ J' ν' hJ' w n₀ = n) ∨
      (∃ y hy t, inl (⟨(holeCrossing L T).symm (inr y), hy⟩, t) = n) ∨
        ∃ y hy t, inr (⟨(holeCrossing L' T).symm (inr y), hy⟩, t) = n := by
  rcases n with ⟨⟨k, hk⟩, t⟩ | ⟨⟨k, hk⟩, t⟩
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L T).symm.surjective k
    · have hc := (isDisorientedAt_holeCrossing D T J ν hJ c).1 hk
      exact .inl ⟨inl (c, t), hc, fun w => holeMarkOr_left w hc t⟩
    · exact .inr (.inl ⟨y, hk, t, rfl⟩)
  · obtain ⟨c | y, rfl⟩ := (holeCrossing L' T).symm.surjective k
    · have hc := (isDisorientedAt_holeCrossing D T J' ν' hJ' c).1 hk
      exact .inl ⟨inr (c, t), hc, fun w => holeMarkOr_right w hc t⟩
    · exact .inr (.inr ⟨y, hk, t, rfl⟩)

/-- Outside the hole a seam leads to the same mark at the other end. -/
theorem actMate_outside_left (hout : AgreesOutside L L' T a a')
    (y : Σ j, Fin (T j).numCrossings) (hy) (t : Bool) :
    ∃ hy', actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')
      (inl (⟨(holeCrossing L T).symm (inr y), hy⟩, t)) =
        inr (⟨(holeCrossing L' T).symm (inr y), hy'⟩, t) := by
  have hd := (isDisorientedAt_outsideCrossing (D := D) (J := J') (ν := ν') (hJ := hJ')
    (a := a') y).2 ((hout y).symm ▸ (isDisorientedAt_outsideCrossing y).1 hy)
  refine ⟨hd, ?_⟩
  simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr]
  rw [markAt_eq_some hd]
  rfl

theorem actMate_outside_right (hout : AgreesOutside L L' T a a')
    (y : Σ j, Fin (T j).numCrossings) (hy) (t : Bool) :
    ∃ hy', actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')
      (inr (⟨(holeCrossing L' T).symm (inr y), hy⟩, t)) =
        inl (⟨(holeCrossing L T).symm (inr y), hy'⟩, t) := by
  have hd := (isDisorientedAt_outsideCrossing (D := D) (J := J) (ν := ν) (hJ := hJ)
    (a := a) y).2 (hout y ▸ (isDisorientedAt_outsideCrossing y).1 hy)
  refine ⟨hd, ?_⟩
  simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr]
  rw [markAt_eq_some hd]
  rfl

/-- **Seams in the hole that pair its marks pair all marks.** -/
theorem isSeamPairing_actMate (hout : AgreesOutside L L' T a a')
    (hs : StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate)
    (hm : ∀ n, IsPresentMark L L' (holeState L T a) (holeState L' T a') n →
      mate (mate n) = n ∧ markEnters L L' (mate n) = !markEnters L L' n) :
    IsSeamPairing (stateMate (@actMate _ _ _ D L L' T _ J ν hJ _ J' ν' hJ' a a' mate)) := by
  let M := actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a')
  let enters : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a' → Bool :=
    Sum.elim (fun x => x.2) fun x => !x.2
  have hole : ∀ {n₀} (w), IsPresentMark L L' (holeState L T a) (holeState L' T a') n₀ →
      enters (holeMarkOr D T J ν hJ J' ν' hJ' w n₀) = markEnters L L' n₀ := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) w hc
    · rw [holeMarkOr_left w hc]; rfl
    · rw [holeMarkOr_right w hc]; rfl
  have key : ∀ n, M (M n) = n ∧ enters (M n) = !enters n := by
    intro n
    rcases exists_eq_holeMarkOr_or n with ⟨n₀, hn₀, e⟩ | ⟨y, hy, t, rfl⟩ | ⟨y, hy, t, rfl⟩
    · obtain ⟨x, hx, -⟩ := exists_liesAtDart_side hn₀ true
      obtain ⟨y, hy, -⟩ := hs n₀ x hx
      have hn₁ := isPresentMark_of_liesAtDart hy
      have e₁ := holeMarkOr_mate hn₀ hn₁ e
      have h₂ := (hm n₀ hn₀).2
      have e₂ := holeMarkOr_mate (mate := mate) hn₁ (by rwa [(hm n₀ hn₀).1]) e₁ n
      rw [(hm n₀ hn₀).1, e] at e₂
      refine ⟨e₂.symm, ?_⟩
      rw [← hole n hn₁, ← hole n hn₀, e₁, e] at h₂
      exact h₂
    · obtain ⟨hy', e⟩ := actMate_outside_left (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
        (hJ' := hJ') (mate := mate) hout y hy t
      obtain ⟨_, e'⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
        (hJ' := hJ') (mate := mate) hout y hy' t
      exact ⟨(congrArg M e).trans e', congrArg enters e⟩
    · obtain ⟨hy', e⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
        (hJ' := hJ') (mate := mate) hout y hy t
      obtain ⟨_, e'⟩ := actMate_outside_left (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
        (hJ' := hJ') (mate := mate) hout y hy' t
      exact ⟨(congrArg M e).trans e', (congrArg enters e).trans (Bool.not_not _).symm⟩
  exact isSeamPairing_stateMate key

/-- The darts outside the hole at a side of the marks of one crossing at both ends. -/
theorem markPoint_outside {y : Σ j, Fin (T j).numCrossings} {t b : Bool} {p : Fin 4}
    (ht : (T y.1).start (inr ⟨y.2, p⟩) = !t) (hb : (T y.1).start (inr ⟨y.2, p + 1⟩) = b)
    (hy : (D.composite (withActive L T) J ν hJ).toCode.1.IsDisorientedAt
      (D.composite (withActive L T) J ν hJ).toCode.2 a ((holeCrossing L T).symm (inr y)))
    (hy' : (D.composite (withActive L' T) J' ν' hJ').toCode.1.IsDisorientedAt
      (D.composite (withActive L' T) J' ν' hJ').toCode.2 a' ((holeCrossing L' T).symm (inr y))) :
    markPoint (o' := (D.composite (withActive L' T) J' ν' hJ').toCode.2) (s' := a')
        (inl (⟨_, hy⟩, t)) b = inl (inl ((holeCrossing L T).symm (inr y), p)) ∧
      markPoint (o := (D.composite (withActive L T) J ν hJ).toCode.2) (s := a)
        (inr (⟨_, hy'⟩, t)) b = inr (inl ((holeCrossing L' T).symm (inr y), p)) :=
  ⟨markPoint_left_eq ((out_outsideCrossing y p).trans ht)
    ((out_outsideCrossing y ((show ZMod 4 from p) + 1)).trans hb),
    markPoint_right_eq ((out_outsideCrossing y p).trans ht)
      ((out_outsideCrossing y ((show ZMod 4 from p) + 1)).trans hb)⟩

/-- A function of the points of the composites that has one value at a dart outside the hole before
and after the interaction, and one along the seams in the hole, has one value along all seams. -/
theorem apply_markPoint_actMate (hout : AgreesOutside L L' T a a') {β : Type*}
    {F : TwoPoint (D.composite (withActive L T) J ν hJ).toCode.1
      (D.composite (withActive L' T) J' ν' hJ').toCode.1 → β} {V : DiskPoint L L' → β}
    (h : ∀ c p, V (inl (inr ⟨c, p⟩)) = F (inl (inl ((holeCrossing L T).symm (inl c), p))))
    (h' : ∀ c p, V (inr (inr ⟨c, p⟩)) = F (inr (inl ((holeCrossing L' T).symm (inl c), p))))
    (hF : ∀ y p, F (inl (inl ((holeCrossing L T).symm (inr y), p))) =
      F (inr (inl ((holeCrossing L' T).symm (inr y), p))))
    (hs : StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate)
    (hV : ∀ n x y, LiesAtDart L L' (holeState L T a) (holeState L' T a') n x →
      LiesAtDart L L' (holeState L T a) (holeState L' T a') (mate n) y →
      dartSide L L' x = dartSide L L' y → V x = V y) (n b) :
    F (markPoint (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') n) b) =
      F (markPoint n b) := by
  rcases exists_eq_holeMarkOr_or n with ⟨n₀, hn₀, e⟩ | ⟨y, hy, t, rfl⟩ | ⟨y, hy, t, rfl⟩
  · obtain ⟨x, hx, hb⟩ := exists_liesAtDart_side hn₀ b
    obtain ⟨y, hy, -⟩ := hs n₀ x hx
    have hn₁ := isPresentMark_of_liesAtDart hy
    obtain ⟨y, hy, hb'⟩ := exists_liesAtDart_side hn₁ b
    have h₁ := apply_markPoint_holeMarkOr h h' hx n
    have h₂ := apply_markPoint_holeMarkOr h h' hy n
    rw [e, hb] at h₁
    rw [holeMarkOr_mate hn₀ hn₁ e, hb'] at h₂
    exact h₂.trans ((hV n₀ x y hx hy (hb.trans hb'.symm)).symm.trans h₁.symm)
  · obtain ⟨p, ht, hb⟩ := exists_dart_start (T y.1) y.2 (!t) b
    obtain ⟨hy', e⟩ := actMate_outside_left (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
      (hJ' := hJ') (mate := mate) hout y hy t
    rw [e]
    obtain ⟨e₁, e₂⟩ := markPoint_outside ht hb hy hy'
    exact (congrArg F e₂).trans ((hF y p).symm.trans (congrArg F e₁).symm)
  · obtain ⟨p, ht, hb⟩ := exists_dart_start (T y.1) y.2 (!t) b
    obtain ⟨hy', e⟩ := actMate_outside_right (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
      (hJ' := hJ') (mate := mate) hout y hy t
    rw [e]
    obtain ⟨e₁, e₂⟩ := markPoint_outside ht hb hy' hy
    exact (congrArg F e₁).trans ((hF y p).trans (congrArg F e₂).symm)

end Act

end FurtherTheory
