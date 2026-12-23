/-
Surfaces between states whose seams stay on the strands of the joined pictures.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActConnects
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.AlternateColour

/-!
# Seams that stay on strands

The smoothed pictures of two states and joins between their points fall into pieces.  If the seams
of a surface with these joins stay on them and it has a colouring, then it has every one that
alternates at the marks and that the joins keep.

## Main results

* `FurtherTheory.isColouredBy_of_staysOnPictures`: the colours at the ends.
-/

noncomputable section

namespace FurtherTheory

open Diagram Diagram.PD ClarkMorrisonWalker DisorientedSurface Function Relation Sum

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}

variable (s s') in
/-- The point at the other end of the arc of a smoothing. -/
def pointSmooth : TwoPoint D D' → TwoPoint D D' :=
  Sum.map (Sum.map (D.smooth s) id) (Sum.map (D'.smooth s') id)

variable (s s') in
/-- Two points follow each other along an edge, an arc of a smoothing or a join. -/
def PictureStep (join : TwoPoint D D' → TwoPoint D D' → Prop) (p q : TwoPoint D D') : Prop :=
  q = D.pointEdge D' p ∨ q = pointSmooth s s' p ∨ join p q

/-- The seams stay on the pieces of the joined pictures. -/
def StaysOnPictures (join : TwoPoint D D' → TwoPoint D D' → Prop)
    (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s') : Prop :=
  ∀ p, EqvGen (PictureStep s s' join) p (pointSeam mate p)

/-- The arc of a disoriented resolution leads to the other side of a mark. -/
theorem pointSmooth_markPoint (m : D.StateMark o s ⊕ D'.StateMark o' s') (b : Bool) :
    pointSmooth s s' (markPoint m b) = markPoint m !b := by
  rcases m with m | m
  · refine congrArg (fun d => inl (inl d)) ((smooth_eq_markDart _).trans ?_)
    rw [markSide_markDart]
  · refine congrArg (fun d => inr (inl d)) ((smooth_eq_markDart _).trans ?_)
    rw [markSide_markDart]

variable (o o' s s') in
/-- A point is at a side of a mark, or its arc belongs to an oriented resolution. -/
theorem exists_markPoint_or_pointSmooth_eq (p : TwoPoint D D') :
    (∃ (m : D.StateMark o s ⊕ D'.StateMark o' s') (b : Bool), markPoint m b = p) ∨
      pointSmooth s s' p = D.pointStop D' o o' s s' p := by
  rcases p with (d | l) | (d | l)
  · by_cases hd : D.IsDisorientedAt o s d.1
    · exact .inl ⟨inl (D.markSide o s ⟨d, hd⟩).1, (D.markSide o s ⟨d, hd⟩).2,
        by simp [markPoint, markDart_markSide]⟩
    · exact .inr (by simp [pointStop, pointSmooth, markStop, hd])
  · exact .inr rfl
  · by_cases hd : D'.IsDisorientedAt o' s' d.1
    · exact .inl ⟨inr (D'.markSide o' s' ⟨d, hd⟩).1, (D'.markSide o' s' ⟨d, hd⟩).2,
        by simp [markPoint, markDart_markSide]⟩
    · exact .inr (by simp [pointStop, pointSmooth, markStop, hd])
  · exact .inr rfl

variable {mate mate' : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {join : TwoPoint D D' → TwoPoint D D' → Prop} (h : IsSeamPairing (stateMate mate))
  (h' : IsSeamPairing (stateMate mate'))

/-- A function of the points that the steps and the arcs of the smoothings keep is one of the
components. -/
theorem exists_apply_pointComponent {β : Type*} (F : TwoPoint D D' → β)
    (hstep : ∀ p q, PointStep mate join p q → F p = F q)
    (hsmooth : ∀ p, F (pointSmooth s s' p) = F p) :
    ∃ G : (stateSurface h join).Component → β, ∀ p, G (pointComponent h p) = F p := by
  let c : Quot (PointStep mate join) → β := Quot.lift F hstep
  refine ⟨Quot.lift (fun r => c (pieceClassEquiv h join _ (fun _ _ => Iff.rfl) r)) ?_, fun p =>
    congrArg c ((pieceClassEquiv h join _ fun _ _ => Iff.rfl).apply_symm_apply (Quot.mk _ p))⟩
  rintro _ _ ⟨z, rfl, rfl⟩
  have := hsmooth (markPoint (endKey z.1) false)
  rwa [pointSmooth_markPoint] at this

/-- The component at a circle of an end is that of its points. -/
theorem endComp_cycleAt (p : TwoPoint D D') :
    (stateSurface h join).endComp (Sum.map (cycleAt D o s) (cycleAt D' o' s') p) =
      pointComponent h p := by
  rcases p with x | x
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := s) x
    rw [pointComponent, pointPiece_eq h (a := inl a) (.inl ha), Sum.map_inl, cycleAt_eq ha]
    rcases a with C | y
    exacts [rfl, ((stateSurface h join).compOf_side _ y.2).symm]
  · obtain ⟨a, ha⟩ := exists_liesOn (o := o') (s := s') x
    rw [pointComponent, pointPiece_eq h (a := inr a) (.inr ha), Sum.map_inr, cycleAt_eq ha]
    rcases a with C | y
    exacts [rfl, ((stateSurface h join).compOf_side _ y.2).symm]

/-- A function that the pictures keep is kept by seams that stay on them. -/
theorem StaysOnPictures.apply_eq (hm : StaysOnPictures join mate) {β : Type*}
    {F : TwoPoint D D' → β} (hF : ∀ p q, PictureStep s s' join p q → F p = F q) {p q}
    (hpq : PointStep mate join p q) : F p = F q := by
  have key : ∀ {p q}, EqvGen (PictureStep s s' join) p q → F p = F q := fun h => by
    induction h with
    | rel _ _ h => exact hF _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have stop : ∀ p, D.pointStop D' o o' s s' p = p ∨
      D.pointStop D' o o' s s' p = pointSmooth s s' p := by
    rintro ((d | l) | (d | l))
    · by_cases hd : D.IsDisorientedAt o s d.1
      · exact .inl (by simp [pointStop, markStop, hd])
      · exact .inr (by simp [pointStop, pointSmooth, markStop, hd])
    · exact .inl rfl
    · by_cases hd : D'.IsDisorientedAt o' s' d.1
      · exact .inl (by simp [pointStop, markStop, hd])
      · exact .inr (by simp [pointStop, pointSmooth, markStop, hd])
    · exact .inl rfl
  rcases hpq with e | e | e | e
  · exact hF _ _ (.inl e)
  · rcases stop p with h | h
    · rw [e, h]
    · exact hF _ _ (.inr (.inl (e.trans h)))
  · exact e ▸ key (hm p)
  · exact hF _ _ (.inr (.inr e))

/-- A colour that alternates at the marks has two values at the sides of a mark. -/
theorem apply_markPoint {γ : D.Crossing → Bool} {γ' : D'.Crossing → Bool}
    {g : D.Dart ⊕ Fin D.loops → Bool} {g' : D'.Dart ⊕ Fin D'.loops → Bool}
    (hg : IsAlternate D o γ g) (hg' : IsAlternate D' o' γ' g')
    (m : D.StateMark o s ⊕ D'.StateMark o' s') (b : Bool) :
    Sum.elim g g' (markPoint m b) =
      (Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m ^^ !b) := by
  rcases m with m | m <;>
    simp only [markPoint, Sum.elim_inl, Sum.elim_inr, markDart_eq_sideDart]
  exacts [hg.apply_sideDart _ _ _, hg'.apply_sideDart _ _ _]

/-- **Seams that stay on the pictures keep every colour that alternates at the marks and that the
joins keep**, if the surface has a colouring. -/
theorem StaysOnPictures.apply_eq_of_isAlternate (hm : StaysOnPictures join mate)
    {γ : D.Crossing → Bool} {γ' : D'.Crossing → Bool}
    {g : D.Dart ⊕ Fin D.loops → Bool} {g' : D'.Dart ⊕ Fin D'.loops → Bool}
    (hg : IsAlternate D o γ g) (hg' : IsAlternate D' o' γ' g')
    (hjoin : ∀ p q, join p q → Sum.elim g g' p = Sum.elim g g' q)
    (hcol : Nonempty (stateSurface h join).Colouring) {p q} (hpq : PointStep mate join p q) :
    Sum.elim g g' p = Sum.elim g g' q := by
  obtain ⟨col⟩ := hcol
  let Y := stateSurface h join
  let P : TwoPoint D D' → Bool := fun x => col.1 (Y.regionOf (pointPiece h x))
  let G : TwoPoint D D' → Bool := Sum.elim g g'
  have hP : ∀ {p q}, PointStep mate join p q → P p = P q := fun hpq =>
    congrArg col.1 (mk_pointPiece_step h join _
      (fun p q _ _ hj ha hb => ⟨p, q, hj, ha, hb⟩) hpq)
  have hPm : ∀ (m : D.StateMark o s ⊕ D'.StateMark o' s') b,
      P (markPoint m !b) = !P (markPoint m b) := fun m => by
    let n := Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m
    have hn : endKey n = m := by simp [n, endKey, Sum.map_map]
    have side : ∀ b, Y.regionOf (pointPiece h (markPoint m b)) =
        Y.regionOf (sidePiece h.seamOf n b) := fun b => by
      conv_lhs => rw [← hn]
      exact Quot.eqvGen_sound ((eqvGen_pointPiece_markPoint h n b).mono fun _ _ => Or.inl)
    have := col.2 (h.seamOf n)
    rintro (_ | _) <;> simp only [P, side]
    exacts [(Bool.not_not _).symm.trans (congrArg Bool.not this.symm), this]
  have hGm : ∀ (m : D.StateMark o s ⊕ D'.StateMark o' s') b,
      G (markPoint m !b) = !G (markPoint m b) := fun m b => by
    simp only [G, apply_markPoint hg hg']
    cases Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m <;> cases b <;> rfl
  have hQ : ∀ p q, PictureStep s s' join p q → (P p ^^ G p) = (P q ^^ G q) := by
    rintro p q (rfl | rfl | e)
    · rw [hP (.inl rfl)]
      refine congrArg (_ ^^ ·) ?_
      rcases p with (d | l) | (d | l)
      exacts [(hg.1 d).symm, rfl, (hg'.1 d).symm, rfl]
    · rcases exists_markPoint_or_pointSmooth_eq o o' s s' p with ⟨m, b, rfl⟩ | e
      · rw [pointSmooth_markPoint, hPm, hGm]
        cases P (markPoint m b) <;> cases G (markPoint m b) <;> rfl
      · rw [e, hP (.inr (.inl rfl))]
        refine congrArg (_ ^^ ·) ?_
        rcases p with (d | l) | (d | l)
        exacts [(hg.apply_markStop d).symm, rfl, (hg'.apply_markStop d).symm, rfl]
    · rw [hP (.inr (.inr (.inr e)))]
      exact congrArg (_ ^^ ·) (hjoin p q e)
  have h₁ := hm.apply_eq hQ hpq
  rw [hP hpq] at h₁
  exact Bool.xor_right_inj.1 h₁

/-- **A surface whose seams stay on the pictures has all colours that alternate at the marks and
that the joins keep**, if it has a colouring. -/
theorem isColouredBy_of_staysOnPictures (hm : StaysOnPictures join mate)
    {γ : D.Crossing → Bool} {γ' : D'.Crossing → Bool}
    {g : D.Dart ⊕ Fin D.loops → Bool} {g' : D'.Dart ⊕ Fin D'.loops → Bool}
    (hg : IsAlternate D o γ g) (hg' : IsAlternate D' o' γ' g')
    (hjoin : ∀ p q, join p q → Sum.elim g g' p = Sum.elim g g' q)
    (hcol : Nonempty (stateSurface h join).Colouring) :
    (stateSurface h join).IsColouredBy (endColour D o s g) (endColour D' o' s' g') := by
  have hG : ∀ {p q}, PointStep mate join p q → Sum.elim g g' q = Sum.elim g g' p := fun hpq =>
    (hm.apply_eq_of_isAlternate h hg hg' hjoin hcol hpq).symm
  refine isColouredBy_stateSurface h g g'
    (fun p => ⟨hG (.inl rfl), hG (.inr (.inl rfl)), hG (.inr (.inr (.inl rfl)))⟩) hjoin fun m => ?_
  rw [apply_markPoint hg hg', apply_markPoint hg hg']
  cases Sum.elim (fun x => γ x.1.1) (fun x => γ' x.1.1) m <;> rfl

end FurtherTheory
