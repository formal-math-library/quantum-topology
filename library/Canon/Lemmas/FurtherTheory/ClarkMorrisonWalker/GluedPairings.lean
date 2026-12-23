/-
Glued surfaces between states whose seams and joins are those of a third one.
-/
import Canon.Lemmas.ClarkMorrisonWalker.GlueSeamLabels
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RigidSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Tight

/-!
# Glued surfaces between states

Glue a surface between two states to one from there to a third state.  If its seams lead from mark
to mark as those of a surface between the outer states, and the joins of that surface pass through
the middle diagram, then the two are the same up to the factors of the seams that close up.

## Main results

* `Diagram.PD.isHomeomorphic_comp`: no seam closes up.
* `Diagram.PD.ofSurface_comp_eq_smul`: two seams close up.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisorientedSurface

open Function Sum

variable {S T : DisorientedSmoothing}

/-- In a surface that connects its ends every region has a boundary. -/
theorem Connects.surjective_regionOf {Y : DisorientedSurface S T} (h : Y.Connects) :
    Surjective Y.regionOf := fun r => by
  let F : Y.Component → Prop := Quot.lift (fun r => ∃ p, Y.regionOf p = r) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    exact propext (iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩))
  obtain ⟨c, hc⟩ := h.lower (Y.compOf r)
  refine (congrArg F hc).mp ?_
  induction c using Quot.ind with
  | mk c => rcases c with c | m <;> exact ⟨_, rfl⟩

end ClarkMorrisonWalker.DisorientedSurface

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum

variable {D₁ D₂ D₃ : PD} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation} {o₃ : D₃.Orientation}
  {s₁ : D₁.State} {s₂ : D₂.State} {s₃ : D₃.State}
  {M₁₂ : D₁.StateMark o₁ s₁ ⊕ D₂.StateMark o₂ s₂ → D₁.StateMark o₁ s₁ ⊕ D₂.StateMark o₂ s₂}
  {M₂₃ : D₂.StateMark o₂ s₂ ⊕ D₃.StateMark o₃ s₃ → D₂.StateMark o₂ s₂ ⊕ D₃.StateMark o₃ s₃}
  {M₁₃ : D₁.StateMark o₁ s₁ ⊕ D₃.StateMark o₃ s₃ → D₁.StateMark o₁ s₁ ⊕ D₃.StateMark o₃ s₃}
  {join₁₂ : TwoPoint D₁ D₂ → TwoPoint D₁ D₂ → Prop}
  {join₂₃ : TwoPoint D₂ D₃ → TwoPoint D₂ D₃ → Prop}
  {join₁₃ : TwoPoint D₁ D₃ → TwoPoint D₁ D₃ → Prop}
  {h₁₂ : IsSeamPairing (stateMate M₁₂)} {h₂₃ : IsSeamPairing (stateMate M₂₃)}
  {h₁₃ : IsSeamPairing (stateMate M₁₃)}

variable (M₁₂ M₂₃ M₁₃)

/-- From an end of a seam the seams of two glued surfaces lead to a mark of the outer states, past
any number of marks of the middle state. -/
inductive LeadsTo : GlueEnd D₁ D₂ D₃ o₁ o₂ o₃ s₁ s₂ s₃ →
    D₁.StateMark o₁ s₁ ⊕ D₃.StateMark o₃ s₃ → Prop
  | lower {n x} (h : M₁₂ n = inl x) : LeadsTo (inl n) (inl x)
  | upper {n w} (h : M₂₃ n = inr w) : LeadsTo (inr n) (inr w)
  | up {n y m} (h : M₁₂ n = inr y) (h' : LeadsTo (inr (inl y)) m) : LeadsTo (inl n) m
  | down {n y m} (h : M₂₃ n = inl y) (h' : LeadsTo (inl (inr y)) m) : LeadsTo (inr n) m

/-- At a mark of the first state a seam leads where the seams of two glued surfaces lead. -/
def FollowsFrom (x : D₁.StateMark o₁ s₁) : Prop :=
  ∃ m, LeadsTo M₁₂ M₂₃ (inl (inl x)) m ∧ M₁₃ (inl x) = m

/-- At a mark of the last state a seam leads where the seams of two glued surfaces lead. -/
def FollowsTo (w : D₃.StateMark o₃ s₃) : Prop :=
  ∃ m, LeadsTo M₁₂ M₂₃ (inr (inr w)) m ∧ M₁₃ (inr w) = m

/-- The seams of a surface lead from mark to mark as those of two glued surfaces. -/
structure Follows : Prop where
  /-- From the marks of the first state. -/
  lower x : FollowsFrom M₁₂ M₂₃ M₁₃ x
  /-- From the marks of the last state. -/
  upper w : FollowsTo M₁₂ M₂₃ M₁₃ w

variable {M₁₂ M₂₃ M₁₃}

variable (join₁₂ join₂₃ join₁₃) in
/-- The joins of a surface pass through the middle diagram. -/
def JoinsFactor : Prop :=
  ∀ p q, join₁₃ p q → ∃ u v w, p = inl u ∧ q = inr w ∧ join₁₂ (inl u) (inr v) ∧
    join₂₃ (inl v) (inr w)

/-- A mark at the outer states, as an end of a seam of one of the two surfaces. -/
def outerMark : D₁.StateMark o₁ s₁ ⊕ D₃.StateMark o₃ s₃ →
    GlueEnd D₁ D₂ D₃ o₁ o₂ o₃ s₁ s₂ s₃ :=
  Sum.elim (fun x => inl (inl x)) fun w => inr (inr w)

/-- The seam at an outer mark. -/
theorem seamOf_comp (m : EndMark (D₁.disorientedSmoothing o₁ s₁) (D₃.disorientedSmoothing o₃ s₃)) :
    ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf m =
      endSeam h₁₂ h₂₃ join₁₂ join₂₃ (outerMark (endKey m)) := by
  rcases m with m | m
  · exact congrArg (fun m => Quot.mk _ (inl (h₁₂.seamOf (inl m)))) (Equiv.apply_symm_apply _ m).symm
  · exact congrArg (fun m => Quot.mk _ (inr (h₂₃.seamOf (inr m)))) (Equiv.apply_symm_apply _ m).symm

theorem endSeam_left {n n'} (h : M₁₂ n = n') : endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl n') =
    endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl n) :=
  h ▸ endSeam_step _ List.mem_cons_self (inl n)

theorem endSeam_right {n n'} (h : M₂₃ n = n') : endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inr n') =
    endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inr n) :=
  h ▸ endSeam_step _ List.mem_cons_self (inr n)

theorem endSeam_middle (y) : endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl (inr y)) =
    endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inr (inl y)) :=
  Quot.sound ⟨_, rfl, rfl⟩

/-- Where the glued seams lead, there is the same seam. -/
theorem LeadsTo.endSeam_eq {n m} (h : LeadsTo M₁₂ M₂₃ n m) :
    endSeam h₁₂ h₂₃ join₁₂ join₂₃ (outerMark m) = endSeam h₁₂ h₂₃ join₁₂ join₂₃ n := by
  induction h with
  | lower h => exact endSeam_left h
  | upper h => exact endSeam_right h
  | up h _ ih => exact ih.trans ((endSeam_middle _).symm.trans (endSeam_left h))
  | down h _ ih => exact ih.trans ((endSeam_middle _).trans (endSeam_right h))

/-- The glued surface has the seams that are followed. -/
theorem Follows.seamOf_eq (hf : Follows M₁₂ M₂₃ M₁₃) (m) :
    ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf (stateMate M₁₃ m) =
      ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf m := by
  rw [seamOf_comp, seamOf_comp, show endKey (stateMate M₁₃ m) = M₁₃ (endKey m) by
    simp [endKey, stateMate, Sum.map_map]]
  rcases endKey m with x | w
  exacts [(hf.lower x).elim fun _ h => h.2 ▸ h.1.endSeam_eq,
    (hf.upper w).elim fun _ h => h.2 ▸ h.1.endSeam_eq]

/-- Every seam of the glued surface ends at an outer mark or passes a middle one. -/
theorem exists_seamOf_or_middle
    (z : ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).Seam) :
    (∃ m, ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf m = z) ∨
      ∃ y, endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl (inr y)) = z := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with z | z
    · obtain ⟨m, rfl⟩ : ∃ m, h₁₂.seamOf m = z := ⟨z.1, (h₁₂.seamOf_eq_iff _ _).2 (.inl rfl)⟩
      rcases m with m | m
      · exact .inl ⟨inl m, rfl⟩
      · exact .inr ⟨(D₂.markEquiv o₂ s₂).symm m,
          congrArg (fun m => Quot.mk _ (inl (h₁₂.seamOf (inr m)))) (Equiv.apply_symm_apply _ m)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, h₂₃.seamOf m = z := ⟨z.1, (h₂₃.seamOf_eq_iff _ _).2 (.inl rfl)⟩
      rcases m with m | m
      · exact .inr ⟨(D₂.markEquiv o₂ s₂).symm m, (endSeam_middle _).trans
          (congrArg (fun m => Quot.mk _ (inr (h₂₃.seamOf (inl m)))) (Equiv.apply_symm_apply _ m))⟩
      · exact .inl ⟨inr m, rfl⟩

/-- The seam at a middle mark ends at an outer mark if the next mark is one. -/
theorem exists_seamOf_eq_endSeam {y}
    (hy : (∃ x, M₁₂ (inr y) = inl x) ∨ ∃ w, M₂₃ (inl y) = inr w) :
    ∃ m, ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf m =
      endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl (inr y)) := by
  rcases hy with ⟨x, hx⟩ | ⟨w, hw⟩
  · exact ⟨inl (D₁.markEquiv o₁ s₁ x), endSeam_left hx⟩
  · exact ⟨inr (D₃.markEquiv o₃ s₃ w), (endSeam_right hw).trans (endSeam_middle y).symm⟩

/-- Joined pieces lie on one region of the glued surface. -/
theorem JoinsFactor.regionOf_eq (hj : JoinsFactor join₁₂ join₂₃ join₁₃)
    (a b : Piece (D₁.disorientedSmoothing o₁ s₁) ⊕ Piece (D₃.disorientedSmoothing o₃ s₃))
    (hab : ∃ p q, join₁₃ p q ∧ LiftRel (D₁.LiesOnPiece o₁ s₁) (D₃.LiesOnPiece o₃ s₃) p a ∧
      LiftRel (D₁.LiesOnPiece o₁ s₁) (D₃.LiesOnPiece o₃ s₃) q b) :
    ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).regionOf (endPiece
        ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf a) =
      ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).regionOf (endPiece
        ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf b) := by
  obtain ⟨p, q, hpq, ha, hb⟩ := hab
  obtain ⟨u, v, w, rfl, rfl, h, h'⟩ := hj p q hpq
  cases ha
  cases hb
  rename_i a ha b hb
  obtain ⟨x, hx⟩ := exists_liesOn (o := o₂) (s := s₂) v
  let f := stateSurface h₁₂ join₁₂
  let g := stateSurface h₂₃ join₂₃
  have e₁ : f.regionOf (endPiece h₁₂.seamOf (inl a)) = f.regionOf (endPiece h₁₂.seamOf (inr x)) :=
    Quot.sound (.inr ⟨_, _, ⟨_, _, h, .inl ha, .inr hx⟩, rfl, rfl⟩)
  have e₂ : g.regionOf (endPiece h₂₃.seamOf (inl x)) = g.regionOf (endPiece h₂₃.seamOf (inr b)) :=
    Quot.sound (.inr ⟨_, _, ⟨_, _, h', .inl hx, .inr hb⟩, rfl, rfl⟩)
  have e₃ : Quot.mk (f.RegionJoined g) (inl (f.regionOf (endPiece h₁₂.seamOf (inr x)))) =
      Quot.mk _ (inr (g.regionOf (endPiece h₂₃.seamOf (inl x)))) := by
    rcases x with c | x
    · exact Quot.sound (.inl ⟨c, rfl, rfl⟩)
    · exact Quot.sound (.inr ⟨inl x.1, x.2, rfl, rfl⟩)
  have e := (congrArg (fun r => Quot.mk (f.RegionJoined g) (inl r)) e₁).trans
    (e₃.trans (congrArg (fun r => Quot.mk (f.RegionJoined g) (inr r)) e₂))
  rcases a with a | a <;> rcases b with b | b <;> exact e

/-- **A glued surface in which no seam closes up** is the surface whose seams it follows and whose
joins pass through the middle diagram. -/
theorem isHomeomorphic_comp (hf : Follows M₁₂ M₂₃ M₁₃) (hj : JoinsFactor join₁₂ join₂₃ join₁₃)
    (hy : ∀ y, (∃ x, M₁₂ (inr y) = inl x) ∨ ∃ w, M₂₃ (inl y) = inr w)
    (hc : ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).Connects)
    (hχ : (stateSurface h₁₃ join₁₃).eulerChar ≤
      ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).eulerChar) :
    (stateSurface h₁₃ join₁₃).IsHomeomorphic
      ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)) := by
  refine DisorientedSurface.ofJoins_isHomeomorphic h₁₃ hf.seamOf_eq hj.regionOf_eq (fun z => ?_)
    hc.surjective_regionOf (DisorientedSurface.dots_comp (fun _ => rfl) fun _ => rfl) hχ
  rcases exists_seamOf_or_middle z with h | ⟨y, rfl⟩
  exacts [h, exists_seamOf_eq_endSeam (hy y)]

/-- A function of the ends of the seams with one value along each is one of the glued seams. -/
theorem exists_seamValue {β : Type*} {F : GlueEnd D₁ D₂ D₃ o₁ o₂ o₃ s₁ s₂ s₃ → β}
    (h₁ : ∀ n, F (inl (M₁₂ n)) = F (inl n)) (h₂ : ∀ n, F (inr (M₂₃ n)) = F (inr n))
    (h : ∀ y, F (inl (inr y)) = F (inr (inl y))) :
    ∃ G : ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).Seam → β,
      ∀ n, G (endSeam h₁₂ h₂₃ join₁₂ join₂₃ n) = F n := by
  have e₁ := h₁₂.apply_seamOf (F := fun m => F (inl (endKey m))) fun m =>
    (congrArg (fun n => F (inl n)) (by simp [endKey, stateMate, Sum.map_map])).trans (h₁ (endKey m))
  have e₂ := h₂₃.apply_seamOf (F := fun m => F (inr (endKey m))) fun m =>
    (congrArg (fun n => F (inr n)) (by simp [endKey, stateMate, Sum.map_map])).trans (h₂ (endKey m))
  refine ⟨Quot.lift (Sum.elim (fun z => F (inl (endKey z.1))) fun z => F (inr (endKey z.1))) ?_,
    fun n => ?_⟩
  · rintro _ _ ⟨m, rfl, rfl⟩
    exact (e₁ (inr m)).trans ((h _).trans (e₂ (inl m)).symm)
  · rcases n with n | n
    · exact (e₁ _).trans (congrArg (fun n => F (inl n)) (by simp [endKey, Sum.map_map]))
    · exact (e₂ _).trans (congrArg (fun n => F (inr n)) (by simp [endKey, Sum.map_map]))

/-- **A glued surface in which two seams close up** around discs on the sides `b` is the surface
whose seams it follows up to the factor of the two discs.  Labels tell the two seams from each other
and from the others. -/
theorem ofSurface_comp_eq_smul {R : Type} [CommRing R] {ω : Rˣ} (hf : Follows M₁₂ M₂₃ M₁₃)
    (hj : JoinsFactor join₁₂ join₂₃ join₁₃) (lab : D₂.StateMark o₂ s₂ → Option Bool)
    (hlab : ∀ n, Sum.elim (fun _ => none) lab (M₁₂ n) = Sum.elim (fun _ => none) lab n)
    (hlab' : ∀ n, Sum.elim lab (fun _ => none) (M₂₃ n) = Sum.elim lab (fun _ => none) n)
    (y : Bool → D₂.StateMark o₂ s₂) (hy : ∀ t, lab (y t) = some t)
    (hall : ∀ x, ((∃ u, M₁₂ (inr x) = inl u) ∨ ∃ w, M₂₃ (inl x) = inr w) ∨
      ∃ t, x = y t ∨ M₁₂ (inr x) = inr (y t))
    (b : Bool) (hb : ∀ t, ∃ u, Quot.mk (PointStep M₁₂ join₁₂)
      (markPoint (o := o₁) (s := s₁) (inr (y t)) !b) = Quot.mk _ (inl u))
    (hc : ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).Connects)
    (hχ : (stateSurface h₁₃ join₁₃).eulerChar ≤
      ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).eulerChar) :
    (stateSurface h₁₃ join₁₃).eulerChar =
        ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).eulerChar ∧
      (DisCob.ofSurface ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) =
      (((if b then ω else ω⁻¹ : Rˣ) ^ 2 : Rˣ) : R) •
        DisCob.ofSurface (stateSurface h₁₃ join₁₃) := by
  let z := fun t => endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl (inr (y t)))
  obtain ⟨G, hG⟩ := exists_seamValue (h₁₂ := h₁₂) (h₂₃ := h₂₃) (join₁₂ := join₁₂) (join₂₃ := join₂₃)
    (F := Sum.elim (Sum.elim (fun _ => none) lab) (Sum.elim lab fun _ => none)) hlab hlab'
    fun _ => rfl
  have hz : ∀ t, G (z t) = some t := fun t => (hG _).trans (hy t)
  have hm : ∀ t m, ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf m ≠ z t := by
    intro t m e
    have := (congrArg G ((seamOf_comp m).symm.trans e)).trans (hz t)
    rw [hG] at this
    rcases m with m | m <;> exact Option.some_ne_none _ this.symm
  have hside : ∀ t, ∃ a, ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).regionOf
      (endPiece ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).seamOf a) =
        ((stateSurface h₁₂ join₁₂).comp (stateSurface h₂₃ join₂₃)).regionOf
          (inr (inr (z t, !b))) := by
    intro t
    obtain ⟨u, hu⟩ := hb t
    obtain ⟨a, ha⟩ := exists_liesOn (o := o₁) (s := s₁) u
    have e : (stateSurface h₁₂ join₁₂).regionOf (endPiece h₁₂.seamOf (inl a)) =
        (stateSurface h₁₂ join₁₂).regionOf
          (sidePiece h₁₂.seamOf (inr (D₂.markEquiv o₂ s₂ (y t))) !b) := by
      refine (pieceClassEquiv h₁₂ join₁₂ _ fun _ _ => Iff.rfl).injective ?_
      refine (mk_piecePoint_endPiece h₁₂ join₁₂ (.inl ha)).trans (hu.symm.trans ?_)
      exact ((mk_piecePoint_sidePiece h₁₂ join₁₂ _ _).trans
        (congrArg (fun y => Quot.mk _ (markPoint (inr y) !b)) (Equiv.symm_apply_apply _ _))).symm
    refine ⟨inl a, Eq.trans ?_ (congrArg (fun r => Quot.mk _ (inl r)) e)⟩
    rcases a with a | a <;> rfl
  refine DisorientedSurface.ofSurface_eq_smul_ofJoins h₁₃ hf.seamOf_eq hj.regionOf_eq (z false)
    (z true) (fun e => ?_) (hm false) (hm true) (fun x => ?_) b (hside false) (hside true)
    hc.surjective_regionOf (DisorientedSurface.dots_comp (fun _ => rfl) fun _ => rfl) hχ
  · exact Bool.false_ne_true
      (Option.some_injective _ ((hz _).symm.trans ((congrArg G e).trans (hz _))))
  · rcases exists_seamOf_or_middle x with h | ⟨x, rfl⟩
    · exact .inl h
    rcases hall x with h | ⟨t, h⟩
    · exact .inl (exists_seamOf_eq_endSeam h)
    · have e : endSeam h₁₂ h₂₃ join₁₂ join₂₃ (inl (inr x)) = z t := by
        rcases h with rfl | h
        · rfl
        · exact (endSeam_left h).symm
      cases t
      exacts [.inr (.inl e), .inr (.inr e)]

end Diagram.PD

end
