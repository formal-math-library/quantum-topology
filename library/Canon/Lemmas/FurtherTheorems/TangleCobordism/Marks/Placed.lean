/-
Marks placed on the curves of a diagram, and the marking they give.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.At
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Places

/-!
# Marks placed on curves

An oriented diagram is placed on curves by the places of its darts.  Marks placed on these curves,
away from the crossings, give a marking of the diagram: the marks on each segment are numbered in
the order in which one meets them.

## Main definitions

* `FurtherTheorems.TangleCobordism.PlacedMarks`: marks on these curves.
* `FurtherTheorems.TangleCobordism.PlacedMarks.marking`: the marking they give.
-/

open KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {a b : ℕ} {D : TangleB.PD a b} {o : D.Orientation} {Q : Type*} [AddAction ℝ Q]

/-- Marks on the curves of a placed diagram: different points, away from the darts, each on a
segment or on a closed component without crossings, with at least one mark on every segment
between two crossings. -/
structure PlacedMarks (P : Placement o Q) (ι : Type*) where
  /-- The place of a mark. -/
  mark : ι → Q
  /-- Different marks have different places. -/
  injective : Function.Injective mark
  /-- No mark is placed at a dart. -/
  ne_dart : ∀ i d, mark i ≠ P.dart d
  /-- A mark lies on a segment or on a closed component without crossings. -/
  exists_place : ∀ i, (∃ d, o.out d = true ∧ Runs (Set.range P.dart) (P.dart d) (mark i)) ∨
    ∃ l, ∃ θ : ℝ, θ +ᵥ P.loop l = mark i
  /-- There is a mark on every segment between two crossings. -/
  exists_mark : ∀ d, o.out d = true → d.isLeft = true → (D.edge d).isLeft = true →
    ∃ i, Runs (Set.range P.dart) (P.dart d) (mark i)

namespace PlacedMarks

variable {P : Placement o Q} {ι : Type*} (M : PlacedMarks P ι)

/-- The points at which a segment or an arc stops: the places of the darts and of the marks. -/
def stops : Set Q := Set.range P.dart ∪ Set.range M.mark

/-- The place of a mark, an end point of the diagram being a mark. -/
def point : (Fin a ⊕ Fin b) ⊕ ι → Q := Sum.elim (fun p => P.dart (Sum.inr p)) M.mark

/-- The marks and the end points of the diagram are stops. -/
theorem point_mem_stops (i : (Fin a ⊕ Fin b) ⊕ ι) : M.point i ∈ M.stops := by
  rcases i with p | i
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

/-- Every mark is met at some time on a segment or on a closed component without crossings. -/
theorem exists_isAt (i : ι) : ∃ (u : {d : D.Dart // o.out d = true} ⊕ Fin D.loops) (θ : ℝ),
    P.IsAt (M.mark i) θ u := by
  rcases M.exists_place i with ⟨d, hd, θ, h⟩ | ⟨l, θ, h⟩
  · exact ⟨.inl ⟨d, hd⟩, θ, h⟩
  · have h0 := P.period_pos l
    refine ⟨.inr l, toIcoMod h0 0 θ, by simpa using toIcoMod_mem_Ico h0 0 θ, ?_⟩
    have h1 := (P.vadd_loop_iff l l (-(toIcoDiv h0 0 θ • P.period l))).2
      ⟨rfl, -toIcoDiv h0 0 θ, by simp⟩
    rw [← h, toIcoMod, sub_eq_add_neg, ← vadd_vadd, h1]

/-- The places of the marks on the segments and on the closed components without crossings. -/
noncomputable def places : MarkPlaces o ι where
  loc i := (M.exists_isAt i).choose
  pos i := (M.exists_isAt i).choose_spec.choose
  ext i j h h' := M.injective ((M.exists_isAt i).choose_spec.choose_spec.eq
    (M.exists_isAt j).choose_spec.choose_spec h h')
  exists_loc e he he' := by
    obtain ⟨i, θ, hi⟩ := M.exists_mark e.1 e.2 he he'
    exact ⟨i, ((M.exists_isAt i).choose_spec.choose_spec.unique
      (u' := .inl e) (θ' := θ) hi).1⟩

/-- A mark is met at its place. -/
theorem isAt_places (i : ι) : P.IsAt (M.mark i) (M.places.pos i) (M.places.loc i) :=
  (M.exists_isAt i).choose_spec.choose_spec

variable [Finite ι]

/-- The marking given by marks placed on the curves of a diagram. -/
noncomputable def marking : Marking D := M.places.marking

/-- The marks of the marking are the placed ones and the end points of the diagram. -/
noncomputable def index : M.marking.Mark o ≃ (Fin a ⊕ Fin b) ⊕ ι := M.places.index

/-- The marks of the marking are at their places. -/
theorem hasMarksAt : P.HasMarksAt M.marking fun y => M.point (M.index y) where
  boundary _ := rfl
  segment e := by
    refine ⟨fun r => M.places.pos (M.places.segmentEquiv e r), M.places.strictMono_segmentEquiv e,
      fun r => ⟨?_, fun ⟨d, hd⟩ => M.ne_dart _ d hd.symm⟩⟩
    have h := M.isAt_places (M.places.segmentEquiv e r)
    rwa [(M.places.segmentEquiv e r).2] at h
  loop l := by
    have h : ∀ r, M.places.pos (M.places.loopEquiv l r) ∈ Set.Ico 0 (P.period l) ∧
        M.places.pos (M.places.loopEquiv l r) +ᵥ P.loop l = M.mark (M.places.loopEquiv l r) := by
      intro r
      have h := M.isAt_places (M.places.loopEquiv l r)
      rw [(M.places.loopEquiv l r).2] at h
      exact h
    exact ⟨fun r => M.places.pos (M.places.loopEquiv l r), M.places.strictMono_loopEquiv l,
      fun r r' => by linarith [(h r).1.2, (h r').1.1], fun r => (h r).2⟩

/-- The marking has no other stops. -/
theorem stops_eq : P.stops (fun y => M.point (M.index y)) = M.stops := by
  ext x
  constructor
  · rintro (h | ⟨y, rfl⟩)
    · exact Or.inl h
    · exact M.point_mem_stops _
  · rintro (h | ⟨i, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨M.index.symm (.inr i), by
        show M.point (M.index (M.index.symm (.inr i))) = _
        rw [Equiv.apply_symm_apply]
        rfl⟩

/-- The mark next to a dart at which a segment starts at a crossing is the one to which one comes
first. -/
theorem index_nearMark_eq_iff_of_out {x : D.Crossing × ZMod 4} (hx : o.out (Sum.inl x) = true)
    {i : (Fin a ⊕ Fin b) ⊕ ι} : M.index (M.marking.nearMark o (Sum.inl x)) = i ↔
      Runs M.stops (P.dart (Sum.inl x)) (M.point i) := by
  rw [← Equiv.eq_symm_apply, M.hasMarksAt.nearMark_eq_iff_of_out hx, Equiv.apply_symm_apply,
    M.stops_eq]

/-- The mark next to a dart at which a segment ends at a crossing is the one from which one comes
first to that crossing. -/
theorem index_nearMark_eq_iff_of_not_out {x : D.Crossing × ZMod 4}
    (hx : o.out (Sum.inl x) = false) {i : (Fin a ⊕ Fin b) ⊕ ι} :
    M.index (M.marking.nearMark o (Sum.inl x)) = i ↔
      Runs M.stops (M.point i) (P.dart (Sum.inl x)) := by
  rw [← Equiv.eq_symm_apply, M.hasMarksAt.nearMark_eq_iff_of_not_out hx, Equiv.apply_symm_apply,
    M.stops_eq]

/-- The arcs lead from each mark to the one to which one comes first, if it is a mark and the
diagram does not end before. -/
theorem mem_arcs_iff_runs {y z : M.marking.Mark o} : (y, z) ∈ M.marking.arcs o ↔
    Runs M.stops (M.point (M.index y)) (M.point (M.index z)) ∧
      ∀ p, M.index y = Sum.inl p → o.out (Sum.inr p) = true := by
  rw [M.hasMarksAt.mem_arcs_iff, M.stops_eq]
  exact and_congr_right fun _ => forall_congr' fun p => imp_congr_left M.index.injective.eq_iff.symm

omit [Finite ι] in
/-- The marks on a segment. -/
theorem loc_eq_inl_iff {i : ι} {e : {d : D.Dart // o.out d = true}} :
    M.places.loc i = Sum.inl e ↔ Runs (Set.range P.dart) (P.dart e.1) (M.mark i) := by
  constructor
  · intro h
    have h1 := M.isAt_places i
    rw [h] at h1
    exact ⟨_, h1⟩
  · rintro ⟨θ, h⟩
    exact ((M.isAt_places i).unique (u' := .inl e) h).1

omit [Finite ι] in
/-- The marks on a closed component without crossings. -/
theorem loc_eq_inr_iff {i : ι} {l : Fin D.loops} :
    M.places.loc i = Sum.inr l ↔ ∃ θ : ℝ, θ +ᵥ P.loop l = M.mark i := by
  constructor
  · intro h
    have h1 := M.isAt_places i
    rw [h] at h1
    exact ⟨_, h1.2⟩
  · rintro ⟨θ, h⟩
    rcases h1 : M.places.loc i with e | l'
    · obtain ⟨θ', -, h2, -⟩ := M.loc_eq_inl_iff.1 h1
      refine absurd ?_ (P.vadd_loop_ne l (θ - θ') e.1)
      rw [sub_eq_neg_add, ← vadd_vadd, h, ← h2, vadd_vadd, neg_add_cancel, zero_vadd]
    · have h2 := M.isAt_places i
      rw [h1] at h2
      have h3 : (θ - M.places.pos i) +ᵥ P.loop l = P.loop l' := by
        rw [sub_eq_neg_add, ← vadd_vadd, h, ← h2.2, vadd_vadd, neg_add_cancel, zero_vadd]
      rw [((P.vadd_loop_iff _ _ _).1 h3).1]

/-- A closed component without crossings on which a mark is placed is marked. -/
theorem loopMarks_pos {i : ι} {l : Fin D.loops} {θ : ℝ} (h : θ +ᵥ P.loop l = M.mark i) :
    0 < M.marking.loopMarks l := by
  have : Nonempty {i // M.places.loc i = Sum.inr l} := ⟨i, M.loc_eq_inr_iff.2 ⟨θ, h⟩⟩
  exact Nat.card_pos

end PlacedMarks

end FurtherTheorems.TangleCobordism
