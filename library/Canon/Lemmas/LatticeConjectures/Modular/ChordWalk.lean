/-
The moves of one chord of a plaquette curve at a splitting vertex.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingVisit
import Canon.Lemmas.LatticeConjectures.Modular.VisitWalk

/-!
# The moves along a chord

At a splitting vertex the steps of an end along a chord are the steps of a walk from the position
of the first point to that of the second one.  All its swings lie in the sheet of the chord, so as
a morphism, between any objects on the legs, it is one move between the gaps of the two points.
A walk is determined by its start and its steps.

## Main results

* `LatticeConjectures.Modular.walkHom_append`, `LatticeConjectures.Modular.walkHom_eq_place`.
* `LatticeConjectures.exists_chordWalk`: the walk of a chord and its moves.
* `LatticeConjectures.walk_eq_of_map_localOf`: a walk is determined by its steps.
-/

open CategoryTheory MonoidalCategory BraidSlide CombinatorialMapB FusionTheory
  FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures

namespace Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The moves of a joined walk are the moves of the two walks in turn. -/
theorem walkHom_append (S A X : T.Obj) : ∀ {P Q R : Pos} (w : Walk P Q) (w' : Walk Q R),
    walkHom B S A X (w.append w') = walkHom B S A X w ≪≫ walkHom B S A X w'
  | _, _, _, .nil _, _ => (Iso.refl_trans _).symm
  | _, _, _, .cons st w, w' => by
    simp [Walk.append, walkHom, walkHom_append S A X w w', Iso.trans_assoc]

/-- A walk that swings in one sheet only is one move in this sheet. -/
theorem walkHom_eq_place (o : Bool) (S A X : T.Obj) : ∀ {P Q : Pos} (w : Walk P Q),
    (∀ l o' back, Step.swing l o' back ∈ w.steps → o' = o) →
      (walkHom B S A X w).hom =
        letI := B.braidedCategory
        (place o S [A, X] (gap P)).inv ≫ (place o S [A, X] (gap Q)).hom
  | _, _, .nil P, _ => by
    let _ := B.braidedCategory
    exact (Iso.inv_hom_id _).symm
  | _, _, .cons st w, h => by
    let _ := B.braidedCategory
    simp only [walkHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [walkHom_eq_place o S A X w fun l o' back hm => h l o' back (List.mem_cons_of_mem _ hm)]
    cases st with
    | slide l =>
      rw [Step.gap_slide, Iso.inv_hom_id_assoc]
    | swing l o' back =>
      obtain rfl := h l o' back List.mem_cons_self
      simp only [Step.sheet, Iso.hom_inv_id_assoc]

end Modular

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {r : D} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq D] in
/-- Steps seen at the vertex determine the steps. -/
theorem localOf_injective (r : D) : Function.Injective (localOf Γ r) := by
  rintro (l | ⟨l, o, back⟩) (l' | ⟨l', o', back'⟩) h <;>
    simp only [localOf, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · rw [dartOf_injective hΓ r h]
  · obtain ⟨h, rfl, rfl⟩ := h
    rw [dartOf_injective hΓ r h]

omit hΓ [Fintype D] [DecidableEq D] in
/-- Walks from one position with the same steps end at one position and are equal. -/
theorem walk_heq_of_steps : ∀ {P Q : Pos} (w : Walk P Q) {P' Q' : Pos} (w' : Walk P' Q'),
    P = P' → w.steps = w'.steps → Q = Q' ∧ HEq w w'
  | _, _, .nil _, _, _, .nil _, h, _ => ⟨h, by subst h; rfl⟩
  | _, _, .nil _, _, _, .cons _ _, _, h => by simp [Walk.steps] at h
  | _, _, .cons _ _, _, _, .nil _, _, h => by simp [Walk.steps] at h
  | _, _, .cons st w, _, _, .cons st' w', _, h => by
    simp only [Walk.steps, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, hw⟩ := walk_heq_of_steps w w' rfl h
    cases eq_of_heq hw
    exact ⟨rfl, HEq.rfl⟩

omit [DecidableEq D] in
/-- A walk is determined by its steps seen at the vertex. -/
theorem walk_eq_of_map_localOf {P Q : Pos} (w w' : Walk P Q)
    (h : w.steps.map (localOf Γ r) = w'.steps.map (localOf Γ r)) : w = w' :=
  eq_of_heq (walk_heq_of_steps w w' rfl (List.map_injective_iff.2 (localOf_injective hΓ r) h)).2

variable {P : Type*} {L : PlaquetteCurves Γ P} {b : {dir : E → D // Γ.IsBranching dir}}

omit hΓ in
/-- The swings along a chord lie in the sheet of its first point. -/
theorem sheet_of_mem_chordSteps {y z : Γ.SidePoint L.mid L.corner} {d : D} {o back : Bool}
    (h : Sum.inl (Sum.inr (d, o, back)) ∈ L.chordSteps b y z) : o = y.2.2.1 := by
  unfold PlaquetteCurves.chordSteps at h
  by_cases h1 : legsPassed y z = 0 ∧ y.2.1 = false ∧ z.2.1 = false
  · rw [if_pos h1] at h
    split_ifs at h <;> simp at h
  · rw [if_neg h1] at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons] at h
    rcases h with hm | ⟨j, -, hm | hm⟩
    · split_ifs at hm <;> simp_all
    · simp at hm
    · split_ifs at hm <;> simp_all

variable [Fintype E] [DecidableEq E] [DecidableEq V]
  (hr : Γ.IsRoot b.1 r) (hin : b.1 (Γ.edge r) ≠ r)
include hr hin

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- The position of the stop of a point is the dart and side of the end at that point. -/
theorem seenPos_stop {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    seenPos Γ r (stopOf Γ r y).pos = (y.1, L.sideOfEnd b y) := by
  obtain ⟨d, k, o, i⟩ := y
  obtain ⟨l, rfl⟩ := exists_dartOf_eq hΓ hy
  cases l <;> cases k <;>
    simp [stopOf, legOf_dartOf hΓ, Stop.pos, seenPos, PlaquetteCurves.sideOfEnd,
      dir_dartOf_iff hr hin]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
/-- **The walk of a chord.** Its steps are those of the chord and as a morphism it is one move in
the sheet of the chord. -/
theorem exists_chordWalk {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    (B : T.Braiding) {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    ∃ w : Walk (stopOf Γ r y).pos (stopOf Γ r (L.chord y)).pos,
      w.steps.map (localOf Γ r) = (L.chordSteps b y (L.chord y)).filterMap Sum.getLeft? ∧
      ∀ S A X : T.Obj, (Modular.walkHom B S A X w).hom =
        letI := B.braidedCategory
        (place y.2.2.1 S [A, X] (gap (stopOf Γ r y).pos)).inv ≫
          (place y.2.2.1 S [A, X] (gap (stopOf Γ r (L.chord y)).pos)).hom := by
  have hz : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  have h := PlaquetteCurves.chordSteps_isEndWalk (b := b) hΓ y (L.chord y) (L.chord_vert y)
  rw [← seenPos_stop hΓ hr hin hy, ← seenPos_stop hΓ hr hin hz] at h
  obtain ⟨w, hw⟩ := exists_walk_of_isEndWalk hΓ _ _ _ h
  refine ⟨w, hw, fun S A X => Modular.walkHom_eq_place B _ S A X w fun l o back hm => ?_⟩
  have hm' := List.mem_map_of_mem (f := localOf Γ r) hm
  rw [hw] at hm'
  simp only [List.mem_filterMap, localOf] at hm'
  obtain ⟨st, hst, he⟩ := hm'
  rcases st with ⟨_ | ⟨d, o', back'⟩⟩ | st
  · simp at he
  · simp only [Sum.getLeft?, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact sheet_of_mem_chordSteps hst
  · simp at he

end LatticeConjectures
