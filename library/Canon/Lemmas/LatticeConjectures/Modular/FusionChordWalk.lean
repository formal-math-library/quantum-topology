/-
The moves of one chord of a plaquette curve at a fusion vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.ChordWalk
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitWalk

/-!
# The moves along a chord at a fusion vertex

At a fusion vertex the moves of an end along a chord mirror, run backwards, the steps of a walk
round a splitting vertex from the mirror of the second point to that of the first one. Undone,
that walk is one move in the sheet of the chord from the gap of the mirror of the first point to
that of the second one. A walk is determined by its two ends and the moves that mirror it.

## Main results

* `LatticeConjectures.exists_fusionChordWalk`: the walk of a chord and its moves.
* `LatticeConjectures.walk_eq_of_map_mirrorStep`: a walk is determined by its mirror.
-/

open CategoryTheory MonoidalCategory BraidSlide CombinatorialMapB FusionTheory
  FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {r : D} (hΓ : Γ.IsTrivalent)
include hΓ

omit [DecidableEq D] in
/-- The mirrors of steps determine the steps. -/
theorem mirrorStep_injective (r : D) :
    Function.Injective (FusionVertex.mirrorStep Γ r) := by
  have hd : Function.Injective (FusionVertex.dart Γ r) := by
    have n1 := hΓ.rot_ne r
    have n2 := hΓ.rot_rot_ne r
    have n3 := hΓ.rot_rot_ne_rot r
    intro l l' h
    cases l <;> cases l' <;> simp_all [FusionVertex.dart, eq_comm]
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  rintro (l | ⟨l, o, back⟩) (l' | ⟨l', o', back'⟩) h
  · cases l <;> cases l' <;> simp_all [FusionVertex.mirrorStep, eq_comm]
  · cases l <;> simp [FusionVertex.mirrorStep] at h
  · cases l' <;> simp [FusionVertex.mirrorStep] at h
  · simp only [FusionVertex.mirrorStep, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨h, rfl, rfl⟩ := h
    rw [hd h]

omit [DecidableEq D] in
/-- A walk is determined by the moves that mirror it. -/
theorem walk_eq_of_map_mirrorStep {P Q : Pos} (w w' : Walk P Q)
    (h : w.steps.map (FusionVertex.mirrorStep Γ r) =
      w'.steps.map (FusionVertex.mirrorStep Γ r)) : w = w' :=
  eq_of_heq
    (walk_heq_of_steps w w' rfl (List.map_injective_iff.2 (mirrorStep_injective hΓ r) h)).2

variable {P₀ : Type*} {L : PlaquetteCurves Γ P₀} {b : {dir : E → D // Γ.IsBranching dir}}
  [DecidableEq E] [DecidableEq V] (hr : Γ.IsRoot b.1 r) (ho : b.1 (Γ.edge r) = r)
include hr ho

omit [DecidableEq E] [DecidableEq V] in
/-- The mirror of the side of an end at a point of the vertex. -/
theorem mirrorPos_point {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    FusionVertex.seenPos Γ r
        (FusionVertex.leg Γ r y.1, !(y.2.1 && decide (y.1 ≠ r))) =
      (y.1, L.sideOfEnd b y) := by
  have o1 : ¬ b.1 (Γ.edge (Γ.rot r)) = Γ.rot r := hr.1.1 ho
  have o2 : ¬ b.1 (Γ.edge (Γ.rot (Γ.rot r))) = Γ.rot (Γ.rot r) := hr.2.1 ho
  have n1 := hΓ.rot_ne r
  have n2 := hΓ.rot_rot_ne r
  have n3 := hΓ.rot_rot_ne_rot r
  obtain ⟨d, k, o, i⟩ := y
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with rfl | rfl | rfl <;> cases k <;>
    simp [FusionVertex.leg, FusionVertex.seenPos, FusionVertex.dart, PlaquetteCurves.sideOfEnd,
      ho, o1, o2, n1, n2, n3]

omit [DecidableEq E] [DecidableEq V] in
/-- **The walk of a chord at a fusion vertex.** The moves along the chord mirror it, run
backwards, and undone it is one move in the sheet of the chord. -/
theorem exists_fusionChordWalk {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    (B : T.Braiding) {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    ∃ w : Walk
        (FusionVertex.leg Γ r (L.chord y).1, !((L.chord y).2.1 && decide ((L.chord y).1 ≠ r)))
        (FusionVertex.leg Γ r y.1, !(y.2.1 && decide (y.1 ≠ r))),
      (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
          (L.chordSteps b y (L.chord y)).filterMap Sum.getLeft? ∧
        ∀ S A X : T.Obj, (Modular.walkHom B S A X w).inv =
          letI := B.braidedCategory
          (place y.2.2.1 S [A, X]
              (gap (FusionVertex.leg Γ r y.1, !(y.2.1 && decide (y.1 ≠ r))))).inv ≫
            (place y.2.2.1 S [A, X] (gap (FusionVertex.leg Γ r (L.chord y).1,
              !((L.chord y).2.1 && decide ((L.chord y).1 ≠ r))))).hom := by
  let _ := B.braidedCategory
  have hz : Γ.vert (L.chord y).1 = Γ.vert r := (L.chord_vert y).trans hy
  have h := PlaquetteCurves.chordSteps_isEndWalk (b := b) hΓ y (L.chord y) (L.chord_vert y)
  rw [← mirrorPos_point hΓ hr ho hy, ← mirrorPos_point hΓ hr ho hz] at h
  obtain ⟨w, hw⟩ := exists_mirrorWalk_of_isEndWalk hΓ _ _ _ h
  refine ⟨w, hw, fun S A X => ?_⟩
  have hsheet : ∀ l o back, Step.swing l o back ∈ w.steps → o = y.2.2.1 := by
    intro l o back hm
    have hm' := List.mem_reverse.2 (List.mem_map_of_mem (f := FusionVertex.mirrorStep Γ r) hm)
    rw [hw] at hm'
    simp only [List.mem_filterMap, FusionVertex.mirrorStep] at hm'
    obtain ⟨st, hst, he⟩ := hm'
    rcases st with st | st
    · obtain rfl := Option.some.inj he
      exact sheet_of_mem_chordSteps hst
    · simp at he
  rw [← cancel_epi (Modular.walkHom B S A X w).hom, Iso.hom_inv_id,
    Modular.walkHom_eq_place B _ S A X w hsheet]
  simp

end LatticeConjectures
