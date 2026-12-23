/-
The layers and directions of the strands of a second move.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiStandard

/-!
# The layers and directions of a second move

In the round disc of the standard second moves one strand starts and ends on the left, the other
one on the right, and one of them is above the other.  Before the move the points on the left
belong to the first strand; after it those inside the circle have changed sides.  So there are
heights of both pictures that agree outside.

* `FoamCat.StandardBigon.lieInSameLayers`, `FloerLinks.StandardAntiBigon.lieInSameLayers`: the
  layers of two parallel and of two antiparallel strands.
* `FoamCat.StandardBigon.runsParallel_bigon`: parallel strands run the same way.
* `FoamCat.StandardBigon.isSecondMove`, `FloerLinks.StandardAntiBigon.isSecondMove`: both differ
  from the bigon by a second move.
-/

open GlFoam GlFoam.Witness

namespace FoamCat.StandardBigon

/-- Heights that agree outside the disc: `s` on the left and `-s` on the right before the move, and
after it the same at the corners of the crossings on the circle, the opposite at those inside. -/
theorem exists_heights (s : ℤ) : ∃ h h' : ℝ × ℝ → ℤ, Set.EqOn h h' (interior disc)ᶜ ∧
    (∀ P : ℤ × ℤ, h (intPoint P) = if P.1 ≤ 12 then s else -s) ∧
    ∀ P ∈ bigonCorners 0 ++ bigonCorners 1,
      h' (intPoint P) = if P.1 ≤ 12 ↔ P.2 = 0 ∨ P.2 = 32 then s else -s := by
  classical
  have hh : ∀ P : ℤ × ℤ, (if (intPoint P).1 ≤ 12 then s else -s) = if P.1 ≤ 12 then s else -s := by
    intro P
    simp only [intPoint]
    norm_cast
  have outer : ∀ {a b : ℤ × ℤ}, (a, b) ∈ ([((0, 32), (-24, 16)), ((-24, 16), (0, 0)),
      ((24, 32), (48, 16)), ((48, 16), (24, 0))] : List ((ℤ × ℤ) × (ℤ × ℤ))) →
        intPoint a ∉ interior disc ∧ intPoint b ∉ interior disc := fun h =>
    ⟨fun hi => (segment_outside h).le ⟨left_mem_segment ℝ _ _, hi⟩,
      fun hi => (segment_outside h).le ⟨right_mem_segment ℝ _ _, hi⟩⟩
  have inner : ∀ {P : ℤ × ℤ}, ((P.1 : ℝ) - 12) ^ 2 + ((P.2 : ℝ) - 16) ^ 2 < 20 ^ 2 →
      intPoint P ∈ interior disc := fun h => lt_mem_interior h
  refine ⟨fun p => if p.1 ≤ 12 then s else -s,
    fun p => if p ∈ interior disc then -(if p.1 ≤ 12 then s else -s) else
      if p.1 ≤ 12 then s else -s, fun p hp => (if_neg hp).symm, hh, fun P hP => ?_⟩
  simp only [hh]
  simp only [bigonCorners, Matrix.cons_val_zero, Matrix.cons_val_one, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_neg (outer (a := (-24, 16)) (by simp)).2]; norm_num
  · rw [if_pos (inner (by norm_num))]; norm_num
  · rw [if_neg (outer (a := (48, 16)) (by simp)).2]; norm_num
  · rw [if_pos (inner (by norm_num))]; norm_num
  · rw [if_pos (inner (by norm_num))]; norm_num
  · rw [if_neg (outer (b := (-24, 16)) (by simp)).1]; norm_num
  · rw [if_pos (inner (by norm_num))]; norm_num
  · rw [if_neg (outer (b := (48, 16)) (by simp)).1]; norm_num

/-- **The strands of a parallel second move lie in layers.** -/
theorem lieInSameLayers (pos : Bool) : LieInSameLayers strands (bigon pos) disc := by
  obtain ⟨h, h', hE, hh, hh'⟩ := exists_heights (bif pos then 1 else -1)
  refine ⟨h, h', ⟨fun e he => ?_, fun c => c.elim0⟩, ⟨fun e he => ?_, fun c _ => ?_⟩, hE⟩
  · have key : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
        ((strandPoints (strandNext e)).1 ≤ 12 ↔ (strandPoints e).1 ≤ 12) := by
      decide
    exact (hh _).trans ((if_congr (key e ((inDisc_strands e).1 he)) rfl rfl).trans (hh _).symm)
  · have key : ∀ e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)),
        bigonPoints (bigonNext e) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
          bigonPoints e ∈ bigonCorners 0 ++ bigonCorners 1 ∧
          (((bigonPoints (bigonNext e)).1 ≤ 12 ↔
            (bigonPoints (bigonNext e)).2 = 0 ∨ (bigonPoints (bigonNext e)).2 = 32) ↔
          ((bigonPoints e).1 ≤ 12 ↔ (bigonPoints e).2 = 0 ∨ (bigonPoints e).2 = 32)) := by
      decide
    obtain ⟨a, b, hab⟩ := key e ((inDisc_bigon pos e).1 he)
    exact (hh' _ a).trans ((if_congr hab rfl rfl).trans (hh' _ b).symm)
  · have key : ∀ c : Fin 2, bigonPoints (firstEdge c) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
        bigonPoints (secondEdge c) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
        ((bigonPoints (firstEdge c)).1 ≤ 12 ↔
          (bigonPoints (firstEdge c)).2 = 0 ∨ (bigonPoints (firstEdge c)).2 = 32) ∧
        ¬((bigonPoints (secondEdge c)).1 ≤ 12 ↔
          (bigonPoints (secondEdge c)).2 = 0 ∨ (bigonPoints (secondEdge c)).2 = 32) := by
      decide
    obtain ⟨a, b, ha, hb⟩ := key c
    have ha := (hh' _ a).trans (if_pos ha)
    have hb := (hh' _ b).trans (if_neg hb)
    cases pos
    · show h' (intPoint (bigonPoints (firstEdge c))) < h' (intPoint (bigonPoints (secondEdge c)))
      rw [ha, hb]
      norm_num
    · show h' (intPoint (bigonPoints (secondEdge c))) < h' (intPoint (bigonPoints (firstEdge c)))
      rw [ha, hb]
      norm_num

/-- **A standard parallel bigon differs from its straight strands by a second move.** -/
theorem isSecondMove (pos : Bool) : IsSecondMove strands (bigon pos) disc 0 :=
  ⟨isMoveShape_strands, isMoveShape_bigon pos, lieInSameLayers pos⟩

/-- **The strands of a parallel second move run the same way.** -/
theorem runsParallel_bigon (pos : Bool) : RunsParallel (bigon pos) disc := by
  have next : ∀ e : Fin 10, e ∈ ([0, 1, 5, 6] : List (Fin 10)) →
      LeadsOn (bigon pos) disc e (bigonNext e) := fun e he => by
    have : e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
        bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) := by
      revert e
      decide
    exact .single ⟨(inDisc_bigon pos e).2 this.1, (inDisc_bigon pos _).2 this.2, rfl⟩
  have left := (next 0 (by decide)).trans (next 1 (by decide))
  have right := (next 5 (by decide)).trans (next 6 (by decide))
  cases pos
  exacts [⟨(0 : Fin 2), (1 : Fin 2), right, left⟩, ⟨(0 : Fin 2), (1 : Fin 2), left, right⟩]

end FoamCat.StandardBigon

namespace FloerLinks.StandardAntiBigon

open FoamCat
open FoamCat.StandardBigon (disc bigonNext strandNext bigonCorners)

/-- **The strands of an antiparallel second move lie in layers.** -/
theorem lieInSameLayers (l swap : Bool) : LieInSameLayers (strands l) (bigon l swap) disc := by
  obtain ⟨h, h', hE, hh, hh'⟩ := StandardBigon.exists_heights 1
  refine ⟨h, h', ⟨fun e he => ?_, fun c => c.elim0⟩, ⟨fun e he => ?_, fun c _ => ?_⟩, hE⟩
  · have key : ∀ (l : Bool) (e : Fin 18), e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
        ((strandPoints l (strandNext e)).1 ≤ 12 ↔ (strandPoints l e).1 ≤ 12) := by
      decide
    exact (hh _).trans ((if_congr (key l e ((inDisc_strands l e).1 he)) rfl rfl).trans (hh _).symm)
  · have key : ∀ (l : Bool), ∀ e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)),
        bigonPoints l (bigonNext e) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
          bigonPoints l e ∈ bigonCorners 0 ++ bigonCorners 1 ∧
          (((bigonPoints l (bigonNext e)).1 ≤ 12 ↔
            (bigonPoints l (bigonNext e)).2 = 0 ∨ (bigonPoints l (bigonNext e)).2 = 32) ↔
          ((bigonPoints l e).1 ≤ 12 ↔ (bigonPoints l e).2 = 0 ∨ (bigonPoints l e).2 = 32)) := by
      decide
    obtain ⟨a, b, hab⟩ := key l e ((inDisc_bigon l swap e).1 he)
    exact (hh' _ a).trans ((if_congr hab rfl rfl).trans (hh' _ b).symm)
  · have key : ∀ (l swap : Bool) (c : Fin 2),
        bigonPoints l (overIndex l swap c) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
        bigonPoints l (underIndex l swap c) ∈ bigonCorners 0 ++ bigonCorners 1 ∧
        ((bigonPoints l (overIndex l swap c)).1 ≤ 12 ↔
          (bigonPoints l (overIndex l swap c)).2 = 0 ∨
            (bigonPoints l (overIndex l swap c)).2 = 32) ∧
        ¬((bigonPoints l (underIndex l swap c)).1 ≤ 12 ↔
          (bigonPoints l (underIndex l swap c)).2 = 0 ∨
            (bigonPoints l (underIndex l swap c)).2 = 32) := by
      decide
    obtain ⟨a, b, ha, hb⟩ := key l swap c
    have ha := (hh' _ a).trans (if_pos ha)
    have hb := (hh' _ b).trans (if_neg hb)
    show h' (intPoint (bigonPoints l (underIndex l swap c))) <
      h' (intPoint (bigonPoints l (overIndex l swap c)))
    rw [ha, hb]
    norm_num

/-- **A standard antiparallel bigon differs from its straight strands by a second move.** -/
theorem isSecondMove (l : Bool) : IsSecondMove (strands l) (bigon l false) disc 0 :=
  ⟨isMoveShape_strands l, isMoveShape_bigon l false, lieInSameLayers l false⟩

end FloerLinks.StandardAntiBigon
