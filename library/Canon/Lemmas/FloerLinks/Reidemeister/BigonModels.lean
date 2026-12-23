/-
The standard bigons as models of second moves.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Numbering
import Canon.Lemmas.FloerLinks.Reidemeister.AntiMove
import Canon.Lemmas.FloerLinks.Reidemeister.StandardArcs
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMove

/-!
# Standard bigons as models

The standard parallel and antiparallel bigons, beside their straight strands, are models of second
moves of all four types for any positive number of pigments.

* `FloerLinks.MovePlacement.exists_standardBigonModel`: a model of each type.
-/

open GlFoam GlFoam.Witness FoamCat

namespace FoamCat.StandardBigon

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FloerLinks.MovePlacement

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The strands keep their two ends in the bigon. -/
theorem joins_strands_iff (pos : Bool) (p q : ℝ × ℝ) :
    Joins strands disc p q ↔ Joins (bigon pos) disc p q := by
  have hs := joins_iff_of_arcs (D := strands) (U := disc) (![0, 9] : Fin 2 → Fin 18)
    (![6, 15] : Fin 2 → Fin 18) (fun e : Fin 18 => if (e : ℕ) < 9 then 0 else 1)
    (fun x => by
      change Fin 18 at x
      simp only [IsEntry, inDisc_strands, intPoint_injective.eq_iff]
      revert x
      decide +kernel)
    (fun x => by
      change Fin 18 at x
      simp only [IsExit, inDisc_strands, intPoint_injective.eq_iff]
      revert x
      decide +kernel)
    (fun i => by
      have step : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
          strandNext e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
            Precedes strands disc e (strandNext e) := fun e h h' =>
        .single ⟨(inDisc_strands e).2 h, (inDisc_strands _).2 h', rfl⟩
      fin_cases i
      · exact (step 0 (by decide) (by decide)).trans ((step 1 (by decide) (by decide)).trans
          ((step 2 (by decide) (by decide)).trans ((step 3 (by decide) (by decide)).trans
            ((step 4 (by decide) (by decide)).trans (step 5 (by decide) (by decide))))))
      · exact (step 9 (by decide) (by decide)).trans ((step 10 (by decide) (by decide)).trans
          ((step 11 (by decide) (by decide)).trans ((step 12 (by decide) (by decide)).trans
            ((step 13 (by decide) (by decide)).trans (step 14 (by decide) (by decide)))))))
    (fun i => by fin_cases i <;> simp)
    (fun x y hx hy h => by
      change Fin 18 at x y
      rw [inDisc_strands] at hx hy
      have h' := intPoint_injective h
      clear h
      revert x y
      decide +kernel) p q
  have hb := joins_iff_of_arcs (D := bigon pos) (U := disc) (![0, 5] : Fin 2 → Fin 10)
    (![2, 7] : Fin 2 → Fin 10) (fun e : Fin 10 => if (e : ℕ) < 5 then 0 else 1)
    (fun x => by
      change Fin 10 at x
      simp only [IsEntry, inDisc_bigon, intPoint_injective.eq_iff]
      revert x
      decide +kernel)
    (fun x => by
      change Fin 10 at x
      simp only [IsExit, inDisc_bigon, intPoint_injective.eq_iff]
      revert x
      decide +kernel)
    (fun i => by
      have step : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
          bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
            Precedes (bigon pos) disc e (bigonNext e) := fun e h h' =>
        .single ⟨(inDisc_bigon pos e).2 h, (inDisc_bigon pos _).2 h', rfl⟩
      fin_cases i
      · exact (step 0 (by decide) (by decide)).trans (step 1 (by decide) (by decide))
      · exact (step 5 (by decide) (by decide)).trans (step 6 (by decide) (by decide)))
    (fun i => by fin_cases i <;> simp)
    (fun x y hx hy h => by
      change Fin 10 at x y
      rw [inDisc_bigon] at hx hy
      have h' := intPoint_injective h
      clear h
      revert x y
      decide +kernel) p q
  rw [hs, hb]
  refine exists_congr fun i => ?_
  fin_cases i <;> rfl

/-- The lower segment of each strand precedes the upper one. -/
theorem precedes_bigon (pos : Bool) :
    Precedes (bigon pos) disc (0 : Fin 10) (2 : Fin 10) ∧
      Precedes (bigon pos) disc (5 : Fin 10) (7 : Fin 10) := by
  have step : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
        Precedes (bigon pos) disc e (bigonNext e) := fun e h h' =>
    .single ⟨(inDisc_bigon pos e).2 h, (inDisc_bigon pos _).2 h', rfl⟩
  exact ⟨(step 0 (by decide) (by decide)).trans (step 1 (by decide) (by decide)),
    (step 5 (by decide) (by decide)).trans (step 6 (by decide) (by decide))⟩

/-- The standard parallel bigon is a step of a second move. -/
theorem isStepShape (pos : Bool) : IsStepShape strands (bigon pos) disc 0 := by
  refine ⟨2, 0, 2, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))), isMoveShape_strands,
    isMoveShape_bigon pos, joins_strands_iff pos, fun _ => ⟨fun c => c.elim0, ?_⟩,
    fun h => absurd h (by norm_num)⟩
  obtain ⟨h, h'⟩ := precedes_bigon pos
  intro c c' _ _
  change Fin 2 at c c'
  cases pos <;> fin_cases c <;> fin_cases c'
  all_goals first
    | exact .refl
    | exact sameArc_of_precedes h
    | exact sameArc_of_precedes h'
    | exact sameArc_symm (sameArc_of_precedes h)
    | exact sameArc_symm (sameArc_of_precedes h')

/-- Both strands meet the lower crossing first, and it is positive exactly if `pos`. -/
theorem hasBigonType (pos : Bool) : HasBigonType (bigon pos) disc 0 true pos := by
  obtain ⟨h, h'⟩ := precedes_bigon pos
  intro x y _ _ hne hxy
  change Fin 2 at x y
  have hle := of_precedes (P := fun a b : Fin 10 => (a : ℕ) ≤ b) (fun _ => le_rfl)
    (fun a b c hab hb hc hbc => by
      change Fin 10 at a b c
      rw [inDisc_bigon] at hb hc
      refine le_trans hab ?_
      have h₁ := intPoint_injective hbc
      clear hbc hab
      revert b c
      decide +kernel) hxy
  rw [isPositive_bigon]
  cases pos <;> fin_cases x <;> fin_cases y <;>
    simp [firstEdge, secondEdge] at hne hle ⊢
  exacts [h, h']

/-- **The standard parallel bigon is a model.** -/
theorem isMoveModel (N : ℕ) (pos : Bool) : IsMoveModel N strands (bigon pos) (12, 16) 20 :=
  ⟨by norm_num, agreeOutside pos, crossingsApart_strands, crossingsApart_bigon pos,
    touchesRimAtEnds_strands, touchesRimAtEnds_bigon pos, isStepShape pos, (hasLocalMaps N pos).1⟩

end FoamCat.StandardBigon

namespace FloerLinks.StandardAntiBigon

open MovePlacement
open FoamCat.StandardBigon (disc bigonNext strandNext)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The first segment of each strand of the bigon precedes the last. -/
theorem precedes_bigon (l : Bool) :
    Precedes (bigon l false) disc (0 : Fin 10) (2 : Fin 10) ∧
      Precedes (bigon l false) disc (5 : Fin 10) (7 : Fin 10) := by
  have step : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      bigonNext e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
        Precedes (bigon l false) disc e (bigonNext e) := fun e h h' =>
    .single ⟨(inDisc_bigon l false e).2 h, (inDisc_bigon l false _).2 h', rfl⟩
  exact ⟨(step 0 (by decide) (by decide)).trans (step 1 (by decide) (by decide)),
    (step 5 (by decide) (by decide)).trans (step 6 (by decide) (by decide))⟩

/-- The strands keep their two ends in the bigon. -/
theorem joins_strands_iff (l : Bool) (p q : ℝ × ℝ) :
    Joins (strands l) disc p q ↔ Joins (bigon l false) disc p q := by
  have hs := joins_iff_of_arcs (D := strands l) (U := disc) (![0, 9] : Fin 2 → Fin 18)
    (![6, 15] : Fin 2 → Fin 18) (fun e : Fin 18 => if (e : ℕ) < 9 then 0 else 1)
    (fun x => by
      change Fin 18 at x
      simp only [IsEntry, inDisc_strands, intPoint_injective.eq_iff]
      revert x
      cases l <;> decide +kernel)
    (fun x => by
      change Fin 18 at x
      simp only [IsExit, inDisc_strands, intPoint_injective.eq_iff]
      revert x
      cases l <;> decide +kernel)
    (fun i => by
      have step : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
          strandNext e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
            Precedes (strands l) disc e (strandNext e) := fun e h h' =>
        .single ⟨(inDisc_strands l e).2 h, (inDisc_strands l _).2 h', rfl⟩
      fin_cases i
      · exact (step 0 (by decide) (by decide)).trans ((step 1 (by decide) (by decide)).trans
          ((step 2 (by decide) (by decide)).trans ((step 3 (by decide) (by decide)).trans
            ((step 4 (by decide) (by decide)).trans (step 5 (by decide) (by decide))))))
      · exact (step 9 (by decide) (by decide)).trans ((step 10 (by decide) (by decide)).trans
          ((step 11 (by decide) (by decide)).trans ((step 12 (by decide) (by decide)).trans
            ((step 13 (by decide) (by decide)).trans (step 14 (by decide) (by decide)))))))
    (fun i => by fin_cases i <;> simp)
    (fun x y hx hy h => by
      change Fin 18 at x y
      rw [inDisc_strands] at hx hy
      have h' := intPoint_injective h
      clear h
      revert x y
      cases l <;> decide +kernel) p q
  have hb := joins_iff_of_arcs (D := bigon l false) (U := disc) (![0, 5] : Fin 2 → Fin 10)
    (![2, 7] : Fin 2 → Fin 10) (fun e : Fin 10 => if (e : ℕ) < 5 then 0 else 1)
    (fun x => by
      change Fin 10 at x
      simp only [IsEntry, inDisc_bigon, intPoint_injective.eq_iff]
      revert x
      cases l <;> decide +kernel)
    (fun x => by
      change Fin 10 at x
      simp only [IsExit, inDisc_bigon, intPoint_injective.eq_iff]
      revert x
      cases l <;> decide +kernel)
    (fun i => by
      obtain ⟨h, h'⟩ := precedes_bigon l
      fin_cases i
      exacts [h, h'])
    (fun i => by fin_cases i <;> simp)
    (fun x y hx hy h => by
      change Fin 10 at x y
      rw [inDisc_bigon] at hx hy
      have h' := intPoint_injective h
      clear h
      revert x y
      cases l <;> decide +kernel) p q
  rw [hs, hb]
  refine exists_congr fun i => ?_
  fin_cases i <;> rfl

/-- The standard antiparallel bigon is a step of a second move. -/
theorem isStepShape (l : Bool) : IsStepShape (strands l) (bigon l false) disc 0 := by
  refine ⟨2, 0, 2, .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))), isMoveShape_strands l,
    isMoveShape_bigon l false, joins_strands_iff l, fun _ => ⟨fun c => c.elim0, ?_⟩,
    fun h => absurd h (by norm_num)⟩
  obtain ⟨h, h'⟩ := precedes_bigon l
  intro c c' _ _
  change Fin 2 at c c'
  cases l <;> fin_cases c <;> fin_cases c'
  all_goals first
    | exact .refl
    | exact sameArc_of_precedes h
    | exact sameArc_of_precedes h'
    | exact sameArc_symm (sameArc_of_precedes h)
    | exact sameArc_symm (sameArc_of_precedes h')

/-- The over strand meets the positive crossing first exactly in the mirror picture, and the under
strand meets that crossing last. -/
theorem hasBigonType (l : Bool) : HasBigonType (bigon l false) disc 0 false (!l) := by
  intro x y _ _ hne hxy
  change Fin 2 at x y
  have along : ∀ {a b : Fin 10}, Precedes (bigon l false) disc a b → (a : ℕ) ≤ b :=
    fun h => of_precedes (P := fun a b : Fin 10 => (a : ℕ) ≤ b) (fun _ => le_rfl)
      (fun a b c hab hb hc hbc => by
        change Fin 10 at a b c
        rw [inDisc_bigon] at hb hc
        refine le_trans hab ?_
        have h₁ := intPoint_injective hbc
        clear hbc hab
        revert b c
        cases l <;> decide +kernel) h
  have hle := along hxy
  refine ⟨?_, iff_of_false (fun h => ?_) Bool.false_ne_true⟩
  · rw [isPositive_bigon]
    cases l <;> fin_cases x <;> fin_cases y <;>
      simp [overIndex, level, firstEdge, secondEdge] at hne hle ⊢
  · have hle' := along h
    cases l <;> fin_cases x <;> fin_cases y <;>
      simp [overIndex, underIndex, level, firstEdge, secondEdge] at hne hle hle'

/-- **The standard antiparallel bigon is a model.** -/
theorem isMoveModel {N : ℕ} (hN : 0 < N) (l : Bool) :
    IsMoveModel N (strands l) (bigon l false) (12, 16) 20 :=
  ⟨by norm_num, agreeOutside l false, crossingsApart_strands l, crossingsApart_bigon l false,
    touchesRimAtEnds_strands l, touchesRimAtEnds_bigon l false, isStepShape l,
    (hasLocalMaps hN l).1⟩

end FloerLinks.StandardAntiBigon

namespace FloerLinks.MovePlacement

/-- **There are models of second moves of every type**, the crossings in the second tangle. -/
theorem exists_standardBigonModel {N : ℕ} (hN : 0 < N) (parallel pos : Bool) :
    ∃ S S' c r, IsMoveModel N S S' c r ∧ IsMoveShape S' (roundDisc c r) 0 2 2 ∧
      HasBigonType S' (roundDisc c r) 0 parallel pos := by
  cases parallel
  · refine ⟨_, _, _, _, StandardAntiBigon.isMoveModel hN (!pos),
      StandardAntiBigon.isMoveShape_bigon (!pos) false, ?_⟩
    have := StandardAntiBigon.hasBigonType (!pos)
    rwa [Bool.not_not] at this
  · exact ⟨_, _, _, _, FoamCat.StandardBigon.isMoveModel N pos,
      FoamCat.StandardBigon.isMoveShape_bigon pos, FoamCat.StandardBigon.hasBigonType pos⟩

end FloerLinks.MovePlacement
