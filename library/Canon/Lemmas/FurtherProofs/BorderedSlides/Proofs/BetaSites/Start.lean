/-
The first double finger between two beta circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Pairs

/-!
# The first double finger

In a map with only bigons and squares off the marked faces, a double finger from a tracked square
between two circles makes a pair of fronts: one at its tip and one at its root.

## Main results

* `FurtherProofs.BorderedSlides.CanDouble.isPair`: the two fronts.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push

variable {M : SquareMap}

namespace CanDouble

variable {T : Tracking M} {b : Bool} {s : M.Dart} (h : CanDouble T b s (M.sB s))
include h

/-- The dart before the front at the root. -/
abbrev root : (poked h.canPush_inner).Dart := .inl (.inl (innerEnd M s))

/-- The outer edge at the root. -/
theorem fB_root : (poked h.canPush_inner).fB h.root = .inl (.inl (M.sA (M.sB (M.fB s)))) := by
  show Sum.inl (Sum.inl (M.fB (innerEnd M s))) = _
  rw [innerEnd, ← M.sB_fB, M.fB_fB, sA_sB_comm h.half_eq]

/-- The inner edge at the root. -/
theorem sA_fB_root : (poked h.canPush_inner).sA ((poked h.canPush_inner).fB h.root) =
    .inl (.inl (M.sB (M.fB s))) := by
  rw [h.fB_root, h.sA_inl (h.not_alphaEnd_of_inside ?_), M.sA_sA]
  rw [T.inside_sA, T.inside_sB]
  exact h.inside

/-- The outer edge at the root leads to the mouth. -/
theorem sB_root : (poked h.canPush_inner).sB h.root = .inr (0, false, false, true) := by
  have h1 : h.root =
      .inl (betaEnd (M := poked h.canPush) (.inl (M.sA (M.fB s))) (false, true)) := by
    rw [h.betaEnd_inner]
    exact congrArg (fun x => Sum.inl (Sum.inl x)) (M.sB_fB _)
  rw [h1]
  exact push_sB_betaEnd h.canPush_inner false true

/-- Behind the inner edge at the root there are two darts. -/
theorem eq_or_eq_of_sameFace {y : (poked h.canPush).Dart}
    (hy : (poked h.canPush).SameFace (.inl (M.sB s)) y) :
    y = .inl (M.sB s) ∨ y = .inr (0, false, false, false) := by
  have h1 : (poked h.canPush).sA (.inl (M.sB s)) = .inr (0, false, false, false) :=
    push_sA_alphaEnd h.canPush 0 false false
  have h2 : (poked h.canPush).sB (.inl (M.sB s)) = .inr (0, false, false, false) :=
    push_sB_betaEnd h.canPush false false
  refine hy.mem_of_closed (T := {.inl (M.sB s), .inr (0, false, false, false)}) ?_ (.inl rfl)
  rintro z (rfl | rfl)
  · exact ⟨.inr h1, .inr h2⟩
  · exact ⟨.inl rfl, .inl (by rw [← h2, SquareMap.sB_sB])⟩

/-- Behind the inner edge at the root there is a bigon. -/
theorem half_root_le : (poked h.canPush_inner).half (.inl (.inl (M.sB s))) ≤ 1 := by
  have hs : ¬ M.SameFace s (M.fB s) := fun hs => h.not_inside ((T.inside_iff hs).2 h.inside)
  refine (half_inl_le (k₁ := 0) (k₂ := 0) h.canPush_inner h.sameFace_inner (fun h' => ?_)
    (fun h' => ?_) fun h' => ?_).trans
    (half_low_le h.canPush rfl (half_pos s) hs (k := 0) (by simp))
  · refine h.not_inside ((T.inside_iff ?_).1 h.inside)
    exact sameFace_sB_right.1 (sameFace_sA_left.1 (sameFace_of_inl h.canPush h.sameFace h'))
  · exact absurd h'.symm (not_sameFace_tipDart_inner h.canPush false _)
  · rcases h.eq_or_eq_of_sameFace h' with e | e
    · refine absurd h.along_sA (Tracking.not_along_not ?_)
      rw [← M.fB_fB (M.sA _), show M.fB (M.sA (M.fB s)) = M.sB s from Sum.inl_injective e]
      exact h.along_fB
    · exact absurd e Sum.inl_ne_inr

/-- **At the root there is a second front.** -/
theorem isFront_root : IsFront h.tracking (!b) h.root where
  inside := by
    rw [h.fB_root]
    show T.inside (M.sA (M.sB (M.fB s)))
    rw [T.inside_sA, T.inside_sB]
    exact h.inside
  along := by
    rw [h.fB_root, h.along_inl, sA_sB_comm h.half_eq, T.along_sB]
    exact h.along_sA
  along_sA := by
    rw [h.sA_fB_root, h.along_inl, T.along_sB]
    simpa using h.along
  not_marked := by
    rw [h.sA_fB_root]
    show ¬ M.marked (M.fB (M.sB (M.fB s)))
    rw [← M.sB_fB, M.fB_fB, M.marked_sB]
    exact h.not_marked
  half_le := by
    rw [h.sA_fB_root]
    show (poked h.canPush_inner).half (.inl (.inl (M.fB (M.sB (M.fB s))))) ≤ 1
    rw [← M.sB_fB, M.fB_fB]
    exact h.half_root_le
  along_next := by
    rw [h.sB_root]
    have := h.along_sA
    cases b <;> exact this

/-- The bigon behind the front at the root. -/
theorem innerEnd_root : innerEnd (poked h.canPush_inner) h.root =
    .inl (.inr (0, false, false, false)) := by
  show (poked h.canPush_inner).sB ((poked h.canPush_inner).fB ((poked h.canPush_inner).sA
    ((poked h.canPush_inner).fB h.root))) = _
  rw [h.sA_fB_root]
  show (poked h.canPush_inner).sB (.inl (.inl (M.fB (M.sB (M.fB s))))) = _
  rw [← M.sB_fB, M.fB_fB]
  refine (push_sB_inl h.canPush_inner ?_).trans
    (congrArg Sum.inl (push_sB_betaEnd h.canPush false false))
  rintro ⟨⟨e, k⟩, hq⟩
  have hq' : betaEnd (M.sA (M.fB s)) (e, k) = M.sB s :=
    Sum.inl_injective ((h.betaEnd_inner (e, k)).symm.trans hq)
  have hb := hq' ▸ h.along_fB
  have hs := h.along_sA
  cases k
  · refine Tracking.not_along_fB (b := !b) ?_ hb
    cases e
    exacts [T.along_sB.2 hs, hs]
  · refine Tracking.not_along_not hb ?_
    cases e
    · show T.along (!b) (M.fB (M.fB (M.sB (M.sA (M.fB s)))))
      rwa [M.fB_fB, T.along_sB]
    · show T.along (!b) (M.fB (M.fB (M.sA (M.fB s))))
      rwa [M.fB_fB]

/-- **The first double finger makes two fronts.** -/
theorem isPair (hle : ∀ y, ¬ M.marked y → M.half y ≤ 2) {m n : ℕ}
    (hm : Leads {s} m (M.fA (M.sB s)))
    (hn : M.marked (innerEnd M s) ∧ n = 0 ∨
      ∃ k, Leads {innerEnd M s} k (M.fA (M.sB (innerEnd M s))) ∧ n = k + 1) :
    IsPair h.tracking b h.tip h.root m n where
  fst := h.isFront
  snd := h.isFront_root
  parity_eq := by
    rw [h.parity_tip]
    show M.parity (innerEnd M s) = M.parity s
    simp [innerEnd]
  ne_fst := by
    rw [h.innerEnd_root]
    intro e
    simpa using Sum.inr_injective (Sum.inl_injective e)
  ne_snd := by
    rw [h.innerEnd_tip]
    exact Sum.inl_ne_inr
  leads_fst := by
    rw [h.sA_sB_tip, h.innerEnd_root]
    refine h.leads (b' := b) (fun {y} hy hF => ⟨hF, fun e => ?_, ?_⟩) ?_ (by simp) hm
    · exact Tracking.not_along_not hy (e ▸ Tracking.along_fB_innerEnd h.along_sA)
    · rintro (e | e) <;> exact Sum.inl_ne_inr (Sum.inl_injective e)
    · rw [← M.fA_fB, T.along_fA]
      exact h.along_fB
  leads_snd := by
    rw [h.innerEnd_tip]
    rcases hn with ⟨hm, rfl⟩ | ⟨k, hk, rfl⟩
    · show (poked h.canPush_inner).marked _
      rw [SquareMap.marked_sA, SquareMap.marked_sB]
      exact hm
    · rw [h.sB_root]
      refine ⟨?_, ?_⟩
      · rintro (e | e)
        · exact Sum.inr_ne_inl e
        · simpa using Sum.inr_injective e
      · have h1 : (poked h.canPush_inner).fA ((poked h.canPush_inner).sB
            ((poked h.canPush_inner).sA (.inr (0, false, false, true)))) =
              .inl (.inl (M.fA (M.sB (innerEnd M s)))) := by
          rw [innerEnd, M.sB_sB]
          exact congrArg (poked h.canPush_inner).fA (push_sB_zero h.canPush_inner true true)
        rw [h1]
        refine h.leads (b' := !b) (fun {y} hy hF => ⟨fun e => ?_, hF, ?_⟩) ?_
          (by simp [innerEnd]) hk
        · exact Tracking.not_along_not h.along (e ▸ hy)
        · rintro (e | e)
          · exact hF (Sum.inl_injective (Sum.inl_injective e))
          · exact Sum.inl_ne_inr e
        · rw [← M.fA_fB, T.along_fA, ← M.sB_fB, T.along_sB]
          exact Tracking.along_fB_innerEnd h.along_sA
  half_le y hy := by
    have hin : ∀ {x}, ¬ T.inside x → ¬ M.SameFace (M.fB s) x := fun hx hs =>
      hx ((T.inside_iff hs).1 h.inside)
    have key : ∀ x, T.along (!b) (M.fB x) →
        (∀ i ≤ 0, x ≠ M.corner s i) ∧ ∀ i < 0, x ≠ M.sA (M.corner s i) := fun x hx => by
      refine ⟨fun i hi e => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      obtain rfl := Nat.le_zero.1 hi
      exact Tracking.not_along_not h.along_fB ((show x = M.sB s from e) ▸ hx)
    rw [h.sameFace_tip]
    refine half_doubleFinger_le (z := innerEnd M s) (j := 0) h.canPush h.canPush_inner rfl
      (half_pos s) zero_le_one h.half_eq (hin h.not_inside) (hin (h.not_inside_alphaEnd false true))
      (hin (Tracking.not_inside_fB ((T.inside_sA _).2 h.inside))) ?_ (fun y hy => ?_) hy
    · rintro x (rfl | rfl)
      exacts [key _ (Tracking.along_fB_innerEnd h.along_sA), key _ (by simpa using h.along_sA)]
    · have := hle y hy
      rw [innerEnd, sameFace_sB_right]
      split_ifs <;> omega

end CanDouble

end FurtherProofs.BorderedSlides
