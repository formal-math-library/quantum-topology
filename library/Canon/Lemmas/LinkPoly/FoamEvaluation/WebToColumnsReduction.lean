/-
From a sweep to a column word.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsBridge
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsBrickWord
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsClosed
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColumnWordWeb

/-!
# Every swept web reduces to a column word

A swept web has the events of a column run between sorted states.  The brick web of the true
heights of the run has these events, and it is congruent modulo `N` to the residues of the upward
word.  So a property that passes through the moves of brick webs and depends on the events only
holds of the web.

## Main results

* `GlFoam.ColumnWord.BrickMoves.of_hasSweep`: the property of every swept web.
-/

namespace GlFoam

open Function

namespace ColumnRun

variable {N : ℕ} {U T U' T' : ℤ → ℤ} {ops : List (ℤ × ℤ × ℤ)} {es : List SliceEvent}

/-- Each change of a run moves a true height by at most `N`. -/
theorem abs_trueWord_step_le (h : ColumnRun N U T ops U' T' es) (n : ℕ) (i : ℤ) :
    |ColumnWord.endState T ((trueWord T ops).take (n + 1)) i -
      ColumnWord.endState T ((trueWord T ops).take n) i| ≤ N := by
  induction h generalizing n with
  | nil _ => simp [trueWord]
  | @cons U T U' T' b t u ops es hst hc _ ih =>
    cases n with
    | zero =>
      simp only [trueWord, List.take_succ_cons, List.take_zero, ColumnWord.endState_cons,
        ColumnWord.step_eq_update]
      simp only [ColumnWord.endState, List.foldl_nil, update_apply]
      split_ifs with hi
      · subst hi
        exact hc.1
      · simp
    | succ n =>
      simp only [trueWord, List.take_succ_cons, ColumnWord.endState_cons,
        ColumnWord.step_eq_update]
      exact ih n

/-- The true heights of a run between states without strands give a bounded height on bricks. -/
theorem isBounded_wordHeight (h : ColumnRun N U 0 ops U' 0 es) :
    Brick.IsBounded N (ColumnWord.wordHeight id 0 (trueWord 0 ops)) := by
  intro s
  obtain ⟨-, -, hend, -, hall⟩ := h.exists_words
  have hW : ∀ q : ℤ × ℤ, ColumnWord.wordHeight id 0 (trueWord 0 ops) q =
      ColumnWord.endState 0 ((trueWord 0 ops).take (ColumnWord.slot q)) q.1 := fun q =>
    ColumnWord.wordHeight_apply (h := (0 : ℤ → ℤ)) (f := id) (fun _ => rfl) hend q
  rw [Brick.jump, hW, hW]
  set g := fun k => ColumnWord.endState (0 : ℤ → ℤ) ((trueWord 0 ops).take k) with hg
  have key : ∀ k, ∀ x : ℤ,
      |g k (x - 1) - g k x| ≤ N ∧ |g (k + 1) x - g k x| ≤ N ∧
        |g k (x - 1) - g (k + 1) x| ≤ N ∧ |g (k + 1) (x - 1) - g k x| ≤ N := by
    intro k x
    have h1 := (hall k).jump (x - 1)
    have h2 := (hall (k + 1)).jump (x - 1)
    rw [sub_add_cancel] at h1 h2
    have h3 := h.abs_trueWord_step_le k x
    obtain ⟨c, hc⟩ := ColumnWord.exists_endState_take_succ (0 : ℤ → ℤ) (trueWord 0 ops) k
    refine ⟨h1, h3, ?_, ?_⟩
    · by_cases hx : x = c
      · have e : g (k + 1) (x - 1) = g k (x - 1) := hc (x - 1) (by omega)
        rw [← e]
        exact h2
      · have e : g (k + 1) x = g k x := hc x hx
        rw [e]
        exact h1
    · by_cases hx : x = c
      · have e : g (k + 1) (x - 1) = g k (x - 1) := hc (x - 1) (by omega)
        rw [e]
        exact h1
      · have e : g (k + 1) x = g k x := hc x hx
        rw [← e]
        exact h2
  obtain ⟨⟨i, j⟩, k⟩ := s
  obtain ⟨a, ha⟩ : ∃ a, ColumnWord.slot (i, j) = a := ⟨_, rfl⟩
  have hlow : ColumnWord.slot (i, j - 1) + 1 = a ∨ ColumnWord.slot (i, j - 1) = a := by
    simp only [ColumnWord.slot] at ha ⊢; omega
  have hl : ColumnWord.slot (i - 1, j) + 1 = a ∨ ColumnWord.slot (i - 1, j) = a := by
    simp only [ColumnWord.slot] at ha ⊢; omega
  have hl' : ColumnWord.slot (i - 1, j + 1) = a + 1 ∨ ColumnWord.slot (i - 1, j + 1) = a := by
    simp only [ColumnWord.slot] at ha ⊢; omega
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  fin_cases k <;> simp [Brick.leftBrick, Brick.rightBrick, ha]
  · rcases hlow with e | e
    · rw [← e]
      exact (key _ i).2.1
    · rw [e]
      simp
  · rcases hl with e | e
    · rw [← e]
      exact (key _ i).2.2.1
    · rw [e]
      exact (key a i).1
  · rcases hl' with e | e <;> rw [e]
    · exact (key a i).2.2.2
    · exact (key a i).1

end ColumnRun

namespace ColumnWord

/-- Leaving out changes that do nothing keeps a word closed. -/
theorem IsClosedWord.filter {N : ℕ} {h : ℤ → ℤ} {w : List (ℤ × ℤ)} (hw : IsClosedWord N h w) :
    IsClosedWord N h (w.filter fun op => op.2 ≠ 0) := by
  have key : ∀ (w : List (ℤ × ℤ)) (g : ℤ → ℤ), IsWord N g w →
      IsWord N g (w.filter fun op => op.2 ≠ 0) ∧
        endState g (w.filter fun op => op.2 ≠ 0) = endState g w := by
    intro w
    induction w with
    | nil => exact fun g hg => ⟨hg, rfl⟩
    | cons op w ih =>
      intro g hg
      obtain ⟨hg1, hg2⟩ := hg
      obtain ⟨h1, h2⟩ := ih _ hg2
      by_cases hop : op.2 = 0
      · have hstep : step g op = g := by rw [← Prod.eta op, hop]; exact step_zero _
        rw [List.filter_cons_of_neg (by simp [hop]), endState_cons, hstep]
        rw [hstep] at h1 h2
        exact ⟨h1, h2⟩
      · rw [List.filter_cons_of_pos (by simp [hop])]
        exact ⟨⟨hg1, h1⟩, by rw [endState_cons, endState_cons, h2]⟩
  obtain ⟨h1, h2⟩ := key w h hw.1
  exact ⟨h1, h2.trans hw.2⟩

namespace BrickMoves

variable {N : ℕ} {h : ℤ → ℤ} {Q : (ℤ × ℤ →₀ ℤ) → Prop}

/-- All changes that do nothing may be left out. -/
theorem iff_filter (hQ : BrickMoves N Q) (hN : 0 < N) (hh : IsState N h)
    (hdiv : ∀ k, (N : ℤ) ∣ h k) :
    ∀ (v u : List (ℤ × ℤ)), IsClosedWord N h (u ++ v) →
      (Q (wordHeight (· % (N : ℤ)) h (u ++ v)) ↔
        Q (wordHeight (· % (N : ℤ)) h (u ++ v.filter fun op => op.2 ≠ 0)))
  | [], _, _ => Iff.rfl
  | (c, m) :: v, u, hw => by
    by_cases hm : m = 0
    · subst hm
      rw [List.filter_cons_of_neg (by simp)]
      have hw' : IsClosedWord N h (u ++ v) := by
        obtain ⟨hw1, hend⟩ := hw
        rw [isWord_append] at hw1
        obtain ⟨hu, -, hv⟩ := hw1
        rw [step_zero] at hv
        rw [endState_append, endState_cons, step_zero, ← endState_append] at hend
        exact ⟨isWord_append.2 ⟨hu, hv⟩, hend⟩
      exact (hQ.erase_zero hN hh hdiv hw' c).trans (iff_filter hQ hN hh hdiv v u hw')
    · rw [List.filter_cons_of_pos (by simp [hm])]
      have := iff_filter hQ hN hh hdiv v (u ++ [(c, m)]) (by simpa using hw)
      simpa using this

open PlaneWeb in
/-- A property of webs that depends on their events only and passes through the moves of brick
webs holds of every web of thickness at most `N` that is swept with a positive tilt. -/
theorem of_hasSweep {P : PlaneWeb → Prop} (hP : IsTraceInvariant P)
    (hQ : BrickMoves N fun H => P (Brick.web H)) {Γ : PlaneWeb} {ε : ℝ} {es : List SliceEvent}
    (hε : 0 < ε) (hsw : Γ.HasSweep ε es) (hgl : Γ.IsGl N) : P Γ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : Γ.numEdges = 0 := Nat.eq_zero_of_not_pos fun hpos => by
      have := hgl ⟨0, hpos⟩
      have := Γ.thickness_pos ⟨0, hpos⟩
      omega
    rw [eq_empty h0, ← Brick.web_zero]
    exact hQ.zero
  obtain ⟨a, ops, hrun⟩ := exists_columnRun_of_sliceChain (hsw.sliceChain hgl)
  set U : ℤ → ℤ := fun c => (N : ℤ) * max 0 (a - c) with hU
  obtain ⟨hw, hend, hendT, -, hall⟩ := hrun.exists_words
  have hdiv : ∀ k, (N : ℤ) ∣ U k := fun k => dvd_mul_right _ _
  have hst : IsState N U := by simpa [endState] using (hall 0).isState
  have hcl : IsClosedWord N U (upperWord U ops) := ⟨hw, hend⟩
  have hQU : P (Brick.web (wordHeight (· % (N : ℤ)) U (upperWord U ops))) := by
    have h' := (hQ.iff_filter hN hst hdiv (upperWord U ops) [] (by simpa using hcl)).2
    simp only [List.nil_append] at h'
    exact h' (hQ.of_isClosedWord hst hdiv (not_isState_step_sorted N a) hcl.filter
      fun op hop => by simpa using (List.mem_filter.1 hop).2)
  have hQT : P (Brick.web (wordHeight id 0 (trueWord 0 ops))) := by
    refine (hQ.congr_word hN hdiv hend hrun.isBounded_wordHeight fun q => ?_).1 hQU
    rw [wordHeight_apply (h := (0 : ℤ → ℤ)) (f := id) (fun _ => rfl) hendT, id, brickState,
      ← neg_sub]
    exact Int.dvd_neg.2 ((hall (slot q)).dvd q.1)
  obtain ⟨δ, hδ, hsmall⟩ := exists_hasSweep_wordHeight (f := id) (h := (0 : ℤ → ℤ))
    (w := trueWord 0 ops) (fun _ => rfl) hendT
  rw [hrun.wordEvents_trueWord] at hsmall
  exact (hP.iff_of_hasSweep_small hε hδ hsw hsmall).2 hQT

end BrickMoves

end ColumnWord

end GlFoam
