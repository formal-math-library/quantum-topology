/-
A column program for every sliced web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsShift

/-!
# The planner

A level is packed when its strands occupy consecutive boundaries of columns and, left of it, the
gaps are alternately `0` and `N`.  Every event of a sliced web leads from a packed level to a packed
level by a run of column changes that makes just this event: the strands hop left to make room for
a split or a cup, and close up again after a merge or a cap.  The upward height of a new region is
found in the gap that arrives there, after one step of the whole level to the left if that gap is
the wrong one.

## Main results

* `GlFoam.IsPacked.exists_run_step`: one event.
* `GlFoam.IsPacked.exists_run`: all events of a sliced web.
-/

namespace GlFoam

open Function

/-- The regular level `S` sits in the columns from `q` on, and left of it the gaps alternate
between `0` and `N`. -/
def IsPacked (N : ℕ) (U : ℤ → ℤ) (q : ℤ) (S : List ℤ) : Prop :=
  IsColumnState N U (placed q S) ∧ ∀ c, c + 2 ≤ q → U c = U (c + 2) + N

/-- The entries of a regular level differ from their neighbours by at most `N`. -/
theorem abs_sub_le_of_isChain {N : ℕ} {A B : List ℤ} {x y : ℤ}
    (h : List.IsChain (fun a b => a ≠ b ∧ |a - b| ≤ (N : ℤ)) (A ++ x :: y :: B)) :
    x ≠ y ∧ |x - y| ≤ N :=
  (List.isChain_cons_cons.1 h.right_of_append).1

/-- The first part of a regular level has different neighbours. -/
theorem isChain_ne_of_isChain {N : ℕ} {A B : List ℤ} {x : ℤ}
    (h : List.IsChain (fun a b => a ≠ b ∧ |a - b| ≤ (N : ℤ)) (A ++ x :: B)) :
    List.IsChain (· ≠ ·) (A ++ [x]) := by
  rw [show A ++ x :: B = A ++ [x] ++ B by simp] at h
  exact h.left_of_append.imp fun _ _ h' => h'.1

/-- The last part of a regular level keeps the last entry. -/
theorem getLast?_of_append_cons {A B : List ℤ} {x : ℤ}
    (h : (A ++ x :: B).getLast? = some 0) : (x :: B).getLast? = some 0 := by
  simpa [List.getLast?_append, List.getLast?_cons] using h

namespace ColumnRun

variable {N : ℕ} {U T : ℤ → ℤ}

/-- A column may change when its new upward height lies between its neighbours' ones, at most `N`
from both, and is congruent to the new true height, which differs from both by at most `N`. -/
theorem isColumnState_update (h : IsColumnState N U T) {b t u : ℤ}
    (h1 : U (b + 1) ≤ u) (h2 : u ≤ U (b + 1) + N) (h3 : u ≤ U (b - 1)) (h4 : U (b - 1) ≤ u + N)
    (h5 : (N : ℤ) ∣ u - t) (h6 : |T (b - 1) - t| ≤ N) (h7 : |t - T (b + 1)| ≤ N) :
    IsColumnState N (update U b u) (update T b t) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have := h.antitone c
    simp only [update_apply]
    split_ifs <;> first
      | assumption
      | omega
      | (subst c; assumption)
      | (obtain rfl : c = b - 1 := by omega
         assumption)
  · have := h.fall c
    simp only [update_apply]
    split_ifs <;> first
      | assumption
      | omega
      | (subst c; assumption)
      | (obtain rfl : c = b - 1 := by omega
         assumption)
  · simp only [update_apply]
    split_ifs with hc
    · exact h5
    · exact h.dvd c
  · have := h.jump c
    simp only [update_apply]
    split_ifs <;> first
      | assumption
      | omega
      | (subst c; assumption)
      | (obtain rfl : c = b - 1 := by omega
         assumption)

end ColumnRun

/-- A change of the entry of a level just after a first part. -/
theorem update_placed (q : ℤ) (A B : List ℤ) (x y : ℤ) :
    update (placed q (A ++ x :: B)) (q + A.length) y = placed q (A ++ y :: B) := by
  funext c
  rcases eq_or_ne c (q + A.length) with rfl | hc
  · rw [update_self, placed_append_cons]
  rw [update_of_ne hc]
  rcases lt_or_ge c (q + A.length) with h | h
  · rw [placed_append_left _ _ h, placed_append_left _ _ h]
  · rw [placed_append_right _ _ h, placed_append_right _ _ h, placed_cons_of_lt _ _ (by omega),
      placed_cons_of_lt _ _ (by omega)]

namespace IsPacked

variable {N : ℕ} {U : ℤ → ℤ} {q : ℤ} {S S' : List ℤ}

/-- The gap just left of a packed level is `0` or `N`, and the one before is the other. -/
theorem gap (h : IsPacked N U q S) (hh : S.head? = some 0) :
    (U (q - 1) - U q = 0 ∨ U (q - 1) - U q = N) ∧ U (q - 2) = U q + N := by
  obtain ⟨hs, hp⟩ := h
  refine ⟨?_, by simpa using hp (q - 2) (by omega)⟩
  have h0 : placed q S q = 0 := by
    cases S with
    | nil => simp at hh
    | cons a S => rw [placed_cons_self]; simpa using hh
  have h1 := hs.dvd (q - 1)
  have h2 := hs.dvd q
  rw [placed_of_lt _ (by omega), sub_zero] at h1
  rw [h0, sub_zero] at h2
  obtain ⟨k, hk⟩ := Int.dvd_sub h1 h2
  have ha := hs.antitone (q - 1)
  have hf := hs.fall (q - 1)
  simp only [sub_add_cancel] at ha hf
  rcases eq_or_lt_of_le (Int.natCast_nonneg N) with hN | hN
  · left; omega
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · exfalso; exact ha.not_gt (sub_neg.1 (hk.trans_lt (mul_neg_of_pos_of_neg hN hk0)))
  · left; simpa using hk
  · right
    obtain rfl : k = 1 := by
      by_contra hne
      nlinarith [show (2 : ℤ) ≤ k by omega]
    simpa using hk

/-- A packed level can step one column to the left; the gap in front of it becomes the other
one. -/
theorem exists_translate (h : IsPacked N U q S) (hS : IsSlice N S) :
    ∃ ops U', ColumnRun N U (placed q S) ops U' (placed (q - 1) S) [] ∧
      IsPacked N U' (q - 1) S ∧ U' (q - 1 - 1) - U' (q - 1) = N - (U (q - 1) - U q) ∧
      ∀ k : ℕ, k + 1 < S.length →
        U' (q - 1 + k) - U' (q - 1 + k + 1) = U (q + k) - U (q + k + 1) := by
  obtain ⟨hh, hl, -⟩ := hS
  obtain ⟨A, rfl⟩ : ∃ A, S = A ++ [0] := by
    obtain ⟨A, x, rfl⟩ : ∃ A x, S = A ++ [x] := by
      rcases List.eq_nil_or_concat S with rfl | ⟨A, x, rfl⟩
      · simp at hh
      · exact ⟨A, x, by simp⟩
    exact ⟨A, by simpa using hl⟩
  obtain ⟨ops, hrun⟩ := ColumnRun.exists_insert h.1 hh
  have hsame : placed (q - 1) (A ++ [0, 0]) = placed (q - 1) (A ++ [0]) := by
    funext c
    rcases lt_or_ge c (q - 1 + A.length) with hc | hc
    · rw [placed_append_left _ _ hc, placed_append_left _ _ hc]
    · rw [placed_append_right _ _ hc, placed_append_right _ _ hc]
      rcases eq_or_lt_of_le hc with h' | h'
      · subst h'
        rw [placed_cons_self, placed_cons_self]
      · rw [placed_eq_zero_of_getLast? (S := [0, 0]) rfl (by simp; omega),
          placed_eq_zero_of_getLast? (S := [0]) rfl (by simp; omega)]
  rw [hsame] at hrun
  have hU : ∀ c, c < q → shifted U q A.length (U (q - 1) - U q) c = U c := fun c hc =>
    if_neg (by omega)
  refine ⟨ops, _, hrun, ⟨hrun.isColumnState_right, fun c hc => ?_⟩, ?_, fun k hk => ?_⟩
  · rw [hU c (by omega), hU (c + 2) (by omega)]
    exact h.2 c (by omega)
  · have := (h.gap hh).2
    rw [hU _ (by omega), hU _ (by omega), show q - 1 - 1 = q - 2 by ring]
    omega
  · rw [List.length_append, List.length_singleton, add_lt_add_iff_right] at hk
    simp only [shifted]
    rw [show q - 1 + (k : ℤ) + 1 = q + k from eq_sub_iff_add_eq.1 (sub_add_eq_add_sub _ _ _), if_pos
        (show q ≤ q + (k : ℤ) ∧ _ by omega)]
    rcases k.eq_zero_or_pos with hk0 | hk0
    · simp [hk0]
      ring
    · rw [if_pos (by omega)]
      ring

/-- A packed level makes a split once the gap in front of it suits the new region. -/
theorem exists_split {A B : List ℤ} {L M R : ℤ} (h : IsPacked N U q (A ++ L :: R :: B))
    (hS : IsSlice N (A ++ L :: R :: B)) (hS' : IsSlice N (A ++ L :: M :: R :: B)) (hLR : L ≠ R)
    (hgap : U (q - 1) - U q =
      if (M - R) % N ≤ U (q + A.length) - U (q + A.length + 1) then 0 else (N : ℤ)) :
    ∃ ops U', ColumnRun N U (placed q (A ++ L :: R :: B)) ops U'
        (placed (q - 1) (A ++ L :: M :: R :: B)) [.split A.length M] ∧
      IsPacked N U' (q - 1) (A ++ L :: M :: R :: B) := by
  obtain ⟨hLM, hLMle⟩ := abs_sub_le_of_isChain hS'.2.2
  obtain ⟨hMR, hMRle⟩ := abs_sub_le_of_isChain (A := A ++ [L]) (B := B) (x := M) (y := R)
    (by simpa using hS'.2.2)
  obtain ⟨ops, hrun⟩ := ColumnRun.exists_insert h.1 hS.1
  set g := U (q - 1) - U q with hg
  set b := q + (A.length : ℤ) with hb
  set V := shifted U q A.length g with hV
  have hst := hrun.isColumnState_right
  have hVb1 : V (b - 1) = U b + g := by
    rcases A.length.eq_zero_or_pos with hn | hn
    · simp only [hV, shifted, hn] at hb ⊢
      rw [if_neg (by omega), hb, hg]
      simp
    · simp only [hV, shifted]
      rw [if_pos (by omega), sub_add_cancel]
  have hVb2 : V (b + 1) = U (b + 1) := if_neg (by omega)
  have hT1 : placed (q - 1) (A ++ L :: L :: R :: B) (b - 1) = L := by
    rw [show b - 1 = q - 1 + A.length by omega, placed_append_cons]
  have hT2 : placed (q - 1) (A ++ L :: L :: R :: B) b = L := by
    rw [show A ++ L :: L :: R :: B = (A ++ [L]) ++ L :: R :: B by simp,
      show b = q - 1 + ((A ++ [L]).length : ℤ) by simp; omega, placed_append_cons]
  have hT3 : placed (q - 1) (A ++ L :: L :: R :: B) (b + 1) = R := by
    rw [show A ++ L :: L :: R :: B = (A ++ [L, L]) ++ R :: B by simp,
      show b + 1 = q - 1 + ((A ++ [L, L]).length : ℤ) by simp; omega, placed_append_cons]
  have hc : ColumnChange N (placed (q - 1) (A ++ L :: L :: R :: B)) b M := by
    refine ⟨?_, Or.inl ⟨by rw [hT1, hT2], Or.inr (by rw [hT2]; exact hLM.symm)⟩⟩
    rwa [hT2, abs_sub_comm]
  have he : columnEvent (placed (q - 1) (A ++ L :: L :: R :: B)) b M =
      some (.split A.length M) := by
    rw [columnEvent, if_pos (by rw [hT1, hT2]), if_neg (by rw [hT3]; exact hMR),
      if_neg (by rw [hT2, hT3]; exact hLR)]
    rw [show b = q - 1 + A.length + 1 by omega,
      strandsLeft_placed (by cases A <;> simpa using hS.1) (isChain_ne_of_isChain hS'.2.2)]
  have hU1 := h.1.antitone b
  have hU2 := h.1.fall b
  have hT4 : placed q (A ++ L :: R :: B) (b + 1) = R := by
    rw [show A ++ L :: R :: B = (A ++ [L]) ++ R :: B by simp,
      show b + 1 = q + ((A ++ [L]).length : ℤ) by simp; omega, placed_append_cons]
  have hU3 := h.1.dvd (b + 1)
  rw [hT4] at hU3
  have hmod : (N : ℤ) ∣ U (b + 1) + (M - R) % N - M := by
    have h' : (N : ℤ) ∣ (M - R) - (M - R) % N := Int.dvd_self_sub_emod
    have := Int.dvd_sub hU3 h'
    rwa [show U (b + 1) + (M - R) % N - M = U (b + 1) - R - (M - R - (M - R) % N) by ring]
  have hm0 : 0 ≤ (M - R) % (N : ℤ) ∧ (M - R) % (N : ℤ) ≤ N := by
    rcases eq_or_ne (N : ℤ) 0 with hN | hN
    · rw [hN, abs_nonpos_iff] at hMRle
      exact absurd (sub_eq_zero.1 hMRle) hMR
    · exact ⟨Int.emod_nonneg _ hN, (Int.emod_lt_of_pos _ (by omega)).le⟩
  have hst' := ColumnRun.isColumnState_update hst (b := b) (t := M)
    (u := U (b + 1) + (M - R) % N) (by rw [hVb2]; omega) (by rw [hVb2]; omega)
    (by rw [hVb1, hgap]; split_ifs with hh <;> omega)
    (by rw [hVb1, hgap]; split_ifs with hh <;> omega) hmod
    (by rw [hT1]; exact hLMle) (by rw [hT3]; exact hMRle)
  have htot := hrun.trans (ColumnRun.single hst hc hst')
  have hupd : update (placed (q - 1) (A ++ L :: L :: R :: B)) b M =
      placed (q - 1) (A ++ L :: M :: R :: B) := by
    rw [show b = q - 1 + ((A ++ [L]).length : ℤ) by simp; omega,
      show A ++ L :: L :: R :: B = (A ++ [L]) ++ L :: R :: B by simp, update_placed,
      show A ++ [L] ++ M :: R :: B = A ++ L :: M :: R :: B by simp]
  rw [he, hupd] at htot
  refine ⟨_, _, by simpa using htot, htot.isColumnState_right, fun c hc' => ?_⟩
  rw [update_of_ne (by omega), update_of_ne (by omega), hV, shifted, shifted, if_neg (by omega),
    if_neg (by omega)]
  exact h.2 c (by omega)

/-- A packed level makes a cup. -/
theorem exists_cup {A B : List ℤ} {L M : ℤ} (h : IsPacked N U q (A ++ L :: B))
    (hS : IsSlice N (A ++ L :: B)) (hS' : IsSlice N (A ++ L :: M :: L :: B)) :
    ∃ ops U', ColumnRun N U (placed q (A ++ L :: B)) ops U'
        (placed (q - 2) (A ++ L :: M :: L :: B)) [.cup A.length M] ∧
      IsPacked N U' (q - 2) (A ++ L :: M :: L :: B) := by
  obtain ⟨hLM, hLMle⟩ := abs_sub_le_of_isChain hS'.2.2
  obtain ⟨hgap, hq2⟩ := h.gap hS.1
  obtain ⟨ops, hrun⟩ := ColumnRun.exists_insert h.1 hS.1
  set g := U (q - 1) - U q with hg
  set V := shifted U q A.length g with hV
  have hhead : (A ++ L :: L :: B).head? = some 0 := by cases A <;> simpa using hS.1
  obtain ⟨ops', hrun'⟩ := ColumnRun.exists_insert hrun.isColumnState_right hhead
  have hVq : V (q - 1 - 1) = U (q - 2) ∧ V (q - 1) = U (q - 1) :=
    ⟨by simp only [hV, shifted]; rw [if_neg (by omega), show q - 1 - 1 = q - 2 by ring],
      if_neg (by omega)⟩
  rw [hVq.1, hVq.2] at hrun'
  set g' := U (q - 2) - U (q - 1) with hg'
  set W := shifted V (q - 1) A.length g' with hW
  set b := q - 2 + A.length + 1 with hb
  have hst := hrun'.isColumnState_right
  rw [show q - 1 - 1 = q - 2 by ring] at hst hrun'
  have hWb1 : W (b - 1) = U (b + 1) + N := by
    rcases A.length.eq_zero_or_pos with hn | hn
    · simp only [hW, hV, shifted, hn] at hb ⊢
      rw [if_neg (by omega), if_neg (by omega), hb]
      ring_nf
      ring_nf at hq2
      exact hq2
    · simp only [hW, hV, shifted]
      rw [if_pos (by omega), sub_add_cancel, if_pos (by omega)]
      omega
  have hWb2 : W (b + 1) = U (b + 1) := by
    simp only [hW, hV, shifted]
    rw [if_neg (by omega), if_neg (by omega)]
  have hT1 : placed (q - 2) (A ++ L :: L :: L :: B) (b - 1) = L := by
    rw [show b - 1 = q - 2 + A.length by omega, placed_append_cons]
  have hT2 : placed (q - 2) (A ++ L :: L :: L :: B) b = L := by
    rw [show A ++ L :: L :: L :: B = (A ++ [L]) ++ L :: L :: B by simp,
      show b = q - 2 + ((A ++ [L]).length : ℤ) by simp; omega, placed_append_cons]
  have hT3 : placed (q - 2) (A ++ L :: L :: L :: B) (b + 1) = L := by
    rw [show A ++ L :: L :: L :: B = (A ++ [L, L]) ++ L :: B by simp,
      show b + 1 = q - 2 + ((A ++ [L, L]).length : ℤ) by simp; omega, placed_append_cons]
  have hc : ColumnChange N (placed (q - 2) (A ++ L :: L :: L :: B)) b M := by
    refine ⟨?_, Or.inl ⟨by rw [hT1, hT2], Or.inr (by rw [hT2]; exact hLM.symm)⟩⟩
    rwa [hT2, abs_sub_comm]
  have he : columnEvent (placed (q - 2) (A ++ L :: L :: L :: B)) b M =
      some (.cup A.length M) := by
    rw [columnEvent, if_pos (by rw [hT1, hT2]), if_neg (by rw [hT3]; exact hLM.symm),
      if_pos (by rw [hT2, hT3]), hb, strandsLeft_placed (by cases A <;> simpa using hS.1)
        (isChain_ne_of_isChain hS'.2.2)]
  have hU3 := h.1.dvd (b + 1)
  rw [show b + 1 = q + A.length by omega, placed_append_cons] at hU3
  have hmod : (N : ℤ) ∣ U (b + 1) + (M - L) % N - M := by
    have h' : (N : ℤ) ∣ (M - L) - (M - L) % N := Int.dvd_self_sub_emod
    have := Int.dvd_sub hU3 h'
    rw [show b + 1 = q + A.length by omega]
    rwa [show U (q + A.length) + (M - L) % N - M =
      U (q + A.length) - L - (M - L - (M - L) % N) by ring]
  have hm0 : 0 ≤ (M - L) % (N : ℤ) ∧ (M - L) % (N : ℤ) ≤ N := by
    rcases eq_or_ne (N : ℤ) 0 with hN | hN
    · rw [hN, abs_nonpos_iff] at hLMle
      exact absurd (sub_eq_zero.1 hLMle) hLM
    · exact ⟨Int.emod_nonneg _ hN, (Int.emod_lt_of_pos _ (by omega)).le⟩
  have hst' := ColumnRun.isColumnState_update hst (b := b) (t := M)
    (u := U (b + 1) + (M - L) % N) (by rw [hWb2]; omega) (by rw [hWb2]; omega)
    (by rw [hWb1]; omega) (by rw [hWb1]; omega) hmod
    (by rw [hT1]; exact hLMle) (by rw [hT3, abs_sub_comm]; exact hLMle)
  have htot := (hrun.trans hrun').trans (ColumnRun.single hst hc hst')
  have hupd : update (placed (q - 2) (A ++ L :: L :: L :: B)) b M =
      placed (q - 2) (A ++ L :: M :: L :: B) := by
    rw [show b = q - 2 + ((A ++ [L]).length : ℤ) by simp; omega,
      show A ++ L :: L :: L :: B = (A ++ [L]) ++ L :: L :: B by simp, update_placed,
      show A ++ [L] ++ M :: L :: B = A ++ L :: M :: L :: B by simp]
  rw [he, hupd] at htot
  refine ⟨_, _, by simpa using htot, htot.isColumnState_right, fun c hc' => ?_⟩
  rw [update_of_ne (by omega), update_of_ne (by omega)]
  simp only [hW, hV, shifted]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact h.2 c (by omega)

/-- A packed level makes a merge or a cap: the middle region takes the height to its right. -/
theorem exists_end_region {A B : List ℤ} {L M R : ℤ} (h : IsPacked N U q (A ++ L :: M :: R :: B))
    (hS : IsSlice N (A ++ L :: M :: R :: B)) (hLR : |L - R| ≤ N) :
    ∃ ops U', ColumnRun N U (placed q (A ++ L :: M :: R :: B)) ops U'
        (placed q (A ++ L :: R :: B)) [if L = R then .cap A.length else .merge A.length] ∧
      IsPacked N U' q (A ++ L :: R :: B) := by
  obtain ⟨hLM, -⟩ := abs_sub_le_of_isChain hS.2.2
  obtain ⟨hMR, hMRle⟩ := abs_sub_le_of_isChain (A := A ++ [L]) (B := B) (x := M) (y := R)
    (by simpa using hS.2.2)
  set T := placed q (A ++ L :: M :: R :: B) with hT
  set b := q + A.length + 1 with hb
  have hT1 : T (b - 1) = L := by rw [hT, hb, add_sub_cancel_right, placed_append_cons]
  have hT2 : T b = M := by
    rw [hT, show A ++ L :: M :: R :: B = (A ++ [L]) ++ M :: R :: B by simp,
      show b = q + ((A ++ [L]).length : ℤ) by simp; omega, placed_append_cons]
  have hT3 : T (b + 1) = R := by
    rw [hT, show A ++ L :: M :: R :: B = (A ++ [L, M]) ++ R :: B by simp,
      show b + 1 = q + ((A ++ [L, M]).length : ℤ) by simp; omega, placed_append_cons]
  have hc : ColumnChange N T b R :=
    ⟨by rw [hT2, abs_sub_comm]; exact hMRle,
      Or.inr ⟨by rw [hT1, hT2]; exact hLM, by rw [hT2, hT3]; exact hMR, hT3.symm⟩⟩
  have he : columnEvent T b R =
      some (if L = R then .cap A.length else .merge A.length) := by
    have hs : strandsLeft T b = A.length := by
      rw [hT, hb, strandsLeft_placed hS.1 (isChain_ne_of_isChain hS.2.2)]
    rw [columnEvent, if_neg (by rw [hT1, hT2]; exact hLM), hT1, hT3, hs]
    split_ifs <;> rfl
  have hst := h.1
  have ha := hst.antitone b
  have hf := hst.fall b
  have ha' := hst.antitone (b - 1)
  have hf' := hst.fall (b - 1)
  simp only [sub_add_cancel] at ha' hf'
  have hd := hst.dvd (b + 1)
  rw [← hT, hT3] at hd
  have hst' := ColumnRun.isColumnState_update hst (b := b) (t := R)
    (u := if U (b - 1) ≤ U (b + 1) + N then U (b + 1) else U (b + 1) + N)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
    (by
      split_ifs
      · exact hd
      · rw [show U (b + 1) + N - R = U (b + 1) - R + N from add_sub_right_comm _ _ _]
        exact Int.dvd_add hd (dvd_refl _))
    (by rw [← hT, hT1]; exact hLR) (by rw [← hT, hT3]; simp)
  have hone := ColumnRun.single hst hc hst'
  have hupd : update T b R = placed q (A ++ L :: R :: R :: B) := by
    rw [hT, show b = q + ((A ++ [L]).length : ℤ) by simp; omega,
      show A ++ L :: M :: R :: B = (A ++ [L]) ++ M :: R :: B by simp, update_placed,
      show A ++ [L] ++ R :: R :: B = A ++ L :: R :: R :: B by simp]
  rw [← hT, he, hupd] at hone
  obtain ⟨ops, U', hdel, hsame⟩ := ColumnRun.exists_delete (A := A ++ [L]) (L := R) (B := B)
    (by simpa using hone.isColumnState_right)
    (getLast?_of_append_cons (A := A ++ [L, M]) (by simpa using hS.2.1))
  have htot := hone.trans (ops' := ops) (U'' := U') (T'' := placed q (A ++ L :: R :: B))
    (es' := []) (by simpa using hdel)
  refine ⟨_, U', by simpa using htot, htot.isColumnState_right, fun c hc' => ?_⟩
  rw [hsame c (by simp; omega), hsame (c + 2) (by simp; omega), update_of_ne (by omega),
    update_of_ne (by omega)]
  exact h.2 c (by omega)

/-- Every event of a sliced web is made by a run from a packed level to a packed level. -/
theorem exists_run_step {e : SliceEvent} (h : IsPacked N U q S) (hS : IsSlice N S)
    (he : SliceStep S e S') (hS' : IsSlice N S') :
    ∃ ops U' q', ColumnRun N U (placed q S) ops U' (placed q' S') [e] ∧
      IsPacked N U' q' S' := by
  cases he with
  | merge A B L M R hLR =>
    obtain ⟨ops, U', hrun, hp⟩ := h.exists_end_region hS (abs_sub_le_of_isChain hS'.2.2).2
    rw [if_neg hLR] at hrun
    exact ⟨ops, U', q, hrun, hp⟩
  | cap A B L M =>
    obtain ⟨ops, U', hrun, hp⟩ := h.exists_end_region hS (by simp)
    rw [if_pos rfl] at hrun
    obtain ⟨ops', U'', hrun', hsame⟩ := ColumnRun.exists_delete hp.1
      (getLast?_of_append_cons hS'.2.1)
    have htot := hrun.trans hrun'
    refine ⟨_, U'', q, by simpa using htot, htot.isColumnState_right, fun c hc => ?_⟩
    rw [hsame c (by omega), hsame (c + 2) (by omega)]
    exact hp.2 c hc
  | split A B L M R hLR =>
    by_cases hgap : U (q - 1) - U q =
        if (M - R) % N ≤ U (q + A.length) - U (q + A.length + 1) then 0 else (N : ℤ)
    · obtain ⟨ops, U', hrun, hp⟩ := h.exists_split hS hS' hLR hgap
      exact ⟨ops, U', _, hrun, hp⟩
    obtain ⟨ops, U', hrun, hp, hflip, hdrop⟩ := h.exists_translate hS
    have hgap' : U' (q - 1 - 1) - U' (q - 1) =
        if (M - R) % N ≤ U' (q - 1 + A.length) - U' (q - 1 + A.length + 1) then 0 else (N : ℤ) := by
      rw [hflip, hdrop A.length (by simp)]
      rcases (h.gap hS.1).1 with hz | hz <;> rw [hz] at hgap ⊢ <;> split_ifs at hgap ⊢ <;> omega
    obtain ⟨ops', U'', hrun', hp'⟩ := hp.exists_split hS hS' hLR hgap'
    exact ⟨_, U'', _, by simpa using hrun.trans hrun', hp'⟩
  | cup A B L M =>
    obtain ⟨ops, U', hrun, hp⟩ := h.exists_cup hS hS'
    exact ⟨ops, U', _, hrun, hp⟩

/-- Every sliced web is made by a run from a packed level. -/
theorem exists_run {es : List SliceEvent} (hc : SliceChain N S es S') (h : IsPacked N U q S) :
    ∃ ops U' q', ColumnRun N U (placed q S) ops U' (placed q' S') es ∧ IsPacked N U' q' S' := by
  induction hc generalizing U q with
  | nil S => exact ⟨[], U, q, .nil h.1, h⟩
  | cons hS he hS' _ ih =>
    obtain ⟨ops, U', q', hrun, hp⟩ := h.exists_run_step hS he hS'
    obtain ⟨ops', U'', q'', hrun', hp'⟩ := ih hp
    exact ⟨ops ++ ops', U'', q'', by simpa using hrun.trans hrun', hp'⟩

end IsPacked

end GlFoam
