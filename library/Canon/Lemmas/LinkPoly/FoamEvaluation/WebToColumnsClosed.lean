/-
Column programs of closed sliced webs, between sorted states.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsPlan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.LeastGreatest

/-!
# Programs of closed webs

The planner starts with gaps that alternate forever to the left.  A run only sees the gaps between
the columns it changes, so outside a window the gaps may be made all `N` on the left and all `0`
on the right.  With all true heights zero neighbouring gaps can be exchanged without an event, so
the window can be sorted at both ends of the run.

## Main results

* `GlFoam.ColumnRun.exists_sort`: with true heights zero the gaps in a window can be sorted.
* `GlFoam.exists_columnRun_of_sliceChain`: every closed sliced web is made by a run from a sorted
  state to itself.
-/

namespace GlFoam

open Function

variable {N : ℕ}

namespace IsColumnState

variable {U : ℤ → ℤ}

/-- Without strands every gap is `0` or `N`. -/
theorem gap_eq (h : IsColumnState N U 0) (c : ℤ) : U c - U (c + 1) = 0 ∨ U c - U (c + 1) = N := by
  obtain ⟨k, hk⟩ : (N : ℤ) ∣ U c - U (c + 1) := by
    simpa using Int.dvd_sub (h.dvd c) (h.dvd (c + 1))
  have ha := h.antitone c
  have hf := h.fall c
  rcases eq_or_lt_of_le (Int.natCast_nonneg N) with hN | hN
  · left; omega
  rcases lt_trichotomy k 0 with hk0 | rfl | hk0
  · exfalso; nlinarith
  · left; simpa using hk
  · right
    obtain rfl : k = 1 := by
      by_contra hne
      nlinarith [show (2 : ℤ) ≤ k by omega]
    simpa using hk

end IsColumnState

namespace ColumnRun

variable {U T U' T' : ℤ → ℤ} {ops : List (ℤ × ℤ × ℤ)} {es : List SliceEvent}

/-- A run uses only the upward heights next to the columns it changes. -/
theorem exists_transport (h : ColumnRun N U T ops U' T' es) {A B : ℤ}
    (hops : ∀ o ∈ ops, A ≤ o.1 ∧ o.1 ≤ B) :
    ∀ {V : ℤ → ℤ}, IsColumnState N V T → (∀ c, A - 1 ≤ c → c ≤ B + 1 → V c = U c) →
      ∃ V', ColumnRun N V T ops V' T' es ∧ (∀ c, A - 1 ≤ c → c ≤ B + 1 → V' c = U' c) ∧
        ∀ c, c < A ∨ B < c → V' c = V c := by
  induction h with
  | nil _ => exact fun {V} hV heq => ⟨V, .nil hV, heq, fun _ _ => rfl⟩
  | @cons U T U' T' b t u ops es hst hc hrun ih =>
    intro V hV heq
    obtain ⟨hb1, hb2⟩ := hops _ List.mem_cons_self
    have hr := hrun.isColumnState_right
    have hnext : IsColumnState N (update U b u) (update T b t) := by
      cases hrun with
      | nil h' => exact h'
      | cons h' _ _ => exact h'
    have h1 : update U b u (b - 1) = V (b - 1) := by
      rw [update_of_ne (by omega), heq _ (by omega) (by omega)]
    have h2 : update U b u (b + 1) = V (b + 1) := by
      rw [update_of_ne (by omega), heq _ (by omega) (by omega)]
    have ha := hnext.antitone (b - 1)
    have hf := hnext.fall (b - 1)
    have ha' := hnext.antitone b
    have hf' := hnext.fall b
    have hd := hnext.dvd b
    have hj := hnext.jump (b - 1)
    have hj' := hnext.jump b
    simp only [sub_add_cancel, update_self, h1, h2] at ha hf ha' hf' hd hj hj'
    rw [update_of_ne (by omega)] at hj hj'
    have hV' := isColumnState_update hV ha' hf' ha hf hd hj hj'
    obtain ⟨V', hrun', heq', hout⟩ := ih (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hV'
      (fun c hc1 hc2 => by
        simp only [update_apply]
        split_ifs
        · rfl
        · exact heq c hc1 hc2)
    exact ⟨V', .cons hV hc hrun', heq', fun c hc' => by
      rw [hout c hc', update_of_ne (by omega)]⟩

/-- Without strands the gaps can be sorted, those equal to `N` to the left, by hops that can be
undone by hops. -/
theorem exists_sort {A B : ℤ} (hA : A ≤ B) :
    ∀ {U : ℤ → ℤ}, IsColumnState N U 0 → (∀ c, B ≤ c → U c = 0) →
      (∀ c, c < A → U c = U (c + 1) + N) →
        ∃ a ops ops', ColumnRun N U 0 ops (fun c => (N : ℤ) * max 0 (a - c)) 0 [] ∧
          ColumnRun N (fun c => (N : ℤ) * max 0 (a - c)) 0 ops' U 0 [] ∧
          U A ≤ N * max 0 (a - A) ∧ (N : ℤ) * max 0 (a - A) ≤ U A := by
  intro U hU hB hAc
  induction hm : (∑ c ∈ Finset.Icc A B, U c).toNat using Nat.strong_induction_on generalizing U with
  | _ m ih =>
  have hnn : ∀ c, 0 ≤ U c := fun c => by
    rcases le_or_gt B c with hc | hc
    · exact (hB c hc).ge
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = B - n := ⟨(B - c).toNat, by omega⟩
    clear hc
    induction n with
    | zero => simp [hB B le_rfl]
    | succ n ihn =>
      have := hU.antitone (B - (n + 1 : ℕ))
      rw [show B - ((n + 1 : ℕ) : ℤ) + 1 = B - n by push_cast; ring] at this
      omega
  by_cases hdis : ∃ b, U (b - 1) = U b ∧ U b ≠ U (b + 1)
  · obtain ⟨b, hb1, hb2⟩ := hdis
    have hN : (N : ℤ) ≠ 0 := by
      intro hN
      have := hU.antitone b
      have := hU.fall b
      omega
    have hgap : U b - U (b + 1) = N := (hU.gap_eq b).resolve_left (by omega)
    have hbA : A < b := by
      by_contra hcon
      have := hAc (b - 1) (by omega)
      rw [sub_add_cancel] at this
      omega
    have hbB : b < B := by
      by_contra hcon
      rw [hB b (by omega), hB (b + 1) (by omega)] at hb2
      exact hb2 rfl
    have hhop := hop hU (b := b) rfl
    rw [hb1, sub_self, add_zero] at hhop
    have hT0 : update (0 : ℤ → ℤ) b ((0 : ℤ → ℤ) (b + 1)) = 0 := update_eq_self b (0 : ℤ → ℤ)
    rw [hT0] at hhop
    have hlt : (∑ c ∈ Finset.Icc A B, update U b (U (b + 1)) c).toNat < m := by
      have hmem : b ∈ Finset.Icc A B := Finset.mem_Icc.2 ⟨hbA.le, hbB.le⟩
      have h1 : ∑ c ∈ Finset.Icc A B, update U b (U (b + 1)) c <
          ∑ c ∈ Finset.Icc A B, U c := by
        refine Finset.sum_lt_sum (fun c _ => ?_) ⟨b, hmem, ?_⟩
        · simp only [update_apply]
          split_ifs with hcb
          · subst hcb
            have := hU.antitone c
            omega
          · exact le_rfl
        · rw [update_self]
          omega
      have h0 : 0 ≤ ∑ c ∈ Finset.Icc A B, update U b (U (b + 1)) c :=
        Finset.sum_nonneg fun c _ => by
          simp only [update_apply]
          split_ifs <;> exact hnn _
      omega
    obtain ⟨a, ops, ops', h1, h2, h3, h4⟩ := ih _ hlt hhop.isColumnState_right
      (fun c hc => by rw [update_of_ne (by omega), hB c hc])
      (fun c hc => by rw [update_of_ne (by omega), update_of_ne (by omega), hAc c hc]) rfl
    rw [update_of_ne (by omega)] at h3 h4
    have hback := hop hhop.isColumnState_right (b := b) rfl
    rw [update_self, update_of_ne (show b + 1 ≠ b by omega),
      update_of_ne (show b - 1 ≠ b by omega), update_idem, hT0, hb1,
      show U (b + 1) + (U b - U (b + 1)) = U b by ring, update_eq_self] at hback
    have htot := hhop.trans h1
    have htot' := h2.trans hback
    exact ⟨a, _, _, by simpa using htot, by simpa using htot', h3, h4⟩
  push Not at hdis
  obtain ⟨a, ha, hle⟩ := Int.exists_least_of_bdd (P := fun c => A ≤ c ∧ U c = 0)
    ⟨A, fun _ h => h.1⟩ ⟨B, hA, hB B le_rfl⟩
  have hright : ∀ c, a ≤ c → U c = 0 := fun c hc => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = a + n := ⟨(c - a).toNat, by omega⟩
    clear hc
    induction n with
    | zero => simpa using ha.2
    | succ n ihn =>
      have := hU.antitone (a + n)
      rw [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
      have := hnn (a + n + 1)
      omega
  have hleft : ∀ n : ℕ, U (a - n) = N * n := by
    have hstep : ∀ n : ℕ, U (a - n - 1) - U (a - n) = N := by
      intro n
      induction n with
      | zero =>
        rcases lt_or_ge (a - 1) A with h | h
        · have := hAc (a - 1) h
          rw [sub_add_cancel] at this
          simp; omega
        rcases hU.gap_eq (a - 1) with h' | h' <;> rw [sub_add_cancel] at h'
        · have := hle (a - 1) ⟨h, by rw [ha.2] at h'; omega⟩
          omega
        · simpa using h'
      | succ n ihn =>
        rw [show a - ((n + 1 : ℕ) : ℤ) = a - n - 1 by push_cast; ring]
        rcases eq_or_ne (N : ℤ) 0 with hN | hN
        · rcases hU.gap_eq (a - n - 1 - 1) with h' | h' <;> rw [sub_add_cancel] at h' <;> omega
        rcases hU.gap_eq (a - n - 1 - 1) with h' | h' <;> rw [sub_add_cancel] at h'
        · have := hdis (a - n - 1) (by omega)
          rw [sub_add_cancel] at this
          omega
        · exact h'
    intro n
    induction n with
    | zero => simp [ha.2]
    | succ n ihn =>
      rw [show a - ((n + 1 : ℕ) : ℤ) = a - n - 1 by push_cast; ring]
      have := hstep n
      push_cast
      linarith
  have hU' : U = fun c => (N : ℤ) * max 0 (a - c) := by
    funext c
    rcases le_or_gt a c with hc | hc
    · rw [hright c hc, max_eq_left (by omega), mul_zero]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, c = a - n := ⟨(a - c).toNat, by omega⟩
      rw [hleft, max_eq_right (by omega), sub_sub_cancel]
  subst hU'
  exact ⟨a, [], [], .nil hU, .nil hU, le_rfl, le_rfl⟩

end ColumnRun

/-- Every closed sliced web is made by a run from a sorted state without strands to itself. -/
theorem exists_columnRun_of_sliceChain {es : List SliceEvent} (h : SliceChain N [0] es [0]) :
    ∃ (a : ℤ) (ops : List (ℤ × ℤ × ℤ)), ColumnRun N (fun c => (N : ℤ) * max 0 (a - c)) 0 ops
      (fun c => (N : ℤ) * max 0 (a - c)) 0 es := by
  have hplaced : ∀ q, placed q [0] = 0 := fun q => by
    funext c
    rcases lt_trichotomy c q with hc | rfl | hc
    · exact placed_of_lt _ hc
    · exact placed_cons_self _ _ _
    · exact placed_eq_zero_of_getLast? rfl (by simp; omega)
  set U₀ : ℤ → ℤ := fun c => N * max 0 ((1 - c) / 2) with hU₀
  have hU₀st : IsColumnState N U₀ 0 := by
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => by simp⟩
    · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by omega)) (Int.natCast_nonneg N)
    · have : (N : ℤ) * max 0 ((1 - c) / 2) ≤ N * (max 0 ((1 - (c + 1)) / 2) + 1) :=
        mul_le_mul_of_nonneg_left (max_le (by omega) (by omega)) (Int.natCast_nonneg N)
      simpa [hU₀, mul_add] using this
    · simp [hU₀]
  have hp : IsPacked N U₀ 0 [0] := by
    refine ⟨(hplaced 0).symm ▸ hU₀st, fun c hc => ?_⟩
    simp only [hU₀]
    rw [max_eq_right (by omega), max_eq_right (by omega),
      show (1 - c) / 2 = (1 - (c + 2)) / 2 + 1 by omega, mul_add, mul_one]
  obtain ⟨ops, U₁, q, hrun, -⟩ := hp.exists_run h
  rw [hplaced, hplaced] at hrun
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ o ∈ ops, -L ≤ o.1 ∧ o.1 ≤ L := by
    clear hrun
    induction ops with
    | nil => exact ⟨0, by simp⟩
    | cons o ops ih =>
      obtain ⟨L, hL⟩ := ih
      refine ⟨max L |o.1|, fun x hx => ?_⟩
      have := neg_abs_le o.1
      have := le_abs_self o.1
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hL x hx
        omega
  set A : ℤ := -(max L 0) - 2 with hAdef
  set B : ℤ := max L 0 + 2 with hBdef
  set V₀ : ℤ → ℤ := fun c => if c < A then U₀ A + N * (A - c) else if B < c then 0 else U₀ c
    with hV₀
  have hU₀B : U₀ B = 0 := by
    simp only [hU₀]
    rw [max_eq_left (by omega), mul_zero]
  have hV₀B : ∀ c, B ≤ c → V₀ c = 0 := fun c hc => by
    simp only [hV₀]
    rw [if_neg (by omega)]
    split_ifs
    · rfl
    · rw [show c = B by omega, hU₀B]
  have hV₀A : ∀ c, c < A → V₀ c = V₀ (c + 1) + N := fun c hc => by
    simp only [hV₀]
    rw [if_pos hc]
    split_ifs with h1
    · ring
    · omega
    · rw [show A = c + 1 by omega]
      ring
  have hV₀mid : ∀ c, A ≤ c → c ≤ B → V₀ c = U₀ c := fun c h1 h2 => by
    simp only [hV₀]
    rw [if_neg (by omega), if_neg (by omega)]
  have hV₀st : IsColumnState N V₀ 0 := by
    have key : ∀ c, V₀ (c + 1) ≤ V₀ c ∧ V₀ c ≤ V₀ (c + 1) + N := fun c => by
      rcases lt_or_ge c A with hA | hA
      · rw [hV₀A c hA]
        omega
      rcases le_or_gt B c with hB | hB
      · rw [hV₀B c hB, hV₀B (c + 1) (by omega)]
        omega
      · rw [hV₀mid c hA hB.le, hV₀mid (c + 1) (by omega) (by omega)]
        exact ⟨hU₀st.antitone c, hU₀st.fall c⟩
    refine ⟨fun c => (key c).1, fun c => (key c).2, fun c => ?_, fun c => by simp⟩
    simp only [hV₀, Pi.zero_apply, sub_zero]
    split_ifs
    · exact Int.dvd_add (by simpa using hU₀st.dvd A) (dvd_mul_right _ _)
    · exact dvd_zero _
    · simpa using hU₀st.dvd c
  obtain ⟨V₁, hrun', -, hout⟩ := hrun.exists_transport (A := A + 1) (B := B - 1)
    (fun o ho => by have := hL o ho; omega) hV₀st
    (fun c h1 h2 => by simp only [hV₀]; rw [if_neg (by omega), if_neg (by omega)])
  obtain ⟨a, ops₀, ops₀', -, hstart, ha1, ha2⟩ :=
    ColumnRun.exists_sort (show A ≤ B by omega) hV₀st hV₀B hV₀A
  obtain ⟨a', ops₁, -, hend, -, ha1', ha2'⟩ := ColumnRun.exists_sort (show A ≤ B by omega)
    hrun'.isColumnState_right (fun c hc => by rw [hout c (by omega), hV₀B c hc])
    (fun c hc => by rw [hout c (by omega), hout (c + 1) (by omega), hV₀A c hc])
  have hsame : (fun c => (N : ℤ) * max 0 (a' - c)) = fun c => (N : ℤ) * max 0 (a - c) := by
    rcases eq_or_ne (N : ℤ) 0 with hN | hN
    · simp [hN]
    have h1 : (N : ℤ) * max 0 (a' - A) = N * max 0 (a - A) := by
      rw [hout A (by omega)] at ha1' ha2'
      exact (le_antisymm ha2' ha1').trans (le_antisymm ha1 ha2)
    have h2 : V₀ A ≠ 0 := by
      simp only [hV₀, lt_self_iff_false, if_false]
      rw [if_neg (by omega), hU₀]
      exact mul_ne_zero hN (by omega)
    have h3 := mul_left_cancel₀ hN h1
    have h4 : max 0 (a - A) ≠ 0 := fun h => h2 (by rw [le_antisymm ha1 ha2, h, mul_zero])
    rw [show a' = a by omega]
  exact ⟨a, _, by simpa [hsame] using (hstart.trans hrun').trans hend⟩

end GlFoam
