/-
Scalars on the edges of a subcube that commute on the squares at the last turned coordinate.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gauging a subcube along the last turned coordinate

Call the coordinate `c` of a state `s` turned when it differs from `o c`.  Let a set `P` of states
be closed under turning back the last turned coordinate, let scalars `q s c` on the edges be
nonzero where `c` is the last turned coordinate of the other end, and let every square at such a
coordinate commute.  Then all scalars between states of `P` are nonzero and are quotients of one
function of the states.  Nothing is asked of the squares that avoid the last turned coordinate.

## Main result

* `FloerLinks.GrigsbyNi.exists_potential_of_lastTurned`.
-/

open Finset Function

namespace FloerLinks.GrigsbyNi

variable {L : ℕ} {K : Type*} [Field K]

/-- The scalar from the state with `c` turned back up to the state, inverted for an edge that
comes down. -/
def turnScalar (q : (Fin L → Bool) → Fin L → K) (s : Fin L → Bool) (c : Fin L) : K :=
  if s c then q (update s c false) c else (q s c)⁻¹

/-- The scalar does not vanish exactly when the edge has a scalar that does not. -/
theorem turnScalar_ne_zero {q : (Fin L → Bool) → Fin L → K} {s : Fin L → Bool} {c : Fin L} :
    turnScalar q s c ≠ 0 ↔ q (update s c false) c ≠ 0 := by
  unfold turnScalar
  cases h : s c
  · rw [show update s c false = s from h ▸ update_eq_self c s]
    simp
  · simp

/-- A commuting square, seen from the corner with both coordinates turned. -/
theorem turnScalar_comm {q : (Fin L → Bool) → Fin L → K} {o s : Fin L → Bool} {c d : Fin L}
    (hcd : c ≠ d) (hc : s c = !o c) (hd : s d = !o d)
    (hsq : q (update (update s c false) d false) c *
        q (update (update (update s c false) d false) c true) d =
      q (update (update s c false) d false) d *
        q (update (update (update s c false) d false) d true) c)
    (h1 : turnScalar q s c ≠ 0) (h2 : turnScalar q (update s c (o c)) d ≠ 0)
    (h3 : turnScalar q (update s d (o d)) c ≠ 0) :
    turnScalar q s d ≠ 0 ∧ turnScalar q s c * turnScalar q (update s c (o c)) d =
      turnScalar q s d * turnScalar q (update s d (o d)) c := by
  set p1 := q (update (update s c false) d false) c with hp1
  set p2 := q (update (update (update s c false) d false) c true) d with hp2
  set p3 := q (update (update s c false) d false) d with hp3
  set p4 := q (update (update (update s c false) d false) d true) c with hp4
  have hcv : update s c (s c) = s := update_eq_self c s
  have hdv : update s d (s d) = s := update_eq_self d s
  have g1 : ∀ x, update (update s c x) d (s d) = update s c x := fun x => by
    rw [update_comm hcd, hdv]
  have g2 : ∀ x, update (update s d x) c (s c) = update s d x := fun x => by
    rw [update_comm hcd.symm, hcv]
  have e2 : p2 = q (update (update s c true) d false) d := by
    rw [hp2, update_comm hcd, update_idem, update_comm hcd.symm]
  have e4 : p4 = q (update (update s c false) d true) c := by rw [hp4, update_idem]
  have e1 : p1 = q (update (update s d false) c false) c := by rw [hp1, update_comm hcd]
  have e4' : p4 = q (update (update s d true) c false) c := by rw [e4, update_comm hcd]
  rcases Bool.eq_false_or_eq_true (o c) with hoc | hoc <;>
    rcases Bool.eq_false_or_eq_true (o d) with hod | hod <;>
    rw [hoc] at hc <;> rw [hod] at hd <;> simp only [Bool.not_true, Bool.not_false] at hc hd <;>
    rw [hc] at hcv g2 <;> rw [hd] at hdv g1
  · -- both turned bits are false
    have f : turnScalar q s c = p1⁻¹ ∧ turnScalar q (update s c (o c)) d = p2⁻¹ ∧
        turnScalar q s d = p3⁻¹ ∧ turnScalar q (update s d (o d)) c = p4⁻¹ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [turnScalar, hc, hd, hoc, hod, hp1, hp3, e2, e4, hcv, hdv, update_of_ne hcd,
          update_of_ne hcd.symm, g1]
    obtain ⟨f1, f2, f3, f4⟩ := f
    rw [f1] at h1; rw [f2] at h2; rw [f4] at h3
    rw [f1, f2, f3, f4]
    simp only [ne_eq, inv_eq_zero] at h1 h2 h3 ⊢
    refine ⟨fun h => mul_ne_zero h1 h2 (by rw [hsq, h, zero_mul]), ?_⟩
    rw [← mul_inv, ← mul_inv, hsq]
  · have f : turnScalar q s c = p4⁻¹ ∧ turnScalar q (update s c (o c)) d = p2 ∧
        turnScalar q s d = p3 ∧ turnScalar q (update s d (o d)) c = p1⁻¹ := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [turnScalar, hc, hd, hoc, hod, hp1, hp3, e2, e4, hcv, hdv, update_of_ne hcd,
          update_of_ne hcd.symm]
    obtain ⟨f1, f2, f3, f4⟩ := f
    rw [f1] at h1; rw [f2] at h2; rw [f4] at h3
    rw [f1, f2, f3, f4]
    simp only [ne_eq, inv_eq_zero] at h1 h2 h3 ⊢
    refine ⟨fun h => mul_ne_zero h3 h2 (by rw [hsq, h, zero_mul]), ?_⟩
    field_simp
    linear_combination hsq
  · have f : turnScalar q s c = p1 ∧ turnScalar q (update s c (o c)) d = p3⁻¹ ∧
        turnScalar q s d = p2⁻¹ ∧ turnScalar q (update s d (o d)) c = p4 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [turnScalar, hc, hd, hoc, hod, hp3, e1, e2, e4', hcv, hdv, update_of_ne hcd,
          update_of_ne hcd.symm, g1]
    obtain ⟨f1, f2, f3, f4⟩ := f
    rw [f1] at h1; rw [f2] at h2; rw [f4] at h3
    rw [f1, f2, f3, f4]
    simp only [ne_eq, inv_eq_zero] at h1 h2 h3 ⊢
    refine ⟨fun h => mul_ne_zero h2 h3 (by rw [← hsq, h, mul_zero]), ?_⟩
    have h4 : p2 ≠ 0 := fun h => mul_ne_zero h2 h3 (by rw [← hsq, h, mul_zero])
    field_simp
    linear_combination hsq
  · have f : turnScalar q s c = p4 ∧ turnScalar q (update s c (o c)) d = p3 ∧
        turnScalar q s d = p2 ∧ turnScalar q (update s d (o d)) c = p1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [turnScalar, hc, hd, hoc, hod, hp3, e1, e2, e4', hcv, hdv, update_of_ne hcd,
          update_of_ne hcd.symm]
    obtain ⟨f1, f2, f3, f4⟩ := f
    rw [f1] at h1; rw [f2] at h2; rw [f4] at h3
    rw [f1, f2, f3, f4]
    refine ⟨fun h => mul_ne_zero h2 h1 (by rw [← hsq, h, mul_zero]), ?_⟩
    linear_combination -hsq

/-- **A potential for the scalars**, from the squares at the last turned coordinate. -/
theorem exists_potential_of_lastTurned (o : Fin L → Bool) (P : (Fin L → Bool) → Prop)
    (q : (Fin L → Bool) → Fin L → K)
    (hlast : ∀ s c, P s → s c = !o c → (∀ j, c < j → s j = o j) →
      P (update s c (o c)) ∧ q (update s c false) c ≠ 0)
    (hsq : ∀ s c d, d < c → s c = !o c → s d = !o d → (∀ j, c < j → s j = o j) → P s →
      P (update s d (o d)) → P (update s c (o c)) → P (update (update s c (o c)) d (o d)) →
      q (update (update s c false) d false) c *
          q (update (update (update s c false) d false) c true) d =
        q (update (update s c false) d false) d *
          q (update (update (update s c false) d false) d true) c) :
    ∃ r : (Fin L → Bool) → K, (∀ s, r s ≠ 0) ∧ ∀ s c, s c = false → P s →
      P (update s c true) → q s c ≠ 0 ∧ r (update s c true) = q s c * r s := by
  classical
  let turned : (Fin L → Bool) → Finset (Fin L) := fun s => univ.filter fun j => s j = !o j
  have hcard : ∀ s c, c ∈ turned s → (turned (update s c (o c))).card + 1 = (turned s).card := by
    intro s c hc
    rw [show turned (update s c (o c)) = (turned s).erase c by
      ext j
      rcases eq_or_ne j c with rfl | hj
      · simp [turned]
      · simp [turned, hj], card_erase_add_one hc]
  suffices key : ∀ N, ∃ r : (Fin L → Bool) → K, (∀ s, r s ≠ 0) ∧ ∀ s c, (turned s).card ≤ N →
      c ∈ turned s → P s → P (update s c (o c)) →
      turnScalar q s c ≠ 0 ∧ r s = turnScalar q s c * r (update s c (o c)) by
    obtain ⟨r, hr, hr'⟩ := key L
    refine ⟨r, hr, fun s c hsc hs ht => ?_⟩
    have hle : ∀ s, (turned s).card ≤ L := fun s => (card_le_univ _).trans_eq (Fintype.card_fin L)
    cases hoc : o c
    · have hmem : c ∈ turned (update s c true) := by simp [turned, hoc]
      have hback : update (update s c true) c (o c) = s := by
        rw [update_idem, hoc, ← hsc, update_eq_self]
      obtain ⟨h0, h1⟩ := hr' _ c (hle _) hmem ht (by rw [hback]; exact hs)
      rw [hback] at h1
      rw [turnScalar_ne_zero, update_idem, ← hsc, update_eq_self] at h0
      refine ⟨h0, h1.trans ?_⟩
      rw [turnScalar, update_self, if_pos rfl, update_idem, ← hsc, update_eq_self]
    · have hmem : c ∈ turned s := by simp [turned, hoc, hsc]
      obtain ⟨h0, h1⟩ := hr' _ c (hle _) hmem hs (by rw [hoc]; exact ht)
      rw [turnScalar_ne_zero, ← hsc, update_eq_self] at h0
      refine ⟨h0, ?_⟩
      rw [h1, turnScalar, hsc, if_neg Bool.false_ne_true, hoc, mul_inv_cancel_left₀ h0]
  intro N
  induction N with
  | zero =>
    exact ⟨fun _ => 1, fun _ => one_ne_zero, fun s c hN hc =>
      absurd (card_pos.2 ⟨c, hc⟩) (by omega)⟩
  | succ N ih =>
    obtain ⟨r, hr, hr'⟩ := ih
    refine ⟨fun s => if h : (turned s).card = N + 1 then
        let c := (turned s).max' (card_pos.1 (by omega))
        if P s then turnScalar q s c * r (update s c (o c)) else 1
      else r s, fun s => ?_, fun s d hN hd hs hds => ?_⟩
    · dsimp only
      split_ifs with h hP
      · have hc := max'_mem (turned s) (card_pos.1 (by omega))
        refine mul_ne_zero (turnScalar_ne_zero.2 (hlast s _ hP (mem_filter.1 hc).2 ?_).2) (hr _)
        intro j hj
        by_contra hne
        exact absurd (le_max' (turned s) j (by simpa [turned] using Bool.eq_not.2 hne))
          (not_le.2 hj)
      · exact one_ne_zero
      · exact hr s
    · have hlow : (turned (update s d (o d))).card ≤ N := by have := hcard s d hd; omega
      dsimp only
      rw [dif_neg (show (turned (update s d (o d))).card ≠ N + 1 by omega)]
      by_cases hN' : (turned s).card = N + 1
      swap
      · rw [dif_neg hN']
        exact hr' s d (by omega) hd hs hds
      rw [dif_pos hN']
      simp only [if_pos hs]
      set c := (turned s).max' (card_pos.1 (by omega)) with hcdef
      have hc : c ∈ turned s := max'_mem _ _
      have hsc := (mem_filter.1 hc).2
      have hafter : ∀ j, c < j → s j = o j := fun j hj => by
        by_contra hne
        exact absurd (le_max' (turned s) j (by simpa [turned] using Bool.eq_not.2 hne))
          (not_le.2 hj)
      obtain ⟨hPc, hqc⟩ := hlast s c hs hsc hafter
      rcases eq_or_ne d c with he | hne
      · rw [he]
        exact ⟨turnScalar_ne_zero.2 hqc, rfl⟩
      have hdc : d < c := lt_of_le_of_ne (le_max' _ _ hd) hne
      have hsd := (mem_filter.1 hd).2
      -- the last turned coordinate is still last after turning back the other
      have hcd' : c ∈ turned (update s d (o d)) := by simp [turned, update_of_ne hne.symm, hsc]
      obtain ⟨hPdc, hq3⟩ := hlast (update s d (o d)) c hds
        (by rw [update_of_ne hne.symm, hsc]) fun j hj => by
          rw [update_of_ne (hdc.trans hj).ne', hafter j hj]
      rw [update_comm hne] at hPdc
      obtain ⟨h2, hrc⟩ := hr' (update s c (o c)) d (by have := hcard s c hc; omega)
        (by simp [turned, update_of_ne hne, hsd]) hPc hPdc
      obtain ⟨h3, hrd⟩ := hr' (update s d (o d)) c hlow hcd' hds (by rwa [update_comm hne])
      obtain ⟨h4, heq⟩ := turnScalar_comm hne.symm hsc hsd
        (hsq s c d hdc hsc hsd hafter hs hds hPc hPdc) (turnScalar_ne_zero.2 hqc) h2
        (turnScalar_ne_zero.2 hq3)
      refine ⟨h4, ?_⟩
      rw [hrc, hrd, ← mul_assoc, heq, mul_assoc, update_comm hne]

end FloerLinks.GrigsbyNi
