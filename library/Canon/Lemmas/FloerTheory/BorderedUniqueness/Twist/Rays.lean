/-
The rays of the fingered twisted code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Levels
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Develop

/-!
# The rays of the fingered twisted code

The ray from the end `2` at the extra point runs along the loop and then along the far side of the
finger, the one from `0` along the near side, and the one from `3` along the copies and then as
the old one.  The tracks from `2` of the new code past the copies are those of the old one.

## Main results

* `FloerTheory.BorderedUniqueness.ray_two_far`, `ray_zero_near`, `ray_three_old`: the rays.
* `FloerTheory.BorderedUniqueness.isBand_two_iff`: the bands between the ends `2` and `3`.
* `FloerTheory.BorderedUniqueness.isBand_three`: the bands between the ends `3` and `0`.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

theorem oppEnd_mk_two {q : Fin m} {a : ZMod 4} : oppEnd (q, a + 2) = (q, a) := by
  rw [oppEnd, add_assoc]
  exact Prod.ext rfl (add_zero a)

/-! ### The old rays -/

include s in
/-- The old ray from the end `2` runs along the loop. -/
theorem ray_old_two {i : ℕ} (hi : i < n) :
    ray p₀ edge 2 i = (s.pt (i + 1), s.dir (i + 1) + 2) := by
  induction i with
  | zero =>
    have := s.edge_pt 0 (Nat.zero_le n)
    rw [s.pt_zero, s.dir_zero] at this
    exact this
  | succ i ih =>
    rw [ray_succ, ih (by omega), oppEnd_mk_two]
    exact s.edge_pt _ hi.le

/-- An arrival of the old ray from the end `3` is on its loop, or the return to the extra point. -/
theorem ray_old_three (h : IsLoopCode p₀ edge low P) {i : ℕ}
    (hi : ∀ l < i, (ray p₀ edge 3 l).1 ≠ p₀) :
    ((ray p₀ edge 3 i).1 ≠ p₀ ∧ ((ray p₀ edge 3 i).2 = 0 ∨ (ray p₀ edge 3 i).2 = 2) ∧
        low (ray p₀ edge 3 i).1 = Sum.inr 1) ∨ ray p₀ edge 3 i = (p₀, 1) := by
  by_cases hc : (ray p₀ edge 3 i).1 = p₀
  · right
    rcases i with _ | i
    · refine Prod.ext hc ?_
      have ha : IsAlphaEnd p₀ (p₀, (3 : ZMod 4)) := Or.inl rfl
      have hl : alphaLabel p₀ low (ray p₀ edge 3 0) = alphaLabel p₀ low (p₀, (3 : ZMod 4)) :=
        h.alphaLabel_edge _ ha
      rw [alphaLabel, alphaLabel, if_pos hc, if_pos rfl] at hl
      have hne : (ray p₀ edge 3 0).2 ≠ 3 := fun e => h.edge_ne (p₀, 3) (Prod.ext hc e)
      have key : ∀ r : ZMod 4, r ≠ 3 → (if r = 0 ∨ r = 2 then (0 : Fin 2) else 1) =
          (if (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2 then 0 else 1) → r = 1 := by decide
      exact key _ hne (Sum.inr_injective hl)
    · exact ray_return h (fun l hl => hi l (Nat.lt_succ_of_le hl)) hc
  · exact .inl ⟨hc, ray_loop h (fun l hl => (lt_or_eq_of_le hl).elim (hi l) fun e => e ▸ hc) le_rfl⟩

/-! ### The new rays -/

variable (hR : R ≤ n)

include hR

theorem ray_two_old {i : ℕ} (hi : i < n) :
    ray (kept R (old n p₀)) (fingerEdge s R) 2 i =
      (kept R (old n (s.pt (i + 1))), s.dir (i + 1) + 2) := by
  have step : ∀ k < n, fingerEdge s R (kept R (old n (s.pt k)), s.dir k) =
      (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 2) := by
    intro k hk
    have hnr : ¬IsRoot s R (old n (s.pt k), s.dir k) := by
      rintro ⟨e | e, -⟩
      · have := s.pt_injOn (Set.mem_Iic.2 hk.le) (Set.mem_Iic.2 le_rfl)
          (old_inj.1 (Prod.ext_iff.1 e).1)
        omega
      · rcases Nat.eq_zero_or_pos k with rfl | h
        · rw [s.dir_zero] at e
          exact absurd (Prod.ext_iff.1 e).2 (show (2 : ZMod 4) ≠ 0 by decide)
        · exact s.pt_ne h hk.le (old_inj.1 (Prod.ext_iff.1 e).1)
    have := fingerEdge_fingerEnd s R hR hnr
    rw [fingerEnd_of_not s R (not_isCrossed_old s R _ _), ← s.endImage_dir hk.le,
      s.twistEdge_endImage, s.edge_pt k hk.le, s.endImage_back hk.le, s.endImage_dir hk.le,
      fingerEnd_of_not s R (not_isCrossed_old s R _ _)] at this
    exact this
  induction i with
  | zero =>
    have := step 0 hi
    rw [s.pt_zero, s.dir_zero] at this
    exact this
  | succ i ih =>
    rw [ray_succ, ih (by omega), oppEnd_mk_two]
    exact step _ hi

theorem ray_two_far {i : ℕ} (hi : i < R) :
    ray (kept R (old n p₀)) (fingerEdge s R) 2 (n + i) =
      (far s R (i + 1), s.dir (i + 1) + 2) := by
  induction i with
  | zero =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    show ray (kept R (old (j + 1) p₀)) (fingerEdge s R) 2 (j + 1) = _
    rw [ray_succ, ray_two_old s R hR (by omega), oppEnd_mk_two,
      ← fingerEdge_far_root s R hi, far_zero, farEnd_zero]
  | succ i ih =>
    rw [show n + (i + 1) = n + i + 1 from rfl, ray_succ, ih (by omega), oppEnd_mk_two,
      ← fingerEdge_far_fwd s R hi, farEnd_of_pos s (by omega)]

theorem ray_zero_near {i : ℕ} (hi : i < R) :
    ray (kept R (old n p₀)) (fingerEdge s R) 0 i = (near s R (i + 1), s.dir (i + 1) + 2) := by
  induction i with
  | zero =>
    show fingerEdge s R (kept R (old n p₀), 0) = _
    rw [← fingerEdge_near_fwd s R hR hi, near_zero, nearEnd_zero]
  | succ i ih =>
    rw [ray_succ, ih (by omega), oppEnd_mk_two, ← fingerEdge_near_fwd s R hR hi,
      nearEnd_of_pos s (by omega)]

omit hR in
theorem not_isRoot_fwd {k : ℕ} (h : k ≤ n) (h1 : k = 0 → n = 0 → R = 0) :
    ¬IsRoot s R (s.copy k, s.fwd k) := by
  rintro ⟨e, hR1⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s.copy_zero, s.fwd_zero] at e
    rcases e with e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · have := h1 rfl hn
        omega
      · exact s.pt_ne hn le_rfl (old_inj.1 e1).symm
    · exact absurd e2 (by decide)
  · rcases e with e | e <;> exact s.copy_ne_old hk h _ (Prod.ext_iff.1 e).1

omit hR in
theorem not_isCrossed_fwd {k : ℕ} (h : k ≤ n) : ¬IsCrossed s R (s.copy k, s.fwd k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s.copy_zero]
    exact not_isCrossed_old s R _ _
  · exact not_isCrossed_copy s R h (by rw [s.fwd_of_pos hk]; exact TwistSite.self_ne_add _ (by decide))

theorem ray_three_copy {i : ℕ} (hi : i < n) :
    ray (kept R (old n p₀)) (fingerEdge s R) 3 i =
      (kept R (s.copy (i + 1)), s.dir (i + 1) + 2) := by
  have step : ∀ k < n, fingerEdge s R (kept R (s.copy k), s.fwd k) =
      (kept R (s.copy (k + 1)), s.dir (k + 1) + 2) := by
    intro k hk
    have := fingerEdge_fingerEnd s R hR (not_isRoot_fwd s R hk.le fun _ h => by omega)
    rw [fingerEnd_of_not s R (not_isCrossed_fwd s R hk.le), s.twistEdge_fwd hk,
      fingerEnd_of_not s R (not_isCrossed_copy s R hk
        (TwistSite.add_ne_add_of_ne _ (by decide)))] at this
    exact this
  induction i with
  | zero =>
    have := step 0 hi
    rw [s.copy_zero, s.fwd_zero] at this
    exact this
  | succ i ih =>
    rw [ray_succ, ih (by omega), oppEnd_mk_two, ← step _ hi, s.fwd_of_pos (by omega)]

/-- **Past the copies the new ray from the end `3` is the old one.** -/
theorem ray_three_old (h : IsLoopCode p₀ edge low P) {i : ℕ}
    (hi : ∀ l < i, (ray p₀ edge 3 l).1 ≠ p₀) :
    ray (kept R (old n p₀)) (fingerEdge s R) 3 (n + i) =
      (kept R (old n (ray p₀ edge 3 i).1), (ray p₀ edge 3 i).2) := by
  have himg : ∀ i, (∀ l < i, (ray p₀ edge 3 l).1 ≠ p₀) →
      fingerEnd s R (s.endImage (ray p₀ edge 3 i)) =
        (kept R (old n (ray p₀ edge 3 i).1), (ray p₀ edge 3 i).2) := by
    intro i hi
    have hne : ∀ k, 1 ≤ k → k ≤ n → ray p₀ edge 3 i ≠ (s.pt k, s.dir k + 1) := by
      intro k hk hk' e
      rcases ray_old_three h hi with ⟨-, hj, -⟩ | e'
      · rw [e] at hj
        have key : ∀ a : ZMod 4, a = 0 ∨ a = 2 → ¬(a + 1 = 0 ∨ a + 1 = 2) := by decide
        exact key _ (s.dir_eq k hk') hj
      · exact s.pt_ne hk hk' (congrArg Prod.fst (e.symm.trans e'))
    have h3 : ray p₀ edge 3 i ≠ (p₀, 3) := fun e => by
      rcases ray_old_three h hi with ⟨hp, -⟩ | e'
      · exact hp (congrArg Prod.fst e)
      · exact absurd (congrArg Prod.snd (e.symm.trans e')) (show (3 : ZMod 4) ≠ 1 by decide)
    rw [s.endImage_of_ne h3 hne, fingerEnd_of_not s R (not_isCrossed_old s R _ _)]
  induction i with
  | zero =>
    rw [← himg 0 hi]
    show _ = fingerEnd s R (s.endImage (edge (p₀, 3)))
    rw [← s.twistEdge_endImage, s.endImage_three,
      ← fingerEdge_fingerEnd s R hR (not_isRoot_fwd s R le_rfl fun _ hn => by omega),
      fingerEnd_of_not s R (not_isCrossed_fwd s R le_rfl), Nat.add_zero]
    rcases n with _ | j
    · rw [s.copy_zero, s.fwd_zero]
      rfl
    · rw [ray_succ, ray_three_copy s R hR (by omega), oppEnd_mk_two, s.fwd_of_pos (by omega)]
  | succ i ih =>
    have hi' : ∀ l < i, (ray p₀ edge 3 l).1 ≠ p₀ := fun l hl => hi l (by omega)
    rcases ray_old_three h hi' with ⟨hp, hj, hlow⟩ | e
    swap
    · exact absurd (congrArg Prod.fst e) (hi i (by omega))
    rw [show n + (i + 1) = n + i + 1 from rfl, ray_succ, ih hi', ← himg (i + 1) hi, ray_succ, ← s.twistEdge_endImage]
    have hend : s.endImage (oppEnd (ray p₀ edge 3 i)) =
        (old n (ray p₀ edge 3 i).1, (ray p₀ edge 3 i).2 + 2) := by
      refine s.endImage_of_ne (fun e => hp (congrArg Prod.fst e)) fun k hk hk' e => ?_
      rw [show (ray p₀ edge 3 i).1 = s.pt k from congrArg Prod.fst e,
        (s.low_eq_zero_iff _ (s.pt_ne hk hk')).2 ⟨k, hk, hk', rfl⟩] at hlow
      exact absurd (Sum.inr_injective hlow) (by decide)
    rw [hend]
    have hnr : ¬IsRoot s R (old n (ray p₀ edge 3 i).1, (ray p₀ edge 3 i).2 + 2) := by
      rintro ⟨e | e, hR1⟩ <;> have e := old_inj.1 (Prod.ext_iff.1 e).1
      · rw [e, (s.low_eq_zero_iff _ (s.pt_ne (hR1.trans hR) le_rfl)).2
          ⟨n, hR1.trans hR, le_rfl, rfl⟩] at hlow
        exact absurd (Sum.inr_injective hlow) (by decide)
      · exact hp e
    rw [← fingerEdge_fingerEnd s R hR hnr, fingerEnd_of_not s R (not_isCrossed_old s R _ _)]
    rfl

omit hR in
/-- The label `2` and the squares along the loop before its last crossing are unmarked. -/
theorem below_notMem_marked {k : ℕ} (hk : k < n) :
    (kept R (old n (s.pt k)), s.dir k) ∉ fingerMarked s R := by
  intro hm
  obtain ⟨e, -, he⟩ := (mem_fingerMarked s R).1 hm
  rw [fingerSource_kept, place_old, if_neg, if_neg (fun c => by omega), s.kind_dir hk.le,
    Sum.elim_inr, if_pos hk] at he
  · exact absurd he (by simp)
  · rintro ⟨e, -⟩
    have h2 : s.dir k = 3 := (Prod.ext_iff.1 e).2
    rcases s.dir_eq k hk.le with h | h <;> rw [h] at h2 <;> exact absurd h2 (by decide)

omit hR in
theorem besideCopy_notMem_marked {k : ℕ} (hk : k < R) (hR : R ≤ n) :
    besideCopy s R k ∉ fingerMarked s R := by
  intro hm
  obtain ⟨e, -, he⟩ := (mem_fingerMarked s R).1 hm
  rw [besideCopy, fingerSource_kept] at he
  rcases Nat.eq_zero_or_pos k with rfl | h
  · rw [s.copy_zero, s.fwd_zero, if_pos ⟨rfl, hk⟩] at he
    exact absurd he (by simp)
  · rw [if_neg fun c => s.copy_ne_old h (hk.le.trans hR) _ (Prod.ext_iff.1 c.1).1,
      if_pos ⟨by rw [place_copy s h (hk.le.trans hR)]; exact h,
        by rw [place_copy s h (hk.le.trans hR)]; exact hk.le,
        .inr (by rw [place_copy s h (hk.le.trans hR), s.fwd_of_pos h]; exact ⟨rfl, hk⟩)⟩] at he
    exact absurd he (by simp)

/-- A band between the ends `3` and `0` at each row before the tip. -/
theorem isBand_three {H : ℕ} (hH : H < R) :
    IsBand (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {3} H := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_⟩ <;>
    obtain rfl := Finset.mem_singleton.1 hj
  · refine ⟨fun i hi e => ?_, fun i hi e => ?_, fun i hi => ?_⟩
    · rw [ray_three_copy s R hR (by omega)] at e
      exact s.copy_ne_old (by omega) (by omega) _ (kept_inj.1 e)
    · rw [show (3 : ZMod 4) + 1 = 0 from rfl, ray_zero_near s R hR (by omega)] at e
      exact kept_ne_near s R (by omega) (by omega) _ e.symm
    · rw [show (3 : ZMod 4) + 1 = 0 from rfl, ray_zero_near s R hR (by omega),
        ray_three_copy s R hR (by omega), nearCorner,
        ← faceNext_crossed s R hR (k := i + 1) (by omega) (by omega)]
      have key : ∀ a : ZMod 4, a + 2 - 1 = a + 1 := by decide
      exact congrArg _ (Prod.ext rfl (key _))
  · have e := besideCopy_notMem_marked s R (k := 0) (by omega) hR
    rwa [besideCopy_zero] at e
  · rw [ray_three_copy s R hR (by omega), oppEnd_mk_two]
    have e := besideCopy_notMem_marked s R (k := i + 1) (by omega) hR
    rwa [besideCopy, s.fwd_of_pos (by omega)] at e

/-- A band between the ends `3` and `0` stops before the tip. -/
theorem lt_of_isBand_three (hRP : (s.pt R, s.dir R) ∈ P) {H : ℕ}
    (hb : IsBand (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {3} H) : H < R := by
  have hm := besideCopy_last_mem s R hR hRP
  by_contra hH
  rcases Nat.eq_zero_or_pos R with hR0 | hR1
  · rw [hR0, besideCopy_zero] at hm
    subst hR0
    exact hb.label_notMem 3 (Finset.mem_singleton_self _) hm
  · refine hb.square_notMem 3 (Finset.mem_singleton_self _) (R - 1) (by omega) ?_
    rw [ray_three_copy s R hR (by omega), oppEnd_mk_two, Nat.sub_add_cancel hR1]
    rwa [besideCopy, s.fwd_of_pos hR1] at hm

omit hR in
theorem fingerCorner_of_loop_one {q : Fin m} (hq : q ≠ p₀) (hlow : low q = Sum.inr 1)
    (j : ZMod 4) : fingerCorner s R (q, j) = (kept R (old n q), j) := by
  have hpos : s.pos q = 0 := by
    rcases s.pos_eq_zero_or q with h | ⟨h, -, -⟩
    · exact h.1
    · rw [(s.low_eq_zero_iff_pos hq).2 h] at hlow
      exact absurd (Sum.inr_injective hlow) (by decide)
  rw [fingerCorner, TwistSite.cornerImage, if_neg fun e => hq (congrArg Prod.fst e),
    if_neg fun e => hq (congrArg Prod.fst e), if_neg fun e => by simp [hpos] at e,
    outerCorner_of_not s R]
  exact fun e => by simpa using e.1

/-- **The bands from the end `2` past the copies are those of the old code.** -/
theorem isBand_two_iff (h : IsLoopCode p₀ edge low P) (hlt : ∀ k < R, (s.pt k, s.dir k) ∉ P)
    {H : ℕ} (hH : H < R) :
    IsBand (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) {2} (n + H) ↔
      IsBand p₀ edge P {2} H := by
  have h2 : (2 : ZMod 4) ∈ ({2} : Finset (ZMod 4)) := Finset.mem_singleton_self _
  have key : ∀ a : ZMod 4, a + 2 - 1 = a + 1 := by decide
  have hleft : ∀ i < R, faceNext (fingerEdge s R)
      (nearCorner (ray (kept R (old n p₀)) (fingerEdge s R) 2 (n + i))) =
      faceNext (fingerEdge s R) (fingerCorner s R (s.pt (i + 1), s.dir (i + 1) + 1)) := fun i hi => by
    rw [ray_two_far s R hR hi, fingerCorner_left s R (by omega) hi hR]
    exact congrArg _ (Prod.ext rfl (key _))
  have hold : ∀ i < n, faceNext edge (nearCorner (ray p₀ edge 2 i)) =
      faceNext edge (s.pt (i + 1), s.dir (i + 1) + 1) := fun i hi => by
    rw [ray_old_two s hi]
    exact congrArg _ (Prod.ext rfl (key _))
  have hfc := fun i (hi : i < R) => faceNext_fingerCorner s R hR
    (e := (s.pt (i + 1), s.dir (i + 1) + 1))
    (fun k hk e => by
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
      have := s.pt_injOn (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 hk) e1
      subst this
      exact TwistSite.self_ne_add (s.dir (i + 1)) (by decide) e2.symm)
    (s.pt_ne_extra (by omega) (by omega) _ _)
    fun e => absurd e (s.pt_ne_extra (by omega) (by omega) _ _)
  constructor
  · intro hb
    have ht := hb.track 2 h2
    have hclear : IsClear p₀ edge 3 H := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi e
        refine ht.clear_right (n + i) (by omega) ?_
        rw [show (2 : ZMod 4) + 1 = 3 from rfl,
          ray_three_old s R hR h (fun l hl => ih l hl (by omega)), e]
    refine ⟨Or.inr (Or.inl rfl), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_⟩ <;>
      obtain rfl := Finset.mem_singleton.1 hj
    · refine ⟨fun i hi e => ?_, hclear, fun i hi => ?_⟩
      · rw [ray_old_two s (by omega)] at e
        exact s.pt_ne (by omega) (by omega) e
      have hrow := ht.row (n + i) (by omega)
      rw [hleft i (by omega), show (2 : ZMod 4) + 1 = 3 from rfl,
        ray_three_old s R hR h fun l hl => hclear l (by omega)] at hrow
      rw [hold i (by omega), show (2 : ZMod 4) + 1 = 3 from rfl]
      obtain ⟨hp, -, hlow⟩ := (ray_old_three h (i := i) fun l hl => hclear l (by omega)).resolve_right
        fun e => hclear i hi (congrArg Prod.fst e)
      by_cases h02 : faceNext edge (s.pt (i + 1), s.dir (i + 1) + 1) = (p₀, 2)
      · rw [(hfc i (by omega)).2 h02] at hrow
        exact absurd (kept_inj.1 (Prod.ext_iff.1 hrow).1)
          (s.copy_ne_old (by omega) le_rfl _)
      · rw [(hfc i (by omega)).1 h02, ← fingerCorner_of_loop_one s R hp hlow] at hrow
        by_cases h03 : faceNext edge (s.pt (i + 1), s.dir (i + 1) + 1) = (p₀, 3)
        · rw [h03, fingerCorner, s.cornerImage_three, fingerCorner_of_loop_one s R hp hlow,
            outerCorner] at hrow
          split_ifs at hrow with hc
          · exact absurd (Prod.ext_iff.1 hrow).1.symm (kept_ne_far s R hc.1 hc.2.1 _)
          · exact absurd (kept_inj.1 (Prod.ext_iff.1 hrow).1)
              (s.copy_ne_old (by omega) le_rfl _)
        · have := congrArg (fingerSource s R) hrow
          rw [fingerSource_fingerCorner s R h02 h03, fingerSource_fingerCorner s R
            (fun e => hp (congrArg Prod.fst e)) fun e => hp (congrArg Prod.fst e)] at this
          exact Option.some_injective _ this
    · have := hlt 0 (by omega)
      rwa [s.pt_zero, s.dir_zero] at this
    · rw [ray_old_two s (by omega), oppEnd_mk_two]
      exact hlt _ (by omega)
  · intro hb
    have ht := hb.track 2 h2
    have hclear : IsClear p₀ edge 3 H := ht.clear_right
    refine ⟨Or.inr (Or.inl rfl), fun j hj => ?_, fun j hj => ?_, fun j hj i hi => ?_⟩ <;>
      obtain rfl := Finset.mem_singleton.1 hj
    · refine ⟨fun i hi e => ?_, fun i hi e => ?_, fun i hi => ?_⟩
      · by_cases hin : i < n
        · rw [ray_two_old s R hR hin] at e
          exact s.pt_ne (by omega) hin (old_inj.1 (kept_inj.1 e))
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
          rw [ray_two_far s R hR (by omega)] at e
          exact kept_ne_far s R (by omega) (by omega) _ e.symm
      · rw [show (2 : ZMod 4) + 1 = 3 from rfl] at e
        by_cases hin : i < n
        · rw [ray_three_copy s R hR hin] at e
          exact s.copy_ne_old (by omega) hin _ (kept_inj.1 e)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
          rw [ray_three_old s R hR h fun l hl => hclear l (by omega)] at e
          exact hclear k (by omega) (old_inj.1 (kept_inj.1 e))
      · rw [show (2 : ZMod 4) + 1 = 3 from rfl]
        by_cases hin : i < n
        · rw [ray_two_old s R hR hin, ray_three_copy s R hR hin, nearCorner]
          have := faceNext_kept s R hR (d := (old n (s.pt (i + 1)), s.dir (i + 1) + 1))
            (fun hr => by
              obtain ⟨e | e, -⟩ := hr <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
              · have := s.pt_injOn (Set.mem_Iic.2 hin) (Set.mem_Iic.2 le_rfl) (old_inj.1 e1)
                rw [show i + 1 = n from this] at e2
                exact TwistSite.self_ne_add (s.dir n) (by decide) e2.symm
              · exact s.pt_ne (by omega) hin (old_inj.1 e1))
            (not_isCrossed_old s R _ _) (by
              rw [s.twistEdge_pt (by omega) hin]
              exact not_isCrossed_copy s R hin (TwistSite.add_ne_add_of_ne _ (by decide)))
          have key' : ∀ a : ZMod 4, a + 3 - 1 = a + 2 := by decide
          simp only [key]
          rw [this]
          simp only [faceNext, s.twistEdge_pt (show 1 ≤ i + 1 by omega) hin, key']
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
          have hk : ∀ l < k, (ray p₀ edge 3 l).1 ≠ p₀ := fun l hl => hclear l (by omega)
          obtain ⟨hp, -, hlow⟩ := (ray_old_three h hk).resolve_right
            fun e => hclear k (by omega) (congrArg Prod.fst e)
          have hrow := ht.row k (by omega)
          rw [hold k (by omega), show (2 : ZMod 4) + 1 = 3 from rfl] at hrow
          rw [hleft k (by omega), ray_three_old s R hR h hk, (hfc k (by omega)).1 ?_, hrow,
            ← fingerCorner_of_loop_one s R hp hlow]
          rw [hrow]
          exact fun e => hp (congrArg Prod.fst e)
    · have := below_notMem_marked s R (k := 0) (by omega)
      rwa [s.pt_zero, s.dir_zero] at this
    · by_cases hin : i < n
      · rw [ray_two_old s R hR hin, oppEnd_mk_two]
        by_cases hlast : i + 1 < n
        · exact below_notMem_marked s R hlast
        · intro hm
          obtain ⟨e, he, hs⟩ := (mem_fingerMarked s R).1 hm
          rw [show i + 1 = n by omega, (fingerSource_root s R).1, Option.some_inj] at hs
          have := hlt 0 (by omega)
          rw [s.pt_zero, s.dir_zero, hs] at this
          exact this he
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hin)
        rw [ray_two_far s R hR (by omega), oppEnd_mk_two]
        intro hm
        obtain ⟨e, he, hs⟩ := (mem_fingerMarked s R).1 hm
        rw [fingerSource_far s R (by omega) (by omega), if_pos (.inl rfl), Option.some_inj] at hs
        exact hlt (k + 1) (by omega) (hs ▸ he)

end FloerTheory.BorderedUniqueness
