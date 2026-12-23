/-
The rows of corners of the code of a fingered twisted diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Code
import Canon.Lemmas.BorderedFloer.CodeGluing.Basic
import Canon.Lemmas.BorderedFloer.GeometricTwist.Disc

/-!
# The rows of the fingered twisted code

Beside the `k`th circle the finger and the copy bound three rows of corners: `besideCopy k`
between the copy and the finger, `inFinger k` inside the finger and `beyondFinger k` past it.
An old corner keeps its name, except beside the finger, where it moves to the far side.

## Main definitions

* `FloerTheory.BorderedUniqueness.besideCopy`, `inFinger`, `beyondFinger`: the rows of corners.
* `FloerTheory.BorderedUniqueness.fingerCorner`: the new name of an old corner.

## Main results

* `FloerTheory.BorderedUniqueness.corner_cases`: every corner of the new code is of one of these kinds.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-! ### Rows and steps -/

/-- The first corner between the copy and the finger after the `k`th circle. -/
def besideCopy (k : ℕ) : Fin (m + n + (R + R)) × ZMod 4 :=
  (kept R (s.copy k), s.fwd k)

/-- The first corner inside the finger after the `k`th circle. -/
def inFinger (k : ℕ) : Fin (m + n + (R + R)) × ZMod 4 :=
  (near s R k, nearEnd s k)

/-- The first corner beyond the finger after the `k`th circle. -/
def beyondFinger (k : ℕ) : Fin (m + n + (R + R)) × ZMod 4 :=
  (far s R k, farEnd s k)

theorem kept_ne_far {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (q : Fin (m + n)) :
    kept R q ≠ far s R k := fun e => by
  have := congrArg Fin.val e
  rw [far_of_pos s R h h'] at this
  simp [kept] at this
  omega

theorem kept_ne_near {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (q : Fin (m + n)) :
    kept R q ≠ near s R k := fun e => by
  have := congrArg Fin.val e
  rw [near_of_pos s R h h'] at this
  simp [kept] at this
  omega

theorem far_ne_near {k i : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hi : 1 ≤ i) (hi' : i ≤ R) :
    far s R k ≠ near s R i := fun e => by
  have := congrArg Fin.val e
  rw [far_of_pos s R h h', near_of_pos s R hi hi'] at this
  simp at this
  omega

theorem far_injOn : Set.InjOn (far s R) (Set.Icc 1 R) := fun a ha b hb e => by
  have := congrArg Fin.val e
  rw [far_of_pos s R ha.1 ha.2, far_of_pos s R hb.1 hb.2] at this
  simp at this
  have := ha.1
  have := hb.1
  omega

theorem near_injOn : Set.InjOn (near s R) (Set.Icc 1 R) := fun a ha b hb e => by
  have := congrArg Fin.val e
  rw [near_of_pos s R ha.1 ha.2, near_of_pos s R hb.1 hb.2] at this
  simp at this
  have := ha.1
  have := hb.1
  omega

theorem place_copy' {k : ℕ} (h : k ≤ n) : place s (s.copy k) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s.copy_zero, place_old]
  · exact place_copy s hk h

theorem not_isCrossed_old (p : Fin m) (j : ZMod 4) : ¬IsCrossed s R (old n p, j) := fun h => by
  simpa using h.1

theorem not_isCrossed_copy {k : ℕ} (h : k ≤ n) {j : ZMod 4} (hj : j ≠ s.dir k + 1) :
    ¬IsCrossed s R (s.copy k, j) := fun hc => hj (by
  have := hc.2.2
  rwa [place_copy' s h] at this)

theorem not_isRoot_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) (j : ZMod 4) :
    ¬IsRoot s R (s.copy k, j) := by
  rintro ⟨e | e, -⟩ <;> exact s.copy_ne_old h h' _ (Prod.ext_iff.1 e).1

/-- A step from a kept corner to a kept one. -/
theorem faceNext_kept (hR : R ≤ n) {d : Fin (m + n) × ZMod 4} (hd : ¬IsRoot s R d)
    (hc : ¬IsCrossed s R d) (hc' : ¬IsCrossed s R (s.twistEdge d)) :
    faceNext (fingerEdge s R) (kept R d.1, d.2) =
      (kept R (faceNext s.twistEdge d).1, (faceNext s.twistEdge d).2) := by
  rw [← fingerEnd_of_not s R hc, faceNext, fingerEdge_fingerEnd s R hR hd,
    fingerEnd_of_not s R hc']
  rfl

theorem faceNext_besideCopy (hR : R ≤ n) {k : ℕ} (h : k < R) :
    faceNext (fingerEdge s R) (besideCopy s R k) =
      (kept R (s.copy (k + 1)), s.dir (k + 1) + 1) := by
  rw [besideCopy, faceNext_kept s R hR (d := (s.copy k, s.fwd k)), s.faceNext_fwd (by omega)]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [s.copy_zero, s.fwd_zero]
      rintro ⟨e | e, -⟩ <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
      · exact s.pt_ne (by omega) le_rfl (old_inj.1 e1).symm
      · exact absurd e2 (by decide)
    · exact not_isRoot_copy s R hk (by omega) _
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [s.copy_zero]
      exact not_isCrossed_old s R _ _
    · exact not_isCrossed_copy s R (by omega)
        (by rw [s.fwd_of_pos hk]; exact TwistSite.self_ne_add _ (by decide))
  · rw [s.twistEdge_fwd (by omega)]
    exact not_isCrossed_copy s R (by omega) (TwistSite.add_ne_add_of_ne _ (by decide))

theorem faceNext_crossed (hR : R ≤ n) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    faceNext (fingerEdge s R) (kept R (s.copy k), s.dir k + 1) =
      (near s R k, s.dir k + 2) := by
  rw [faceNext, fingerEdge_crossed s R h h' hR, add_sub_assoc]
  rfl

theorem faceNext_near_two {k : ℕ} (h : k < R) :
    faceNext (fingerEdge s R) (near s R (k + 1), s.dir (k + 1) + 2) =
      (near s R k, nearEnd s k - 1) := by
  rw [faceNext, fingerEdge_near_two s R h]

theorem faceNext_near_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    faceNext (fingerEdge s R) (near s R k, s.dir k + 3) = besideCopy s R k := by
  rw [faceNext, fingerEdge_near_three s R h h', besideCopy, s.fwd_of_pos h, add_sub_cancel_right]

theorem faceNext_inFinger (hR : R ≤ n) {k : ℕ} (h : k < R) :
    faceNext (fingerEdge s R) (inFinger s R k) = (near s R (k + 1), s.dir (k + 1) + 1) := by
  rw [inFinger, faceNext, fingerEdge_near_fwd s R hR h, add_sub_assoc]
  rfl

theorem faceNext_tip (h : 1 ≤ R) :
    faceNext (fingerEdge s R) (inFinger s R R) = (far s R R, s.dir R + 3) := by
  rw [inFinger, faceNext, fingerEdge_near_tip s R h, farEnd_of_pos s h, sub_eq_add_neg]
  rfl

theorem faceNext_near_one {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    faceNext (fingerEdge s R) (near s R k, s.dir k + 1) = (far s R k, s.dir k + 2) := by
  rw [faceNext, fingerEdge_near_one s R h h', add_sub_assoc]
  rfl

theorem faceNext_far_two {k : ℕ} (h : k < R) :
    faceNext (fingerEdge s R) (far s R (k + 1), s.dir (k + 1) + 2) =
      (far s R k, farEnd s k - 1) := by
  rw [faceNext, fingerEdge_far_two s R h]

theorem faceNext_far_three {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    faceNext (fingerEdge s R) (far s R k, s.dir k + 3) = inFinger s R k := by
  rw [faceNext, fingerEdge_far_three s R h h', inFinger, nearEnd_of_pos s h, add_sub_cancel_right]

theorem faceNext_beyondFinger {k : ℕ} (h : k < R) :
    faceNext (fingerEdge s R) (beyondFinger s R k) = (far s R (k + 1), s.dir (k + 1) + 1) := by
  rw [beyondFinger, faceNext, fingerEdge_far_fwd s R h, add_sub_assoc]
  rfl

theorem faceNext_beyondTip (h : 1 ≤ R) :
    faceNext (fingerEdge s R) (beyondFinger s R R) = (near s R R, s.dir R + 3) := by
  rw [beyondFinger, faceNext, fingerEdge_far_tip s R h, nearEnd_of_pos s h, sub_eq_add_neg]
  rfl

theorem faceNext_below_dir (hR : R ≤ n) {k : ℕ} (h : k < n) :
    faceNext (fingerEdge s R) (kept R (old n (s.pt k)), s.dir k) =
      (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 1) := by
  rw [faceNext_kept s R hR (d := (old n (s.pt k), s.dir k)), s.faceNext_dir h.le]
  · rintro ⟨e | e, -⟩ <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    · have := s.pt_injOn (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) (old_inj.1 e1)
      omega
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [s.dir_zero] at e2
        exact absurd e2 (by decide)
      · exact s.pt_ne hk h.le (old_inj.1 e1)
  · exact not_isCrossed_old s R _ _
  · rw [← s.endImage_dir h.le, s.twistEdge_endImage, s.edge_pt k h.le, s.endImage_back h.le]
    exact not_isCrossed_old s R _ _

theorem faceNext_below_one (hR : R ≤ n) {k : ℕ} (h : k < n) :
    faceNext (fingerEdge s R) (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 1) =
      (kept R (s.copy (k + 1)), s.dir (k + 1) + 2) := by
  rw [faceNext_kept s R hR (d := (old n (s.pt (k + 1)), s.dir (k + 1) + 1)), s.faceNext_left h]
  · rintro ⟨e | e, -⟩ <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    · obtain rfl := s.pt_injOn (Set.mem_Iic.2 h) (Set.mem_Iic.2 le_rfl) (old_inj.1 e1)
      exact TwistSite.self_ne_add _ (by decide) e2.symm
    · exact s.pt_ne (by omega) h (old_inj.1 e1)
  · exact not_isCrossed_old s R _ _
  · rw [s.twistEdge_pt (by omega) h]
    exact not_isCrossed_copy s R h (TwistSite.add_ne_add_of_ne _ (by decide))

theorem faceNext_below_two (hR : R ≤ n) {k : ℕ} (h : k < n) :
    faceNext (fingerEdge s R) (kept R (s.copy (k + 1)), s.dir (k + 1) + 2) =
      (kept R (s.copy k), s.fwd k - 1) := by
  rw [faceNext_kept s R hR (d := (s.copy (k + 1), s.dir (k + 1) + 2))
    (not_isRoot_copy s R (by omega) h _)
    (not_isCrossed_copy s R h (TwistSite.add_ne_add_of_ne _ (by decide))), s.faceNext_copy_two h]
  rw [s.twistEdge_copy_two h]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [s.copy_zero]
    exact not_isCrossed_old s R _ _
  · exact not_isCrossed_copy s R h.le
      (by rw [s.fwd_of_pos hk]; exact TwistSite.self_ne_add _ (by decide))

theorem faceNext_below_three (hR : R ≤ n) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ n) :
    faceNext (fingerEdge s R) (kept R (s.copy k), s.fwd k - 1) =
      (kept R (old n (s.pt k)), s.dir k) := by
  rw [faceNext_kept s R hR (d := (s.copy k, s.fwd k - 1)) (not_isRoot_copy s R h h' _),
    s.faceNext_fwd_sub h h']
  · exact not_isCrossed_copy s R h' (by
      rw [s.fwd_of_pos h, sub_eq_add_neg]; exact TwistSite.add_ne_add_of_ne _ (by decide))
  · rw [show s.fwd k - 1 = s.dir k + 3 by rw [s.fwd_of_pos h, sub_eq_add_neg]; rfl,
      s.twistEdge_copy_three h h']
    exact not_isCrossed_old s R _ _

/-! ### Old corners -/

/-- The new place of a corner of the twisted code on the far side of the copy. -/
def outerCorner (d : Fin (m + n) × ZMod 4) : Fin (m + n + (R + R)) × ZMod 4 :=
  if 1 ≤ place s d.1 ∧ place s d.1 ≤ R ∧
      (d.2 = s.dir (place s d.1) ∨ d.2 = s.dir (place s d.1) + 1) then
    (far s R (place s d.1), d.2)
  else (kept R d.1, d.2)

/-- The new name of an old corner other than the corner `2` at the extra point. -/
def fingerCorner (d : Fin m × ZMod 4) : Fin (m + n + (R + R)) × ZMod 4 :=
  outerCorner s R (s.cornerImage d)

theorem outerCorner_copy {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hR : R ≤ n) {j : ZMod 4}
    (hj : j = s.dir k ∨ j = s.dir k + 1) :
    outerCorner s R (s.copy k, j) = (far s R k, j) := by
  have hp := place_copy s h (h'.trans hR)
  rw [outerCorner, if_pos (by simp [hp, h, h', hj]), hp]

theorem outerCorner_of_not {d : Fin (m + n) × ZMod 4}
    (h : ¬(1 ≤ place s d.1 ∧ place s d.1 ≤ R ∧
      (d.2 = s.dir (place s d.1) ∨ d.2 = s.dir (place s d.1) + 1))) :
    outerCorner s R d = (kept R d.1, d.2) :=
  if_neg h

theorem fingerCorner_dir {k : ℕ} (h' : k ≤ R) (h : 1 ≤ k) (hR : R ≤ n) :
    fingerCorner s R (s.pt k, s.dir k) = beyondFinger s R k := by
  rw [fingerCorner, s.cornerImage_dir (h'.trans hR), s.fwd_of_pos h,
    outerCorner_copy s R h h' hR (.inl rfl), beyondFinger, farEnd_of_pos s h]

theorem fingerCorner_left {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (hR : R ≤ n) :
    fingerCorner s R (s.pt k, s.dir k + 1) = (far s R k, s.dir k + 1) := by
  rw [fingerCorner, s.cornerImage_left h (h'.trans hR), outerCorner_copy s R h h' hR (.inr rfl)]

theorem cornerImage_fst_eq_iff {e : Fin m × ZMod 4} (h3 : e ≠ (p₀, 3)) :
    (s.cornerImage e).1 = old n p₀ ↔ e.1 = p₀ := by
  by_cases h2 : e = (p₀, 2)
  · subst h2
    simp [s.cornerImage_two]
  by_cases hp : 1 ≤ s.pos e.1 ∧ (e.2 = s.dir (s.pos e.1) ∨ e.2 = s.dir (s.pos e.1) + 1)
  · rcases s.pos_eq_zero_or e.1 with h | ⟨h, h', he⟩
    · omega
    rw [TwistSite.cornerImage, if_neg h2, if_neg h3, if_pos hp]
    exact iff_of_false (s.copy_ne_old h h' _) (he ▸ s.pt_ne h h')
  · rw [TwistSite.cornerImage, if_neg h2, if_neg h3, if_neg hp]
    exact old_inj

theorem fingerCorner_fst_eq_iff {e : Fin m × ZMod 4} (h3 : e ≠ (p₀, 3)) :
    (fingerCorner s R e).1 = kept R (old n p₀) ↔ e.1 = p₀ := by
  rw [← cornerImage_fst_eq_iff s h3, fingerCorner, outerCorner]
  split_ifs with h
  · refine iff_of_false (fun e => kept_ne_far s R h.1 h.2.1 _ e.symm) fun he => ?_
    rw [he, place_old] at h
    omega
  · exact kept_inj

theorem mem_fingerMarked {d : Fin (m + n + (R + R)) × ZMod 4} :
    d ∈ fingerMarked s R ↔ ∃ e ∈ P, fingerSource s R d = some e := by
  simp [fingerMarked]

theorem fingerSource_kept (q : Fin (m + n)) (j : ZMod 4) :
    fingerSource s R (kept R q, j) =
      if (q, j) = (old n p₀, 3) ∧ 1 ≤ R then none
      else if 1 ≤ place s q ∧ place s q ≤ R ∧
          (j = s.dir (place s q) + 1 ∨ j = s.dir (place s q) ∧ place s q < R) then none
      else Sum.elim some (fun k => if k < n then none else some (p₀, 2)) (s.kind (q, j)) := by
  simp [fingerSource, kept]

theorem fingerSource_far {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    fingerSource s R (far s R k, j) =
      if j = s.dir k ∨ j = s.dir k + 1 then some (s.pt k, j)
      else if j = s.dir k + 2 ∧ k = 1 then some (p₀, 0)
      else none := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [fingerSource, far_of_pos s R h h']
  simp only [Fin.addCases_right, Fin.addCases_left, Nat.add_sub_cancel,
    add_eq_right]

theorem fingerSource_near {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    fingerSource s R (near s R k, j) =
      if j = s.dir k + 1 ∧ k = 1 then some (p₀, 0)
      else if j = s.dir k + 3 ∧ k = R then some (s.pt k, s.dir k)
      else none := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [fingerSource, near_of_pos s R h h']
  simp only [Fin.addCases_right, Nat.add_sub_cancel, add_eq_right]

/-- A renamed old corner comes from it. -/
theorem fingerSource_fingerCorner {e : Fin m × ZMod 4} (h2 : e ≠ (p₀, 2)) (h3 : e ≠ (p₀, 3)) :
    fingerSource s R (fingerCorner s R e) = some e := by
  rw [fingerCorner, outerCorner]
  have hk := s.kind_cornerImage h2 h3
  split_ifs with h
  · obtain ⟨h1, h', hj⟩ := h
    obtain ⟨hn, hq⟩ := copy_place s (q := (s.cornerImage e).1) h1
    rw [fingerSource_far s R h1 h', if_pos hj]
    have hd : s.cornerImage e = (s.copy (place s (s.cornerImage e).1), (s.cornerImage e).2) :=
      Prod.ext hq.symm rfl
    rw [hd, s.kind_copy h1 hn] at hk
    rw [if_neg, if_neg] at hk
    · exact congrArg some (Sum.inl_injective hk)
    · rcases hj with hj | hj <;> rw [hj]
      exacts [TwistSite.self_ne_add _ (by decide), TwistSite.add_ne_add_of_ne _ (by decide)]
    · rcases hj with hj | hj <;> rw [hj]
      exacts [TwistSite.self_ne_add _ (by decide), TwistSite.add_ne_add_of_ne _ (by decide)]
  · rw [fingerSource_kept, if_neg, if_neg, hk]
    · rfl
    · exact fun hc => h ⟨hc.1, hc.2.1, hc.2.2.symm.imp And.left id⟩
    · rintro ⟨hc, -⟩
      rw [show s.cornerImage e = (old n p₀, 3) from hc, s.kind_three] at hk
      exact Sum.inr_ne_inl hk

theorem fingerEnd_sub_one (d : Fin (m + n) × ZMod 4)
    (hd : 1 ≤ place s d.1 → d.2 ≠ s.dir (place s d.1) + 2) :
    ((fingerEnd s R d).1, (fingerEnd s R d).2 - 1) = outerCorner s R (d.1, d.2 - 1) := by
  have key : ∀ a j : ZMod 4, j - 1 = a + 1 → j = a + 2 := by decide
  by_cases hc : IsCrossed s R d
  · obtain ⟨h, h', hj⟩ := hc
    rw [fingerEnd, if_pos ⟨h, h', hj⟩, outerCorner, if_pos ⟨h, h', .inl (by simp [hj])⟩]
  · rw [fingerEnd_of_not s R hc, outerCorner_of_not s R]
    rintro ⟨h, h', hj | hj⟩
    · exact hc ⟨h, h', sub_eq_iff_eq_add.1 hj⟩
    · exact hd h (key _ _ hj)

theorem endImage_ne_two (d : Fin m × ZMod 4) (h : 1 ≤ place s (s.endImage d).1) :
    (s.endImage d).2 ≠ s.dir (place s (s.endImage d).1) + 2 := by
  rcases s.endImage_cases d with rfl | ⟨k, hk, hk', rfl⟩ | ⟨he, -⟩
  · rw [s.endImage_three] at h ⊢
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h
    · rw [place_copy s hn le_rfl, s.fwd_of_pos hn]
      exact TwistSite.self_ne_add _ (by decide)
  · rw [s.endImage_left hk hk', place_copy s hk hk']
    exact TwistSite.add_ne_add_of_ne _ (by decide)
  · rw [he, place_old] at h
    omega

theorem sub_one_eq (e : Fin m × ZMod 4) :
    faceNext s.twistEdge (s.endImage e) =
      ((s.endImage (edge e)).1, (s.endImage (edge e)).2 - 1) := by
  rw [faceNext, s.twistEdge_endImage]

/-- The corner after a renamed corner is the renamed next one; before the corner `2` at the extra
point it is the last corner of the copy. -/
theorem faceNext_fingerCorner (hR : R ≤ n) {e : Fin m × ZMod 4}
    (hd : ∀ k ≤ n, e ≠ (s.pt k, s.dir k)) (h0 : e ≠ (p₀, 0)) (h3 : e = (p₀, 3) → R < n) :
    (faceNext edge e ≠ (p₀, 2) →
      faceNext (fingerEdge s R) (fingerCorner s R e) = fingerCorner s R (faceNext edge e)) ∧
    (faceNext edge e = (p₀, 2) →
      faceNext (fingerEdge s R) (fingerCorner s R e) = (kept R (s.copy n), s.fwd n - 1)) := by
  have hE : fingerEnd s R (s.endImage e) = fingerCorner s R e := by
    rw [fingerCorner, ← s.endImage_eq_cornerImage hd]
    rcases s.endImage_cases e with rfl | ⟨k, hk, hk', rfl⟩ | ⟨he, -⟩
    · rw [s.endImage_three, fingerEnd, outerCorner, if_neg, if_neg]
      · rintro ⟨-, h', -⟩
        rw [place_copy' s le_rfl] at h'
        exact absurd (h3 rfl) (not_lt.2 h')
      · rintro ⟨-, h', -⟩
        rw [place_copy' s le_rfl] at h'
        exact absurd (h3 rfl) (not_lt.2 h')
    · rw [s.endImage_left hk hk']
      by_cases hkR : k ≤ R
      · rw [fingerEnd_crossed s R hk hkR hR, outerCorner_copy s R hk hkR hR (.inr rfl)]
      · rw [fingerEnd_of_not s R, outerCorner_of_not s R] <;>
          exact fun h => hkR (place_copy s hk hk' ▸ h.2.1)
    · rw [he, fingerEnd_of_not s R (not_isCrossed_old s R _ _), outerCorner_of_not s R]
      simp
  have hroot : ¬IsRoot s R (s.endImage e) := by
    rintro ⟨h, hR1⟩
    rcases s.endImage_cases e with rfl | ⟨k, hk, hk', rfl⟩ | ⟨he, -⟩
    · rw [s.endImage_three] at h
      have hn : 1 ≤ n := hR1.trans hR
      rcases h with h | h <;> exact s.copy_ne_old hn le_rfl _ (Prod.ext_iff.1 h).1
    · rw [s.endImage_left hk hk'] at h
      rcases h with h | h <;> exact s.copy_ne_old hk hk' _ (Prod.ext_iff.1 h).1
    · rw [he] at h
      rcases h with h | h <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ h
      · exact hd n le_rfl (Prod.ext (old_inj.1 e1) e2)
      · exact h0 (Prod.ext (old_inj.1 e1) e2)
  have step : faceNext (fingerEdge s R) (fingerCorner s R e) =
      outerCorner s R (faceNext s.twistEdge (s.endImage e)) := by
    rw [← hE, faceNext, fingerEdge_fingerEnd s R hR hroot, s.twistEdge_endImage,
      fingerEnd_sub_one s R _ (endImage_ne_two s _), sub_one_eq]
  constructor <;> intro h
  · rw [step, s.endImage_eq_cornerImage hd]
    rcases s.faceNext_cornerImage hd with h' | ⟨h', -⟩
    · rw [h']; rfl
    · exact absurd h' h
  · have he : edge e = (p₀, 3) := by
      rw [faceNext] at h
      obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ h
      exact Prod.ext e1 (sub_eq_iff_eq_add.1 e2)
    rw [step, sub_one_eq, he, s.endImage_three, outerCorner_of_not s R]
    rintro ⟨h1, -, hj⟩
    rw [place_copy' s le_rfl] at h1 hj
    rw [s.fwd_of_pos h1] at hj
    have key : ∀ a : ZMod 4, ¬(a - 1 = a ∨ a - 1 = a + 1) := by decide
    exact key _ hj

/-- The corner after a forward corner of an unmarked face. -/
theorem faceNext_fingerCorner_dir (hR : R ≤ n) {k : ℕ} (h : 1 ≤ k) (h' : k < n) (hk : k ≠ R) :
    faceNext (fingerEdge s R) (fingerCorner s R (s.pt k, s.dir k)) =
      fingerCorner s R (faceNext edge (s.pt k, s.dir k)) := by
  rw [s.faceNext_old_dir h'.le]
  by_cases hkR : k < R
  · rw [fingerCorner_dir s R hkR.le h hR, fingerCorner_left s R (by omega) hkR hR,
      faceNext_beyondFinger s R hkR]
  · have hc : ∀ j, ¬IsCrossed s R (s.copy k, j) := fun j hc => by
      have := hc.2.1
      rw [place_copy' s h'.le] at this
      omega
    have hc' : ∀ j, ¬IsCrossed s R (s.copy (k + 1), j) := fun j hc => by
      have := hc.2.1
      rw [place_copy' s h'] at this
      omega
    rw [fingerCorner, s.cornerImage_dir h'.le, outerCorner_of_not s R, fingerCorner,
      s.cornerImage_left (by omega) h', outerCorner_of_not s R,
      faceNext_kept s R hR (d := (s.copy k, s.fwd k)) (not_isRoot_copy s R h h'.le _) (hc _),
      s.faceNext_fwd h']
    · rw [s.twistEdge_fwd h']
      exact hc' _
    · rintro ⟨-, h1, -⟩
      rw [place_copy' s h'] at h1
      omega
    · rintro ⟨-, h1, -⟩
      rw [place_copy' s h'.le] at h1
      omega

/-! ### The marked corners -/

theorem fingerCorner_mem_marked {e : Fin m × ZMod 4} (h2 : e ≠ (p₀, 2)) (h3 : e ≠ (p₀, 3))
    (he : e ∈ P) : fingerCorner s R e ∈ fingerMarked s R :=
  (mem_fingerMarked s R).2 ⟨e, he, fingerSource_fingerCorner s R h2 h3⟩

theorem fingerSource_besideCopy_last (hR : R ≤ n) :
    fingerSource s R (besideCopy s R R) = some (s.pt R, s.dir R) := by
  rw [besideCopy, fingerSource_kept]
  rcases Nat.eq_zero_or_pos R with rfl | h
  · rw [if_neg (fun e => absurd e.2 (by omega)), if_neg (fun e => absurd (e.1.trans e.2.1) (by omega)),
      s.copy_zero, s.fwd_zero, s.kind_three, Sum.elim_inr, if_neg (lt_irrefl n), s.pt_zero,
      s.dir_zero]
  · have hp := place_copy s h hR
    rw [if_neg fun e => s.copy_ne_old h hR _ (Prod.ext_iff.1 e.1).1, s.fwd_of_pos h, hp, if_neg,
      s.kind_copy h hR, if_neg (TwistSite.self_ne_add _ (by decide)),
      if_neg (TwistSite.self_ne_add _ (by decide))]
    · rfl
    · rintro ⟨-, -, e | ⟨-, e⟩⟩
      exacts [TwistSite.self_ne_add _ (by decide) e, lt_irrefl R e]

theorem fingerSource_inFinger_zero :
    fingerSource s R (inFinger s R 0) = some (p₀, 0) := by
  rw [inFinger, near_zero, nearEnd_zero, fingerSource_kept, if_neg, if_neg, s.kind_old, if_neg,
    if_neg, if_neg, if_neg]
  · rfl
  all_goals
    simp [show (0 : ZMod 4) ≠ 3 by decide, show (0 : ZMod 4) ≠ 2 by decide]

/-- The corners of the square past the root of the finger, besides two old ones. -/
theorem fingerSource_root :
    fingerSource s R (kept R (old n (s.pt n)), s.dir n) = some (p₀, 2) ∧
      fingerSource s R (kept R (s.copy n), s.fwd n - 1) = some (p₀, 2) := by
  refine ⟨?_, ?_⟩ <;> rw [fingerSource_kept, if_neg, if_neg]
  · rw [s.kind_dir le_rfl, Sum.elim_inr, if_neg (lt_irrefl n)]
  · simp
  · rintro ⟨e, -⟩
    have h2 : s.dir n = 3 := (Prod.ext_iff.1 e).2
    have key : (0 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 3 := by decide
    rcases s.dir_eq n le_rfl with h | h <;> rw [h] at h2
    exacts [key.1 h2, key.2 h2]
  · rw [s.kind_fwd le_rfl, Sum.elim_inr, if_neg (lt_irrefl n)]
  · rintro ⟨h1, -, hj⟩
    rw [place_copy' s le_rfl] at h1 hj
    rw [s.fwd_of_pos h1] at hj
    have key : ∀ a : ZMod 4, a - 1 ≠ a ∧ a - 1 ≠ a + 1 := by decide
    exact hj.elim (key _).2 fun hj => (key _).1 hj.1
  · rintro ⟨e, -⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [s.copy_zero, s.fwd_zero] at e
      exact absurd (Prod.ext_iff.1 e).2 (show ¬((3 : ZMod 4) - 1 = 3) by decide)
    · exact s.copy_ne_old hn le_rfl _ (Prod.ext_iff.1 e).1

/-- **Each corner of the new code** is a renamed old one, lies below the copy or in one of the
rows, or is one of the two beside the root of the finger. -/
theorem corner_cases (d : Fin (m + n + (R + R)) × ZMod 4) (hR : R ≤ n) :
    (∃ e, e ≠ (p₀, 2) ∧ e ≠ (p₀, 3) ∧ d = fingerCorner s R e) ∨
      (∃ k < n, d = (kept R (old n (s.pt k)), s.dir k) ∨
        d = (kept R (old n (s.pt (k + 1))), s.dir (k + 1) + 1) ∨
        d = (kept R (s.copy (k + 1)), s.dir (k + 1) + 2) ∨
        d = (kept R (s.copy k), s.fwd k - 1)) ∨
      (∃ k ≤ R, d = besideCopy s R k ∨
        k < R ∧ d = (kept R (s.copy (k + 1)), s.dir (k + 1) + 1) ∨
        k < R ∧ d = (near s R (k + 1), s.dir (k + 1) + 2) ∨
        1 ≤ k ∧ d = (near s R k, s.dir k + 3)) ∨
      (∃ k ≤ R, d = inFinger s R k ∨
        k < R ∧ d = (near s R (k + 1), s.dir (k + 1) + 1) ∨
        k < R ∧ d = (far s R (k + 1), s.dir (k + 1) + 2) ∨
        1 ≤ k ∧ d = (far s R k, s.dir k + 3)) ∨
      (d = (kept R (old n (s.pt n)), s.dir n) ∨ d = (kept R (s.copy n), s.fwd n - 1)) := by
  obtain ⟨q, j⟩ := d
  rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', hq⟩
  · rcases s.kind_cases (q, j) with ⟨e, he, hd⟩ | ⟨k, hk, -, hd⟩
    · have h2 : e ≠ (p₀, 2) := by
        rintro rfl
        rw [← hd, s.cornerImage_two, s.kind_three] at he
        exact Sum.inr_ne_inl he
      have h3 : e ≠ (p₀, 3) := by
        rintro rfl
        rw [← hd, s.cornerImage_three] at he
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [s.copy_zero, s.fwd_zero, s.kind_three] at he
          exact Sum.inr_ne_inl he
        · rw [s.fwd_of_pos hn, s.kind_copy hn le_rfl, if_neg (TwistSite.self_ne_add _ (by decide)),
            if_neg (TwistSite.self_ne_add _ (by decide))] at he
          exact s.pt_ne hn le_rfl (Prod.ext_iff.1 (Sum.inl_injective he)).1
      by_cases hmove : 1 ≤ place s q ∧ place s q ≤ R ∧
          (j = s.dir (place s q) ∨ j = s.dir (place s q) + 1)
      · obtain ⟨h1, h', hj⟩ := hmove
        have hq := (copy_place s (q := q) h1).2
        rcases hj with rfl | rfl
        · exact .inr (.inr (.inl ⟨_, h', .inl (by rw [besideCopy, hq, s.fwd_of_pos h1])⟩))
        · obtain ⟨i, hi⟩ : ∃ i, place s q = i + 1 := ⟨place s q - 1, by omega⟩
          exact .inr (.inr (.inl ⟨i, by omega, .inr (.inl ⟨by omega, by rw [← hi, hq]⟩)⟩))
      · refine .inl ⟨e, h2, h3, ?_⟩
        rw [fingerCorner, hd, outerCorner_of_not s R hmove]
    · rcases hk.eq_or_lt with rfl | hlt
      · rcases hd with hd | hd | ⟨h, -⟩ | hd
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
          exact .inr (.inr (.inr (.inr (.inl rfl))))
        · refine .inr (.inr (.inl ⟨0, Nat.zero_le R, .inl ?_⟩))
          obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
          rw [besideCopy, s.copy_zero, s.fwd_zero,
            s.pt_succ_last, s.dir_succ_last]
          rfl
        · exact absurd h (lt_irrefl _)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
          exact .inr (.inr (.inr (.inr (.inr rfl))))
      · refine .inr (.inl ⟨k, hlt, ?_⟩)
        rcases hd with hd | hd | ⟨-, hd⟩ | hd <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hd
        exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr rfl))]
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hne : ∀ c, ((s.pt (i + 1), c) : Fin m × ZMod 4) ≠ (p₀, 2) ∧
        ((s.pt (i + 1), c) : Fin m × ZMod 4) ≠ (p₀, 3) := fun c =>
      ⟨s.pt_ne_extra h (h'.trans hR) _ _, s.pt_ne_extra h (h'.trans hR) _ _⟩
    rcases TwistSite.eq_add_cases (s.dir (i + 1)) j with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl
    · refine .inl ⟨_, (hne (s.dir (i + 1))).1, (hne _).2, ?_⟩
      rw [fingerCorner_dir s R h' h hR, beyondFinger, farEnd_of_pos s h]
    · exact .inr (.inr (.inr (.inl ⟨_, h', .inl (by rw [inFinger, nearEnd_of_pos s h])⟩)))
    · refine .inl ⟨_, (hne (s.dir (i + 1) + 1)).1, (hne _).2, (fingerCorner_left s R h h' hR).symm⟩
    · exact .inr (.inr (.inr (.inl ⟨i, by omega, .inr (.inl ⟨h', rfl⟩)⟩)))
    · exact .inr (.inr (.inr (.inl ⟨i, by omega, .inr (.inr (.inl ⟨h', rfl⟩))⟩)))
    · exact .inr (.inr (.inl ⟨i, by omega, .inr (.inr (.inl ⟨h', rfl⟩))⟩))
    · exact .inr (.inr (.inr (.inl ⟨_, h', .inr (.inr (.inr ⟨h, rfl⟩))⟩)))
    · exact .inr (.inr (.inl ⟨_, h', .inr (.inr (.inr ⟨h, rfl⟩))⟩))

end FloerTheory.BorderedUniqueness
