/-
Cutting a disc of a surface along a chord.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface
import Canon.Lemmas.FurtherNotions.CircleCap.Representative

/-!
# Cutting a disc of a surface

Two discs of a surface joined by an edge come from a chord of one disc.

## Main definitions

* `FurtherNotions.CircleCap.joined`: two discs joined by an edge.

## Main results

* `FurtherNotions.CircleCap.isChord_cut`: the permutations of the slots change by a chord.
-/

universe w u

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List

/-- Two cycles joined by a chord. -/
theorem formPerm_chord {p q b c : ℕ} {u v : List ℕ} (h : (p :: q :: (c :: u ++ b :: v)).Nodup) :
    formPerm (p :: c :: u) * formPerm (q :: b :: v) =
      swap p b * swap q c * swap p q * formPerm (c :: u ++ b :: v) := by
  have join (c : ℕ) (u : List ℕ) (hb : b ∉ c :: u) (hu : (c :: u).Nodup) :
      formPerm (c :: u ++ b :: v) = swap c b * formPerm (c :: u) * formPerm (b :: v) := by
    induction u generalizing c with
    | nil => simp
    | cons e u ih =>
      rw [nodup_cons] at hu
      rw [mem_cons, not_or] at hb
      rw [cons_append, cons_append, formPerm_cons_cons, ← cons_append, ih e hb.2 hu.2,
        formPerm_cons_cons, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_swap_eq_swap_mul,
        swap_apply_right, swap_apply_of_ne_of_ne hb.1 fun e => hb.2 (e ▸ mem_cons_self)]
  simp only [nodup_cons, mem_cons, mem_append, cons_append, not_or, nodup_append] at h
  obtain ⟨⟨h₁, h₂, -, h₃, -⟩, ⟨h₄, h₅, h₆, -⟩, ⟨h₇, h₈, -⟩, h₉, -, h₁₀⟩ := h
  have hb : b ∉ c :: u := by
    rw [mem_cons, not_or]
    exact ⟨Ne.symm h₈, fun hb => h₁₀ b hb b (Or.inl rfl) rfl⟩
  have hq : q ∉ c :: u := by simp [h₄, h₅]
  have key : swap p c * swap q b = swap p b * swap q c * swap p q * swap c b := by
    refine Perm.ext fun x => ?_
    simp only [Perm.mul_apply]
    have n {x y z : ℕ} (h : x ≠ y) (h' : x ≠ z) := swap_apply_of_ne_of_ne h h'
    rcases eq_or_ne x p with rfl | hp
    · rw [n h₁ h₃, n h₂ h₃, swap_apply_left, swap_apply_left, swap_apply_left, n (Ne.symm h₂) h₈]
    rcases eq_or_ne x q with rfl | hq
    · rw [n h₄ h₆, swap_apply_left, swap_apply_right, n h₁ h₂, swap_apply_left,
        n (Ne.symm h₃) (Ne.symm h₈)]
    rcases eq_or_ne x b with rfl | hb'
    · rw [swap_apply_right, swap_apply_right, n (Ne.symm h₁) h₄, n (Ne.symm h₂) (Ne.symm h₄),
        swap_apply_right, n (Ne.symm h₁) h₆]
    rcases eq_or_ne x c with rfl | hc
    · rw [n (Ne.symm h₄) h₈, swap_apply_right, swap_apply_left, n (Ne.symm h₃) (Ne.symm h₆),
        n (Ne.symm h₆) hb'.symm, swap_apply_right]
    rw [n hq hb', n hp hc, n hc hb', n hp hq, n hq hc, n hp hb']
  rw [formPerm_cons_cons, formPerm_cons_cons, join c u hb (nodup_cons.2 ⟨h₇, h₉⟩),
    mul_assoc (swap p c), ← mul_assoc (formPerm (c :: u)), mul_swap_eq_swap_mul,
    formPerm_apply_of_notMem hq, formPerm_apply_of_notMem hb]
  simp only [← mul_assoc, key]

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Two discs joined by an edge. -/
abbrev joined (p q : ℕ) (lp lq : Option L) (A B : List (ℕ × Option L)) (R : CellList α β) :
    CellList α β :=
  edge p q :: disc ((p, lp) :: A) :: disc ((q, lq) :: B) :: R

/-- The slots of two discs joined by an edge. -/
theorem slots_cut_perm {p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β} :
    (joined p q lp lq A B R).slots.Perm (p :: q :: CellList.slots (disc (A ++ B) :: R)) := by
  simp [CellList.slots, word]

variable {p q : ℕ} {lp lq : Option L} {x x' y y' : ℕ × Option L} {A B : List (ℕ × Option L)}
  {R : CellList α β} (h : (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R).IsNodal)

include h

/-- **Two discs joined by an edge** come from a chord of one disc. -/
theorem isChord_cut : IsChord (CellList.next (disc (x :: x' :: A ++ y :: y' :: B) :: R))
    (CellList.opposite (disc (x :: x' :: A ++ y :: y' :: B) :: R))
    (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R).next
    (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R).opposite p q y.1 x.1 := by
  have hs := slots_cut_perm (p := p) (q := q) (lp := lp) (lq := lq) (A := x :: x' :: A)
    (B := y :: y' :: B) (R := R)
  set t : CellList α β := joined p q lp lq (x :: x' :: A) (y :: y' :: B) R with ht
  set l : CellList α β := disc (x :: x' :: A ++ y :: y' :: B) :: R with hl
  have hn := h.nodup_slots
  obtain ⟨hp, hq, hn'⟩ : (p ≠ q ∧ p ∉ l.slots) ∧ q ∉ l.slots ∧ l.slots.Nodup := by
    simpa only [nodup_cons, mem_cons, not_or] using hs.nodup_iff.1 hn
  have ho : l.opposite p = p ∧ l.opposite q = q := by
    have : (p :: q :: (l.map ends).flatten).Nodup := by simpa [ht, hl, ends] using h.nodup_ends
    simp only [nodup_cons, mem_cons, not_or] at this
    exact ⟨CellList.opposite_apply_of_notMem this.1.2, CellList.opposite_apply_of_notMem this.2.1⟩
  have hD : disc (x :: x' :: A ++ y :: y' :: B) ∈ l := by simp [hl]
  have hX : disc ((p, lp) :: x :: x' :: A) ∈ t := by simp [ht]
  have hY : disc ((q, lq) :: y :: y' :: B) ∈ t := by simp [ht]
  have hw : (p :: q :: (x.1 :: x'.1 :: A.map Prod.fst ++ y.1 :: y'.1 :: B.map Prod.fst)).Nodup := by
    refine Nodup.sublist (Sublist.cons_cons _ (Sublist.cons_cons _ ?_)) (hs.nodup_iff.1 hn)
    simp [hl, CellList.slots, word]
  exact
  { next_left := CellList.next_apply_of_notMem hp.2
    next_right := CellList.next_apply_of_notMem hq
    opposite_left := ho.1
    opposite_right := ho.2
    ne := (((Perm.swap x.1 y.1 []).cons q).cons p).nodup_iff.2 (hw.sublist
      (((singleton_sublist.2 (by simp)).cons_cons _).cons_cons _ |>.cons_cons _))
    next_eq := by
      have := formPerm_chord hw
      simp only [ht, hl, CellList.next, nextSlot, map_cons, prod_cons, word, map_nil, formPerm_nil,
        one_mul, map_append, cons_append] at this ⊢
      rw [← mul_assoc, this, mul_assoc]
    opposite_eq := by
      have e : t.opposite = swap p q * l.opposite := by
        simp [ht, hl, CellList.opposite, oppositeEnd, CellItem.flip]
      rw [e, mul_swap_eq_swap_mul, ho.1, ho.2]
    same := (sameCycle_next_iff hn' hD (by simp [word])).2 (by simp [word])
    separate := fun h => by
      have := (sameCycle_next_iff hn hX (by simp [word])).1 h
      rcases mem_cons.1 this with e | e
      · exact hp.1 e.symm
      · exact (nodup_cons.1 (nodup_cons.1 hw).2).1 (mem_append_left _ e)
    next_c_ne := by
      rw [CellList.next_of_infix hn hX (.refl _) (infix_double (A := [(p, lp)]) (C := A) rfl)]
      exact fun e => (nodup_cons.1 hw).1 (by simp [e])
    next_b_ne := by
      rw [CellList.next_of_infix hn hY (.refl _) (infix_double (A := [(q, lq)]) (C := B) rfl)]
      exact fun e => (nodup_cons.1 (nodup_cons.1 hw).2).1 (by simp [e]) }

/-- **Two discs joined by an edge may be merged.** -/
theorem isNodal_merge : CellList.IsNodal (disc (x :: x' :: A ++ y :: y' :: B) :: R) := by
  have hC := isChord_cut h
  have hs := slots_cut_perm (p := p) (q := q) (lp := lp) (lq := lq) (A := x :: x' :: A)
    (B := y :: y' :: B) (R := R)
  set t : CellList α β := joined p q lp lq (x :: x' :: A) (y :: y' :: B) R with ht
  set l : CellList α β := disc (x :: x' :: A ++ y :: y' :: B) :: R with hl
  have hn := h.nodup_slots
  obtain ⟨hp, hq, hn'⟩ : (p ≠ q ∧ p ∉ l.slots) ∧ q ∉ l.slots ∧ l.slots.Nodup := by
    simpa only [nodup_cons, mem_cons, not_or] using hs.nodup_iff.1 hn
  have hR : R.map (mapEnds id) = R := by
    refine (map_congr_left fun x _ => ?_).trans (map_id R)
    cases x <;> rfl
  have hl' : l = [disc (x :: x' :: A ++ y :: y' :: B)] ++ R.map (mapEnds id) := by simp [hR, hl]
  have hne {a : ℕ} (ha : a ∈ l.slots) : a ≠ p ∧ a ≠ q :=
    ⟨fun e => hp.2 (e ▸ ha), fun e => hq (e ▸ ha)⟩
  have hmem {a : ℕ} (ha : a ∈ l.slots) : a ∈ t.slots :=
    hs.mem_iff.2 (mem_cons_of_mem _ (mem_cons_of_mem _ ha))
  have hafter {a : ℕ} (ha : a ∈ l.slots) : l.labelAfter a = t.labelAfter a := by
    obtain ⟨⟨a, v⟩, hz, rfl⟩ := mem_map.1 ha
    obtain ⟨w, hw, hz⟩ := mem_flatMap.1 hz
    rw [CellList.labelAfter_eq hn' hw hz]
    rcases mem_cons.1 hw with rfl | hw
    · rcases mem_append.1 hz with hz | hz
      · exact (CellList.labelAfter_eq hn (x := disc ((p, lp) :: x :: x' :: A)) (by simp [ht])
          (mem_cons_of_mem _ hz)).symm
      · exact (CellList.labelAfter_eq hn (x := disc ((q, lq) :: y :: y' :: B)) (by simp [ht])
          (mem_cons_of_mem _ hz)).symm
    · exact (CellList.labelAfter_eq hn (by simp [ht, hw]) hz).symm
  obtain ⟨hpq, hqp⟩ := h.edge_labels p q (by simp [ht])
  have hbefore {a : ℕ} (ha : a ∈ l.slots) : l.labelBefore a = t.labelBefore a := by
    obtain ⟨z, rfl⟩ := l.next.surjective a
    have hz : z ∈ l.slots := by simpa using CellList.next_symm_mem_of_nodup ha
    rw [CellList.labelBefore_next, hafter hz, ← CellList.labelBefore_next]
    rcases hC.next_cases (hne hz).1 (hne hz).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨-, -, h₂⟩
    · rw [h₁, h₂, ← hqp, ← hC.next_q, CellList.labelBefore_next]
    · rw [h₁, h₂, ← hpq, ← hC.next_p, CellList.labelBefore_next]
    · rw [h₂]
  have hopp {a : ℕ} (ha : a ∈ l.slots) : l.opposite a ∈ l.slots := by
    have h₁ := h.opposite_mem_slots (hmem ha)
    have h₂ := hC.opposite_ne (hne ha).1 (hne ha).2
    rw [hC.opposite_of_ne (hne ha).1 (hne ha).2] at h₁
    simpa [h₂.1, h₂.2] using hs.subset h₁
  have hends : (R.flatMap ends).Perm l.slots := by
    have := h.ends_perm.trans hs
    simpa [ht, ends] using this
  rw [hl']
  refine CellList.IsNodal.collapse (D := [edge p q, disc ((p, lp) :: x :: x' :: A),
    disc ((q, lq) :: y :: y' :: B)]) h (by simp) (by simp) (hl' ▸ hn') ?_ ?_ ?_
  · rwa [map_id, ← hl']
  · intro z hz e he
    have he' := hends.subset (mem_flatMap.2 ⟨z, hz, he⟩)
    rw [← hl']
    exact ⟨hafter he', hbefore he', .refl _ _⟩
  · intro a ha
    rw [← hl'] at ha ⊢
    have hna := CellList.next_mem_of_nodup hn' ha
    refine ⟨hmem ha, hafter ha, hopp hna, ?_⟩
    change ∃ k : ℕ, 0 < k ∧ (t.faceStep ^ k) a = l.faceStep a ∧
      ∀ i, 0 < i → i < k → (t.faceStep ^ i) a ∉ l.slots
    have two {r r' z : ℕ} (h₁ : l.next a = z) (h₂ : t.next a = r) (h₃ : t.opposite r = r')
        (h₄ : t.next r' = z) (h₅ : r' ∉ l.slots) :
        ∃ k : ℕ, 0 < k ∧ (t.faceStep ^ k) a = l.faceStep a ∧
          ∀ i, 0 < i → i < k → (t.faceStep ^ i) a ∉ l.slots := by
      have h₆ : t.faceStep a = r' := by rw [CellList.faceStep, Perm.mul_apply, h₂, h₃]
      refine ⟨2, two_pos, ?_, fun i hi hi' => ?_⟩
      · rw [pow_two, Perm.mul_apply, h₆, CellList.faceStep, CellList.faceStep, Perm.mul_apply,
          Perm.mul_apply, h₄, h₁, hC.opposite_of_ne (h₁ ▸ (hne hna).1) (h₁ ▸ (hne hna).2)]
      · obtain rfl : i = 1 := by omega
        rwa [pow_one, h₆]
    rcases hC.next_cases (hne ha).1 (hne ha).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨-, -, h₂⟩
    · exact two h₁ h₂ hC.opposite_p hC.next_q hq
    · exact two h₁ h₂ hC.opposite_q hC.next_p hp.2
    · refine ⟨1, one_pos, ?_, fun i hi hi' => by omega⟩
      rw [pow_one, CellList.faceStep, CellList.faceStep, Perm.mul_apply, Perm.mul_apply, h₂,
        hC.opposite_of_ne (hne hna).1 (hne hna).2]

end FurtherNotions.CircleCap
