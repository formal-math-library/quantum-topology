/-
Through states read off the components of the smoothing.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Through

/-!
# Through states and the components of the smoothing

On a set closed under the segments of a smoothing the alternating sum of a level is the same at
every level, since a vertical segment keeps the position and a cup or cap takes up two neighbours.
So the cut ends of a component have equal alternating sums at the bottom and at the top.  If no
component has two cut ends on one side, every cut strand then runs from the bottom to a top end
of the same parity and the state is through; the number of the strand shows that it comes back
to its own position, so that closing the cut strands joins no two components.

## Main results

* `Grid.BraidGrid.isThrough_iff`: through states by the components of the partial closure.
* `Grid.BraidGrid.isThrough_iff_closure`: through states by those of the full closure.
* `Grid.BraidGrid.IsThrough.eqvGen_closure_iff`: closing a through state joins nothing.
-/

open Finset Function Relation

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {R : Fin w.length → Bool}

/-- The alternating sum of a set closed under the segments is the same at the two ends of a
partially closed word, on the cut positions. -/
theorem sum_alternating_cut_eq (S : Set (Fin (w.length + 1) × Fin m))
    [DecidablePred (· ∈ S)] (hS : ∀ {x y}, StateJoin w n R x y → (x ∈ S ↔ y ∈ S)) :
    ∑ k ∈ univ.filter (fun k : Fin m => (k : ℕ) < n),
        (if (0, k) ∈ S then (-1 : ℤ) ^ (k : ℕ) else 0) =
      ∑ k ∈ univ.filter (fun k : Fin m => (k : ℕ) < n),
        (if (Fin.last w.length, k) ∈ S then (-1 : ℤ) ^ (k : ℕ) else 0) := by
  let f : Fin (w.length + 1) → Fin m → ℤ := fun s k =>
    if (s, k) ∈ S then (-1 : ℤ) ^ (k : ℕ) else 0
  have hstep : ∀ t : Fin w.length, ∑ k, f t.castSucc k = ∑ k, f t.succ k := fun t => by
    by_cases hR : R t = false
    · exact sum_congr rfl fun k _ => by simp only [f, hS (.vertical t k fun _ => hR)]
    rw [Bool.not_eq_false] at hR
    rw [← sum_sdiff (subset_univ {lo w t, hi w t}),
      ← sum_sdiff (subset_univ ({lo w t, hi w t} : Finset (Fin m)))]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      simp only [f, hS (.vertical t k fun hmem => absurd hmem (mem_sdiff.1 hk).2)]
    · rw [sum_pair (lo_ne_hi w t), sum_pair (lo_ne_hi w t)]
      simp only [f, hS (.lower t hR), hS (.upper t hR), lo_val_add_one, pow_succ]
      split_ifs <;> ring
  have hall : ∀ s, ∑ k, f 0 k = ∑ k, f s k := fun s => by
    induction s using Fin.induction with
    | zero => rfl
    | succ t ih => exact ih.trans (hstep t)
  have h := hall (Fin.last w.length)
  rw [← sum_filter_add_sum_filter_not univ (fun k : Fin m => (k : ℕ) < n),
    ← sum_filter_add_sum_filter_not univ (fun k : Fin m => (k : ℕ) < n) (f (Fin.last _))] at h
  have h2 : ∑ k ∈ univ.filter (fun k : Fin m => ¬ (k : ℕ) < n), f 0 k =
      ∑ k ∈ univ.filter (fun k : Fin m => ¬ (k : ℕ) < n), f (Fin.last _) k :=
    sum_congr rfl fun k hk => by
      simp only [f, hS (.closing k (not_lt.1 (mem_filter.1 hk).2))]
  rwa [h2, add_left_inj] at h

/-- If every component has at most one cut end on a side, a top end is joined to a bottom end of
the same parity. -/
theorem exists_bottom_of_top
    (hb : ∀ k k' : Fin m, (k : ℕ) < n → (k' : ℕ) < n →
      EqvGen (StateJoin w n R) (0, k) (0, k') → k = k')
    (ht : ∀ k k' : Fin m, (k : ℕ) < n → (k' : ℕ) < n →
      EqvGen (StateJoin w n R) (Fin.last w.length, k) (Fin.last w.length, k') → k = k')
    {k' : Fin m} (hk' : (k' : ℕ) < n) :
    ∃ k : Fin m, (k : ℕ) < n ∧ EqvGen (StateJoin w n R) (0, k) (Fin.last w.length, k') ∧
      (-1 : ℤ) ^ (k : ℕ) = (-1) ^ (k' : ℕ) := by
  classical
  let S : Set (Fin (w.length + 1) × Fin m) :=
    {y | EqvGen (StateJoin w n R) (Fin.last w.length, k') y}
  have hS : ∀ {x y}, StateJoin w n R x y → (x ∈ S ↔ y ∈ S) := fun hxy =>
    ⟨fun hx => hx.trans _ _ _ (.rel _ _ hxy),
      fun hy => hy.trans _ _ _ (.symm _ _ (.rel _ _ hxy))⟩
  have h := sum_alternating_cut_eq S hS
  have hself : (Fin.last w.length, k') ∈ S := .refl _
  rw [sum_eq_single k' (fun j hj hne => if_neg fun (hm : (Fin.last w.length, j) ∈ S) =>
      hne (ht k' j hk' (mem_filter.1 hj).2 hm).symm)
    (fun hn => (hn (mem_filter.2 ⟨mem_univ _, hk'⟩)).elim), if_pos hself] at h
  obtain ⟨k, hk, hne⟩ := exists_ne_zero_of_sum_ne_zero
    (h ▸ pow_ne_zero _ (by norm_num) : _ ≠ (0 : ℤ))
  have hmem : ((0 : Fin (w.length + 1)), k) ∈ S := by_contra fun hn => hne (if_neg hn)
  rw [sum_eq_single k (fun j hj hne => if_neg fun (hm : ((0 : Fin (w.length + 1)), j) ∈ S) =>
      hne (hb j k (mem_filter.1 hj).2
      (mem_filter.1 hk).2 ((EqvGen.symm _ _ hm).trans _ _ _ hmem)))
    (fun hn => absurd hk hn), if_pos hmem] at h
  exact ⟨k, (mem_filter.1 hk).2, .symm _ _ hmem, h⟩

namespace IsThroughColouring

variable {c : Fin (w.length + 1) × Fin m → ℤ}

/-- The number of the strand at a cut end is its position. -/
theorem strandIndex_cut (hc : IsThroughColouring w n R c) {k : Fin m} (hk : (k : ℕ) < n)
    {s : Fin (w.length + 1)} (hs : s = 0 ∨ s = Fin.last w.length) :
    strandIndex c (s, k) = k ∧ c (s, k) = 1 := by
  have h : ∀ j : Fin m, (j : ℕ) < n → c (s, j) = 1 := fun j hj => by
    rcases hs with rfl | rfl
    exacts [hc.bottom j hj, hc.top j hj]
  refine ⟨?_, h k hk⟩
  rw [strandIndex, h k hk,
    sum_congr rfl fun j hj => h j ((Fin.lt_def.1 (mem_filter.1 hj).2).trans hk), sum_const,
    nsmul_one, show univ.filter (· < k) = Finset.Iio k by ext; simp, Fin.card_Iio]
  simp

end IsThroughColouring

/-- **A cut strand of a through state ends where it begins.** -/
theorem IsThrough.eq_of_eqvGen (hR : IsThrough w n R) {k k' : Fin m} (hk : (k : ℕ) < n)
    (hk' : (k' : ℕ) < n) {s s' : Fin (w.length + 1)} (hs : s = 0 ∨ s = Fin.last w.length)
    (hs' : s' = 0 ∨ s' = Fin.last w.length)
    (h : EqvGen (StateJoin w n R) (s, k) (s', k')) : k = k' := by
  obtain ⟨c₀, hc₀⟩ := hR
  obtain ⟨c, hc, hreach⟩ := hc₀.exists_reached
  obtain ⟨h1, h2⟩ := hc.strandIndex_cut hk hs
  have h3 := hc.strandIndex_eq (fun x hx => hc.abs_eq_one (hreach x hx)) h (by rw [h2]; norm_num)
  rw [h1, (hc.strandIndex_cut hk' hs').1] at h3
  exact Fin.ext (by exact_mod_cast h3)

/-- **A state is through exactly when no component of the partial closure has two cut ends at
the bottom or two at the top.** -/
theorem isThrough_iff :
    IsThrough w n R ↔
      (∀ k k' : Fin m, (k : ℕ) < n → (k' : ℕ) < n →
        EqvGen (StateJoin w n R) (0, k) (0, k') → k = k') ∧
      ∀ k k' : Fin m, (k : ℕ) < n → (k' : ℕ) < n →
        EqvGen (StateJoin w n R) (Fin.last w.length, k) (Fin.last w.length, k') → k = k' := by
  classical
  refine ⟨fun h => ⟨fun k k' hk hk' => h.eq_of_eqvGen hk hk' (.inl rfl) (.inl rfl),
    fun k k' hk hk' => h.eq_of_eqvGen hk hk' (.inr rfl) (.inr rfl)⟩, fun ⟨hb, ht⟩ => ?_⟩
  -- the colour of a strand alternates with the position, from one at its bottom end
  let P : Fin (w.length + 1) × Fin m → Fin m → Prop := fun x k =>
    (k : ℕ) < n ∧ EqvGen (StateJoin w n R) (0, k) x
  let c : Fin (w.length + 1) × Fin m → ℤ := fun x =>
    if h : ∃ k, P x k then (-1) ^ (h.choose : ℕ) * (-1) ^ (x.2 : ℕ) else 0
  have hpos : ∀ {x k}, P x k → c x = (-1) ^ (k : ℕ) * (-1) ^ (x.2 : ℕ) := fun {x k} hk => by
    have h : ∃ k, P x k := ⟨k, hk⟩
    rw [show c x = _ from dif_pos h, hb _ _ h.choose_spec.1 hk.1
      (h.choose_spec.2.trans _ _ _ (.symm _ _ hk.2))]
  have hneg : ∀ {x}, (¬ ∃ k, P x k) → c x = 0 := fun h => dif_neg h
  have hP : ∀ {x y}, StateJoin w n R x y → ∀ k, P x k ↔ P y k := fun hxy k =>
    ⟨fun h => ⟨h.1, h.2.trans _ _ _ (.rel _ _ hxy)⟩,
      fun h => ⟨h.1, h.2.trans _ _ _ (.symm _ _ (.rel _ _ hxy))⟩⟩
  have hkeep : ∀ {x y}, StateJoin w n R x y → x.2 = y.2 → c x = c y := fun {x y} hxy e => by
    by_cases h : ∃ k, P x k
    · obtain ⟨k, hk⟩ := h
      rw [hpos hk, hpos ((hP hxy k).1 hk), e]
    · rw [hneg h, hneg fun ⟨k, hk⟩ => h ⟨k, (hP hxy k).2 hk⟩]
  have hflip : ∀ {x y}, StateJoin w n R x y → (y.2 : ℕ) = x.2 + 1 → c x + c y = 0 :=
    fun {x y} hxy e => by
      by_cases h : ∃ k, P x k
      · obtain ⟨k, hk⟩ := h
        rw [hpos hk, hpos ((hP hxy k).1 hk), e, pow_succ]
        ring
      · rw [hneg h, hneg fun ⟨k, hk⟩ => h ⟨k, (hP hxy k).2 hk⟩, add_zero]
  refine ⟨c, fun t k hk => hkeep (.vertical t k hk) rfl, fun t h => hflip (.lower t h) rfl,
    fun t h => hflip (.upper t h) rfl, fun k hk => hkeep (.closing k hk) rfl, fun k hk => ?_,
    fun k hk => ?_⟩
  · rw [hpos (show P (0, k) k from ⟨hk, .refl _⟩), ← mul_pow]
    norm_num
  · obtain ⟨j, hj, hjk, hsign⟩ := exists_bottom_of_top hb ht hk
    rw [hpos (show P (Fin.last w.length, k) j from ⟨hj, hjk⟩), hsign, ← mul_pow]
    norm_num

/-- In a through state the bottom end of a cut strand is joined to the top end at its position. -/
theorem IsThrough.eqvGen_top (hR : IsThrough w n R) {k : Fin m} (hk : (k : ℕ) < n) :
    EqvGen (StateJoin w n R) (0, k) (Fin.last w.length, k) := by
  obtain ⟨hb, ht⟩ := isThrough_iff.1 hR
  obtain ⟨j, hj, hjk, -⟩ := exists_bottom_of_top hb ht hk
  obtain rfl := hR.eq_of_eqvGen hj hk (.inl rfl) (.inr rfl) hjk
  exact hjk

/-- The segments of the partial closure are segments of the full one. -/
theorem eqvGen_closure_of_eqvGen {x y : Fin (w.length + 1) × Fin m}
    (h : EqvGen (StateJoin w n R) x y) : EqvGen (StateJoin w 0 R) x y :=
  h.mono fun _ _ hxy => by
    cases hxy with
    | vertical t k hk => exact .vertical t k hk
    | lower t ht => exact .lower t ht
    | upper t ht => exact .upper t ht
    | closing k _ => exact .closing k (Nat.zero_le _)

/-- **Closing the cut strands of a through state joins no two components.** -/
theorem IsThrough.eqvGen_closure_iff (hR : IsThrough w n R) {x y : Fin (w.length + 1) × Fin m} :
    EqvGen (StateJoin w 0 R) x y ↔ EqvGen (StateJoin w n R) x y := by
  refine ⟨fun h => ?_, eqvGen_closure_of_eqvGen⟩
  induction h with
  | rel x y hxy =>
    cases hxy with
    | vertical t k hk => exact .rel _ _ (.vertical t k hk)
    | lower t ht => exact .rel _ _ (.lower t ht)
    | upper t ht => exact .rel _ _ (.upper t ht)
    | closing k _ =>
      rcases lt_or_ge (k : ℕ) n with hk | hk
      exacts [hR.eqvGen_top hk, .rel _ _ (.closing k hk)]
  | refl x => exact .refl x
  | symm x y _ ih => exact ih.symm _ _
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- **A state is through exactly when the bottom cut points lie in different components of the
full closure.** -/
theorem isThrough_iff_closure :
    IsThrough w n R ↔ ∀ k k' : Fin m, (k : ℕ) < n → (k' : ℕ) < n →
      EqvGen (StateJoin w 0 R) (0, k) (0, k') → k = k' := by
  refine ⟨fun h k k' hk hk' e => h.eq_of_eqvGen hk hk' (.inl rfl) (.inl rfl)
    (h.eqvGen_closure_iff.1 e), fun h => isThrough_iff.2 ⟨fun k k' hk hk' e =>
      h k k' hk hk' (eqvGen_closure_of_eqvGen e), fun k k' hk hk' e => h k k' hk hk' ?_⟩⟩
  exact ((EqvGen.rel _ _ (StateJoin.closing k (Nat.zero_le _))).trans _ _ _
    (eqvGen_closure_of_eqvGen e)).trans _ _ _
      (.symm _ _ (.rel _ _ (StateJoin.closing k' (Nat.zero_le _))))

end Grid.BraidGrid
