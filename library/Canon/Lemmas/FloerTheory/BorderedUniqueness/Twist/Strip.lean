/-
The strips from the near side of the finger to the far side.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Counts

/-!
# The strips across the finger

Without a corner at the extra point one domain leads from a generator on the near side of the
finger to the same one on the far side, the strip from their circle to the tip, and none to any
other generator of the far side.

## Main definitions

* `FloerTheory.BorderedUniqueness.fingerStrip`: the strip from the `i`th circle to the tip.

## Main results

* `FloerTheory.BorderedUniqueness.labelCount_near_far`: the count across the finger.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {up : Fin m → Fin (g + 1)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- The corners inside the finger from the `i`th circle to the tip. -/
def fingerStrip (i : ℕ) : Finset (Fin (m + n + (R + R)) × ZMod 4) :=
  (Finset.Icc i R).image (inFinger s R) ∪
    (Finset.Icc i R).image (fun k => (far s R k, s.dir k + 3)) ∪
    (Finset.Ico i R).image (fun k => (near s R (k + 1), s.dir (k + 1) + 1)) ∪
    (Finset.Ico i R).image (fun k => (far s R (k + 1), s.dir (k + 1) + 2))

theorem mem_fingerStrip {i : ℕ} {d : Fin (m + n + (R + R)) × ZMod 4} :
    d ∈ fingerStrip s R i ↔
      ∃ k, i ≤ k ∧ k ≤ R ∧ (d = inFinger s R k ∨ d = (far s R k, s.dir k + 3) ∨
        k < R ∧ d = (near s R (k + 1), s.dir (k + 1) + 1) ∨
        k < R ∧ d = (far s R (k + 1), s.dir (k + 1) + 2)) := by
  simp only [fingerStrip, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ico]
  constructor
  · rintro (((⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
    exacts [⟨k, hk.1, hk.2, .inl rfl⟩, ⟨k, hk.1, hk.2, .inr (.inl rfl)⟩,
      ⟨k, hk.1, hk.2.le, .inr (.inr (.inl ⟨hk.2, rfl⟩))⟩,
      ⟨k, hk.1, hk.2.le, .inr (.inr (.inr ⟨hk.2, rfl⟩))⟩]
  · rintro ⟨k, h, h', rfl | rfl | ⟨h'', rfl⟩ | ⟨h'', rfl⟩⟩
    exacts [.inl (.inl (.inl ⟨k, ⟨h, h'⟩, rfl⟩)), .inl (.inl (.inr ⟨k, ⟨h, h'⟩, rfl⟩)),
      .inl (.inr ⟨k, ⟨h, h''⟩, rfl⟩), .inr ⟨k, ⟨h, h''⟩, rfl⟩]

variable {i : ℕ}

theorem kept_notMem_strip (hi : 1 ≤ i) (q : Fin (m + n)) (j : ZMod 4) :
    (kept R q, j) ∉ fingerStrip s R i := by
  rw [mem_fingerStrip]
  rintro ⟨k, h, h', e | e | ⟨hk, e⟩ | ⟨hk, e⟩⟩
  exacts [kept_ne_near s R (hi.trans h) h' _ (congrArg Prod.fst e),
    kept_ne_far s R (hi.trans h) h' _ (congrArg Prod.fst e),
    kept_ne_near s R (by omega) hk _ (congrArg Prod.fst e),
    kept_ne_far s R (by omega) hk _ (congrArg Prod.fst e)]

theorem near_mem_strip (hi : 1 ≤ i) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    (near s R k, j) ∈ fingerStrip s R i ↔
      i ≤ k ∧ j = s.dir k ∨ i < k ∧ j = s.dir k + 1 := by
  rw [mem_fingerStrip]
  constructor
  · rintro ⟨l, hl, hl', e | e | ⟨hlk, e⟩ | ⟨hlk, e⟩⟩ <;> obtain ⟨e1, rfl⟩ := Prod.mk.injEq .. ▸ e
    · obtain rfl := near_injOn s R ⟨h, h'⟩ ⟨hi.trans hl, hl'⟩ e1
      exact .inl ⟨hl, nearEnd_of_pos s h⟩
    · exact absurd e1.symm (far_ne_near s R (hi.trans hl) hl' h h')
    · obtain rfl := near_injOn s R ⟨h, h'⟩ ⟨by omega, hlk⟩ e1
      exact .inr ⟨by omega, rfl⟩
    · exact absurd e1.symm (far_ne_near s R (by omega) hlk h h')
  · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨k, hk, h', .inl (by rw [inFinger, nearEnd_of_pos s h])⟩
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      exact ⟨l, by omega, by omega, .inr (.inr (.inl ⟨h', rfl⟩))⟩

theorem far_mem_strip (hi : 1 ≤ i) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) (j : ZMod 4) :
    (far s R k, j) ∈ fingerStrip s R i ↔
      i ≤ k ∧ j = s.dir k + 3 ∨ i < k ∧ j = s.dir k + 2 := by
  rw [mem_fingerStrip]
  constructor
  · rintro ⟨l, hl, hl', e | e | ⟨hlk, e⟩ | ⟨hlk, e⟩⟩ <;> obtain ⟨e1, rfl⟩ := Prod.mk.injEq .. ▸ e
    · exact absurd e1 (far_ne_near s R h h' (hi.trans hl) hl')
    · obtain rfl := far_injOn s R ⟨h, h'⟩ ⟨hi.trans hl, hl'⟩ e1
      exact .inl ⟨hl, rfl⟩
    · exact absurd e1 (far_ne_near s R h h' (by omega) hlk)
    · obtain rfl := far_injOn s R ⟨h, h'⟩ ⟨by omega, hlk⟩ e1
      exact .inr ⟨by omega, rfl⟩
  · rintro (⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    · exact ⟨k, hk, h', .inr (.inl rfl)⟩
    · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
      exact ⟨l, by omega, by omega, .inr (.inr (.inr ⟨h', rfl⟩))⟩

/-- The four kinds of corner pattern on the strip. -/
theorem strip_pattern (hi : 1 ≤ i) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    pattern (fingerStrip s R i) (near s R k) = (fun j => decide (i ≤ k ∧ j = s.dir k ∨
        i < k ∧ j = s.dir k + 1)) ∧
      pattern (fingerStrip s R i) (far s R k) = (fun j => decide (i ≤ k ∧ j = s.dir k + 3 ∨
        i < k ∧ j = s.dir k + 2)) := by
  constructor <;> funext j <;> rw [pattern, decide_eq_decide]
  exacts [near_mem_strip s R hi h h' j, far_mem_strip s R hi h h' j]

theorem cornerCount_strip_kept (hi : 1 ≤ i) (q : Fin (m + n)) :
    cornerCount (fingerStrip s R i) (kept R q) = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ => kept_notMem_strip s R hi q j)

theorem cornerCount_strip_side (hi : 1 ≤ i) {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    cornerCount (fingerStrip s R i) (near s R k) =
        (if i = k then 1 else if i < k then 2 else 0) ∧
      cornerCount (fingerStrip s R i) (far s R k) =
        (if i = k then 1 else if i < k then 2 else 0) := by
  have key : ∀ a : ZMod 4, ∀ A B : Bool,
      patternCount (fun j => decide (A ∧ j = a ∨ B ∧ j = a + 1)) =
          (if A then (if B then 2 else 1) else if B then 1 else 0) ∧
        patternCount (fun j => decide (A ∧ j = a + 3 ∨ B ∧ j = a + 2)) =
          (if A then (if B then 2 else 1) else if B then 1 else 0) := by
    unfold patternCount
    decide
  obtain ⟨e1, e2⟩ := strip_pattern s R hi h h'
  obtain ⟨k1, k2⟩ := key (s.dir k) (decide (i ≤ k)) (decide (i < k))
  simp only [decide_eq_true_eq] at k1 k2
  rw [cornerCount_eq_patternCount, cornerCount_eq_patternCount, e1, e2, k1, k2]
  constructor <;> split_ifs <;> omega

section Union

variable (hR : R ≤ n) (hi : 1 ≤ i) (hi' : i ≤ R)

include hR hi hi'

theorem isFaceUnion_strip :
    IsFaceUnion (fingerEdge s R) (fingerMarked s R) (fingerStrip s R i) := by
  have hf : ∀ d ∈ fingerStrip s R i, faceNext (fingerEdge s R) d ∈ fingerStrip s R i := by
    intro d hd
    rw [mem_fingerStrip] at hd ⊢
    obtain ⟨k, h, h', rfl | rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := hd
    · rcases h'.eq_or_lt with rfl | hk
      · exact ⟨k, h, le_rfl, .inr (.inl (faceNext_tip s k (hi.trans h)))⟩
      · exact ⟨k, h, h', .inr (.inr (.inl ⟨hk, faceNext_inFinger s R hR hk⟩))⟩
    · exact ⟨k, h, h', .inl (faceNext_far_three s R (hi.trans h) h')⟩
    · exact ⟨k, h, h', .inr (.inr (.inr ⟨hk, faceNext_near_one s R (by omega) hk⟩))⟩
    · refine ⟨k, h, h', .inr (.inl ?_)⟩
      rw [faceNext_far_two s R hk, farEnd_of_pos s (hi.trans h), sub_eq_add_neg]
      rfl
  refine ⟨fun d => ⟨fun hd => ?_, hf d⟩, fun d hd hm => ?_⟩
  · have himg : (fingerStrip s R i).image (faceNext (fingerEdge s R)) = fingerStrip s R i :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hf)
        (Finset.card_image_of_injective _ (faceNext_injective (fingerEdge_fingerEdge s R hR))).ge
    obtain ⟨d', hd', e⟩ := Finset.mem_image.1 (himg.symm ▸ hd)
    rwa [← faceNext_injective (fingerEdge_fingerEdge s R hR) e]
  · obtain ⟨e, -, he⟩ := (mem_fingerMarked s R).1 hm
    obtain ⟨q, j⟩ := d
    have key : ∀ a : ZMod 4, a ≠ a + 1 ∧ a ≠ a + 3 ∧ a + 1 ≠ a + 3 ∧ a + 3 ≠ a ∧ a + 3 ≠ a + 1 ∧
        a + 3 ≠ a + 2 ∧ a + 2 ≠ a ∧ a + 2 ≠ a + 1 := by decide
    rcases eq_kept_or_finger s R q with ⟨q, rfl⟩ | ⟨k, h, h', rfl | rfl⟩
    · exact kept_notMem_strip s R hi q j hd
    · rw [fingerSource_far s R h h'] at he
      obtain ⟨-, -, -, k4, k5, k6, k7, k8⟩ := key (s.dir k)
      rcases (far_mem_strip s R hi h h' j).1 hd with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · rw [if_neg (not_or.2 ⟨k4, k5⟩), if_neg fun c => k6 c.1] at he
        exact absurd he (by simp)
      · rw [if_neg (not_or.2 ⟨k7, k8⟩), if_neg fun c => by omega] at he
        exact absurd he (by simp)
    · rw [fingerSource_near s R h h'] at he
      obtain ⟨k1, k2, k3, -⟩ := key (s.dir k)
      rcases (near_mem_strip s R hi h h' j).1 hd with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
      · rw [if_neg fun c => k1 c.1, if_neg fun c => k2 c.1] at he
        exact absurd he (by simp)
      · rw [if_neg fun c => by omega, if_neg fun c => k3 c.1] at he
        exact absurd he (by simp)

/-- The strip has no part closed in it but itself. -/
theorem isFacewiseConnected_strip :
    IsFacewiseConnected (fingerEdge s R) (fingerStrip s R i) := by
  refine ⟨⟨inFinger s R R, (mem_fingerStrip s R).2 ⟨R, hi', le_rfl, .inl rfl⟩⟩,
    fun U ⟨hU, hN, hF⟩ ⟨u, hu⟩ => Finset.Subset.antisymm hU fun d hd => ?_⟩
  have hface : ∀ d : Fin (m + n + (R + R)) × ZMod 4,
      ∀ k, i ≤ k → k ≤ R → (d = inFinger s R k ∨ d = (far s R k, s.dir k + 3) ∨
        k < R ∧ d = (near s R (k + 1), s.dir (k + 1) + 1) ∨
        k < R ∧ d = (far s R (k + 1), s.dir (k + 1) + 2)) →
      (d ∈ U ↔ inFinger s R k ∈ U) := by
    rintro d k h h' (rfl | rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩)
    exacts [Iff.rfl, (three_mem_iff s R hF (hi.trans h) h').2,
      (inFinger_mem_iff s R hR hF hk).1, (inFinger_mem_iff s R hR hF hk).2]
  have hnext : ∀ k, i ≤ k → k < R → (inFinger s R k ∈ U ↔ inFinger s R (k + 1) ∈ U) := by
    intro k h hk
    have e : inFinger s R (k + 1) = (near s R (k + 1), s.dir (k + 1)) := by
      rw [inFinger, nearEnd_of_pos s (by omega)]
    rw [← (inFinger_mem_iff s R hR hF hk).1, e]
    constructor <;> intro hu
    · exact hN _ ((near_mem_strip s R hi (by omega) hk _).2 (.inl ⟨by omega, rfl⟩)) (.inl hu)
    · exact hN _ ((near_mem_strip s R hi (by omega) hk _).2 (.inr ⟨by omega, rfl⟩))
        (.inr (by simpa using hu))
  have hall : ∀ t k, t + k = R → i ≤ k → (inFinger s R k ∈ U ↔ inFinger s R R ∈ U) := by
    intro t
    induction t with
    | zero => intro k e _; rw [show k = R by omega]
    | succ t ih => intro k e h; exact (hnext k h (by omega)).trans (ih (k + 1) (by omega) (by omega))
  obtain ⟨k, h, h', hk⟩ := (mem_fingerStrip s R).1 (hU hu)
  obtain ⟨l, hl, hl', hld⟩ := (mem_fingerStrip s R).1 hd
  rw [hface d l hl hl' hld, hall (R - l) l (by omega) hl, ← hall (R - k) k (by omega) h,
    ← hface u k h h' hk]
  exact hu

theorem sum_cornerWeight_strip :
    ∑ d ∈ fingerStrip s R i, cornerWeight (kept R (old n p₀)) (fingerEdge s R) d = 2 := by
  have hR1 : 1 ≤ R := hi.trans hi'
  have ht : (inFinger s R R : Fin (m + n + (R + R)) × ZMod 4) ≠ (far s R R, s.dir R + 3) :=
    fun e => far_ne_near s R hR1 le_rfl hR1 le_rfl (congrArg Prod.fst e).symm
  have hsub : ({inFinger s R R, (far s R R, s.dir R + 3)} : Finset _) ⊆ fingerStrip s R i := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    exact (mem_fingerStrip s R).2 ⟨R, hi', le_rfl, hd.imp_right Or.inl⟩
  have hne : ∀ d ∈ fingerStrip s R i, d.1 ≠ kept R (old n p₀) := fun d hd e => by
    obtain ⟨q, j⟩ := d
    obtain rfl : q = kept R (old n p₀) := e
    exact kept_notMem_strip s R hi _ j hd
  rw [← Finset.sum_subset hsub fun d hd hn => ?_, Finset.sum_pair ht, cornerWeight, cornerWeight,
    faceNext_tip s R hR1, faceNext_far_three s R hR1 le_rfl, faceNext_tip s R hR1, if_pos rfl,
    if_pos rfl, if_neg (hne _ (hsub (Finset.mem_insert_self _ _))),
    if_neg (hne _ (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))]
  · rfl
  rw [cornerWeight, if_neg, if_neg (hne d hd), add_zero]
  intro h2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨k, h, h', hk⟩ := (mem_fingerStrip s R).1 hd
  have hkR : k < R := by
    refine h'.lt_of_ne fun e => ?_
    subst e
    rcases hk with e | e | ⟨hk, -⟩ | ⟨hk, -⟩
    exacts [hn.1 e, hn.2 e, lt_irrefl _ hk, lt_irrefl _ hk]
  have hk1 : 1 ≤ k := hi.trans h
  have e3 : (far s R k, farEnd s k - 1) = (far s R k, s.dir k + 3) := by
    rw [farEnd_of_pos s hk1, sub_eq_add_neg]; rfl
  rcases hk with rfl | rfl | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · rw [faceNext_inFinger s R hR hkR, faceNext_near_one s R (by omega) hkR] at h2
    exact far_ne_near s R (by omega) hkR hk1 h' (congrArg Prod.fst h2)
  · rw [faceNext_far_three s R hk1 h', faceNext_inFinger s R hR hkR] at h2
    exact far_ne_near s R hk1 h' (by omega) hkR (congrArg Prod.fst h2).symm
  · rw [faceNext_near_one s R (by omega) hkR, faceNext_far_two s R hkR] at h2
    exact far_ne_near s R hk1 h' (by omega) hkR (congrArg Prod.fst h2)
  · rw [faceNext_far_two s R hkR, e3, faceNext_far_three s R hk1 h', inFinger] at h2
    exact far_ne_near s R (by omega) hkR hk1 h' (congrArg Prod.fst h2).symm

/-- **The strip is counted** from a generator on the near side to the same one on the far side. -/
theorem isCountedPolygon_strip (hRP : (s.pt R, s.dir R) ∈ P) (hsmall : HasSmallFaces p₀ edge P)
    {z : Finset (Fin m)} (hz : IsBorderedGenerator p₀ low up z) (hiz : s.pt i ∈ z) :
    IsCountedPolygon (kept R (old n p₀)) (fingerEdge s R) (fingerStrip s R i)
      (z.image (sideCrossing s R (near s R))) (z.image (sideCrossing s R (far s R))) := by
  set p' := kept R (old n p₀)
  set S := fingerStrip s R i
  have hS := isFaceUnion_strip s R hR hi hi'
  have hF := fingerEdge_fingerEdge s R hR
  have hcN := fun k (h : 1 ≤ k) (h' : k ≤ R) => (cornerCount_strip_side s R hi h h').1
  have hcF := fun k (h : 1 ≤ k) (h' : k ≤ R) => (cornerCount_strip_side s R hi h h').2
  have hnf : ∀ k j, 1 ≤ k → k ≤ R → 1 ≤ j → j ≤ R → near s R k ≠ far s R j :=
    fun k j a b c d => (far_ne_near s R c d a b).symm
  have hptk : ∀ k, 1 ≤ k → k ≤ R → (s.pt k ∈ z ↔ i = k) := fun k h h' =>
    ⟨fun hk => pt_eq_of_mem s R hz hR hi hi' h h' hiz hk, fun e => e ▸ hiz⟩
  have h3 : ∀ p, cornerCount S p ≠ 3 :=
    (forall_crossing_iff s R).2 ⟨fun q => by rw [cornerCount_strip_kept s R hi]; omega,
      fun k h h' => ⟨by rw [hcF k h h']; split_ifs <;> omega,
        by rw [hcN k h h']; split_ifs <;> omega⟩⟩
  have hsurf : ∀ p, IsSurfacePattern (pattern S p) := by
    refine (forall_crossing_iff s R).2 ⟨fun q j hj => absurd (of_decide_eq_true hj)
      (kept_notMem_strip s R hi q j), fun k h h' => ?_⟩
    have key : ∀ a : ZMod 4, ∀ A B : Bool,
        IsSurfacePattern (fun j => decide (A ∧ j = a + 3 ∨ B ∧ j = a + 2)) ∧
          IsSurfacePattern (fun j => decide (A ∧ j = a ∨ B ∧ j = a + 1)) := by
      unfold IsSurfacePattern
      decide
    obtain ⟨e1, e2⟩ := strip_pattern s R hi h h'
    rw [e1, e2]
    have := key (s.dir k) (decide (i ≤ k)) (decide (i < k))
    simpa only [decide_eq_true_eq] using this
  have hsingle : (Finset.univ.filter fun p => cornerCount S p = 1) =
      {near s R i, far s R i} := by
    ext p
    revert p
    rw [forall_crossing_iff s R]
    refine ⟨fun q => ?_, fun k h h' => ⟨?_, ?_⟩⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
    · rw [cornerCount_strip_kept s R hi]
      exact iff_of_false (by omega) fun e => e.elim (kept_ne_near s R hi hi' q)
        (kept_ne_far s R hi hi' q)
    · rw [hcF k h h']
      refine ⟨fun e => .inr ?_, fun e => ?_⟩
      · split_ifs at e with hk <;> first | omega | rw [hk]
      · rcases e with e | e
        · exact absurd e (far_ne_near s R h h' hi hi')
        · rw [if_pos (far_injOn s R ⟨h, h'⟩ ⟨hi, hi'⟩ e).symm]
    · rw [hcN k h h']
      refine ⟨fun e => .inl ?_, fun e => ?_⟩
      · split_ifs at e with hk <;> first | omega | rw [hk]
      · rcases e with e | e
        · rw [if_pos (near_injOn s R ⟨h, h'⟩ ⟨hi, hi'⟩ e).symm]
        · exact absurd e (hnf k i h h' hi hi')
  have hcard : (Finset.univ.filter fun p => cornerCount S p = 1).card = 2 := by
    rw [hsingle, Finset.card_pair (hnf i i hi hi' hi hi')]
  have hkept : ∀ (side : ℕ → Fin (m + n + (R + R))), IsSide s R side → ∀ q,
      (kept R q ∈ z.image (sideCrossing s R side) ↔
        ∃ p ∈ z, ¬(1 ≤ s.pos p ∧ s.pos p ≤ R) ∧ old n p = q) := fun side hs q => by
    simp only [Finset.mem_image]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [sideCrossing]
    split_ifs with hp
    · exact iff_of_false (fun e => (hs _ hp.1 hp.2).2.2 q e.symm) fun c => c.1 hp
    · simp [hp]
  have hmemN := fun k (h : 1 ≤ k) (h' : k ≤ R) =>
    (side_mem_side_iff s R (isSide_near s R) (x := z) h h' hR).trans (hptk k h h')
  have hmemF := fun k (h : 1 ≤ k) (h' : k ≤ R) =>
    (side_mem_side_iff s R (isSide_far s R) (x := z) h h' hR).trans (hptk k h h')
  have hnotN := fun k (h : 1 ≤ k) (h' : k ≤ R) =>
    side_notMem_other s R (isSide_near s R) hnf (x := z) h h'
  have hnotF := fun k (h : 1 ≤ k) (h' : k ≤ R) =>
    side_notMem_other s R (isSide_far s R) (fun k j a b c d => far_ne_near s R a b c d)
      (x := z) h h'
  refine ⟨(forall_crossing_iff s R).2 ⟨fun q _ => ?_, fun k h h' => ⟨fun _ => ?_, fun _ => ?_⟩⟩,
    fun p _ => h3 p, (forall_crossing_iff s R).2 ⟨fun q _ => ?_, fun k h h' => ⟨fun hm => ?_,
      fun hm => ?_⟩⟩, ?_, kept_notMem_strip s R hi _ _, ?_⟩
  · simp only [S, kept_notMem_strip s R hi, if_false, add_zero, sub_self,
      hkept _ (isSide_far s R), hkept _ (isSide_near s R)]
  · rcases s.dir_eq k (h'.trans hR) with e | e <;>
      simp +decide only [S, far_mem_strip s R hi h h', hmemF k h h', hnotF k h h', e,
        and_false, or_false, false_or, and_true, if_false] <;>
      split_ifs <;> omega
  · rcases s.dir_eq k (h'.trans hR) with e | e <;>
      simp +decide only [S, near_mem_strip s R hi h h', hmemN k h h', hnotN k h h', e,
        and_false, or_false, false_or, and_true, if_false] <;>
      split_ifs <;> omega
  · rw [cornerCount_strip_kept s R hi]
    omega
  · rw [hcF k h h']
    split_ifs <;> omega
  · rw [hcN k h h']
    split_ifs <;> omega
  · rw [GeometricTwist.isEmbeddedDisc_iff hF hS.1]
    refine ⟨?_, hsurf, isFacewiseConnected_strip s R hR hi hi'⟩
    have := two_mul_euler hF (hasSmallFaces_fingerEdge s R hR hRP hsmall) hS hsurf h3
    rw [sum_cornerWeight_strip s R hR hi hi', hcard] at this
    push_cast at this
    linarith
  · rw [if_pos (cornerCount_strip_kept s R hi _), hcard]
    exact .inl rfl

end Union

/-- Without a corner at the extra point a domain across the finger is the strip from the circle
through the point of its first generator. -/
theorem eq_strip_of_counted (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
    {S : Finset (Fin (m + n + (R + R)) × ZMod 4)} {z w : Finset (Fin m)}
    (hz : IsBorderedGenerator p₀ low up z) (hw : IsBorderedGenerator p₀ low up w)
    (hwr : Reached s R w) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ R) (hiz : s.pt i ∈ z)
    (hS : IsFaceUnion (fingerEdge s R) (fingerMarked s R) S)
    (hc : IsCountedPolygon (kept R (old n p₀)) (fingerEdge s R) S
      (z.image (sideCrossing s R (near s R))) (w.image (sideCrossing s R (far s R))))
    (h3 : (kept R (old n p₀), 3) ∉ S) : S = fingerStrip s R i := by
  have hloc := isLocal_of_counted R hc
  obtain ⟨hd, hL, hN0⟩ := levels_near s R hR hRP hS hloc h3
  obtain ⟨he, hM⟩ := levels_far s R hR hRP hS hloc
  obtain ⟨i', hj, hj', hjw⟩ := exists_pt_of_reached s R hwr
  set N := fun k => multiplicity S (inFinger s R k) with hN
  set B := fun k => multiplicity S (besideCopy s R k) with hB
  set F := fun k => multiplicity S (beyondFinger s R k) with hF
  have hd' : ∀ k ≤ R, B k - N k = -(if i ≤ k then 1 else 0) := fun k hk => by
    rw [hd k hk, Finset.sum_sub_distrib, sum_side_self s R (isSide_near s R) hR hz hi hi' hiz hk,
      sum_side_other s R (isSide_near s R)
        (fun k j a b c d => (far_ne_near s R c d a b).symm) w hk, zero_sub]
  have he' : ∀ k ≤ R, F k - N k = F 0 - if i' ≤ k then 1 else 0 := fun k hk => by
    rw [he k hk, Finset.sum_sub_distrib, sum_side_self s R (isSide_far s R) hR hw hj hj' hjw hk,
      sum_side_other s R (isSide_far s R) (fun k j a b c d => far_ne_near s R a b c d) z hk,
      sub_zero]
  have h01 : ∀ d, multiplicity S d = 0 ∨ multiplicity S d = 1 := fun d => by
    unfold multiplicity; split_ifs <;> simp
  have hNR : N R = 1 := by
    have a := hd' R le_rfl
    rw [show B R = 0 from hL, if_pos hi'] at a
    omega
  have hF0 : F 0 = 0 := by
    have b := he' R le_rfl
    rw [show F R = 0 from hM, if_pos hj', hNR] at b
    omega
  have hne3 : ∀ (p : Fin (m + n + (R + R))) (a : ZMod 4), p ≠ kept R (old n p₀) →
      multiplicity S (p, a) + multiplicity S (p, a + 1) + multiplicity S (p, a + 2) +
        multiplicity S (p, a + 3) ≠ 3 := fun p a hp e => by
    refine hc.2.1 p hp ?_
    have key : ∀ a : ZMod 4, ∀ q : ZMod 4 → Bool, patternCount q =
        (if q a then 1 else 0) + (if q (a + 1) then 1 else 0) + (if q (a + 2) then 1 else 0) +
          (if q (a + 3) then 1 else 0) := by
      unfold patternCount
      decide
    rw [cornerCount_eq_patternCount, key a]
    simp only [pattern, decide_eq_true_eq]
    unfold multiplicity at e
    split_ifs at e ⊢ <;> simp_all
  have hnear : ∀ k < R, N (k + 1) + N k + B k + B (k + 1) ≠ 3 := fun k hk => by
    obtain ⟨c0, c1, c2, c3⟩ := near_corners s R hR hS.1 (k := k) hk
    simpa only [hN, hB, c0, c1, c2, c3] using
      hne3 _ (s.dir (k + 1)) fun e => kept_ne_near s R (by omega) hk _ e.symm
  have hfar : ∀ k < R, F (k + 1) + F k + N k + N (k + 1) ≠ 3 := fun k hk => by
    obtain ⟨c0, c1, c2, c3⟩ := far_corners s R hR hS.1 (k := k) hk
    simpa only [hN, hF, c0, c1, c2, c3] using
      hne3 _ (s.dir (k + 1)) fun e => kept_ne_far s R (by omega) hk _ e.symm
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
  have hval : ∀ k ≤ R, (j + 1 ≤ k → N k = 1 ∧ B k = 0) ∧ (k ≤ j → N k = B k) ∧
      (j' + 1 ≤ k → N k = 1 ∧ F k = 0) ∧ (k ≤ j' → N k = F k) := fun k hk => by
    have a := hd' k hk
    have b := he' k hk
    rw [hF0] at b
    have : (N k = 0 ∨ N k = 1) ∧ (B k = 0 ∨ B k = 1) ∧ (F k = 0 ∨ F k = 1) :=
      ⟨h01 _, h01 _, h01 _⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> split_ifs at a b <;> omega
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with h | h | h
    · have := hfar j' (by omega)
      have := hval (j' + 1) (by omega)
      have := hval j' (by omega)
      omega
    · exact h
    · have := hnear j (by omega)
      have := hval (j + 1) (by omega)
      have := hval j (by omega)
      omega
  subst hjj
  have hNj : N j = 0 ∧ B j = 0 ∧ F j = 0 := by
    have := hnear j (by omega)
    have := hval (j + 1) (by omega)
    have := hval j (by omega)
    rcases h01 (inFinger s R j) with h | h
    · have hNj : N j = 0 := h
      omega
    · have hNj : N j = 1 := h
      omega
  have hsub : fingerStrip s R (j + 1) ⊆ S := fun d hd => by
    obtain ⟨k, h, h', rfl | rfl | ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩ := (mem_fingerStrip s R).1 hd
    all_goals have hk1 := multiplicity_eq_one.1 ((hval k h').1 h).1
    exacts [hk1, (three_mem_iff s R hS.1 (by omega) h').2.2 hk1,
      (inFinger_mem_iff s R hR hS.1 hk).1.2 hk1, (inFinger_mem_iff s R hR hS.1 hk).2.2 hk1]
  have hdisc := ((GeometricTwist.isEmbeddedDisc_iff (fingerEdge_fingerEdge s R hR) hS.1).1
    hc.2.2.2.1).2.2
  refine (hdisc.2 _ ⟨hsub, fun d hd hnb => ?_,
    (isFaceUnion_strip s R hR hi hi').1⟩ ⟨inFinger s R R,
      (mem_fingerStrip s R).2 ⟨R, hi', le_rfl, .inl rfl⟩⟩).symm
  obtain ⟨p, a⟩ := d
  rcases eq_kept_or_finger s R p with ⟨q, rfl⟩ | ⟨k, h, h', hp⟩
  · exact hnb.elim (fun e => absurd e (kept_notMem_strip s R hi q _))
      fun e => absurd e (kept_notMem_strip s R hi q _)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hv := hval (l + 1) h'
  have hv' := hval l (by omega)
  rcases hp with rfl | rfl
  · have hjk : j ≤ l := by
      rcases hnb with e | e <;> have := (far_mem_strip s R hi h h' _).1 e <;>
        rcases this with ⟨c, -⟩ | ⟨c, -⟩ <;> omega
    rw [far_mem_strip s R hi h h']
    obtain ⟨c0, c1, c2, c3⟩ := far_corners s R hR hS.1 (k := l) h'
    have hF1 : F l = 0 := by
      rcases hjk.eq_or_lt with e | e
      · exact e ▸ hNj.2.2
      · exact (hv'.2.2.1 e).2
    rcases TwistSite.eq_add_cases (s.dir (l + 1)) a with rfl | rfl | rfl | rfl
    · have := multiplicity_eq_one.2 hd
      simp only [c0, hF] at this hv
      omega
    · have := multiplicity_eq_one.2 hd
      simp only [c1, hF] at this hF1
      omega
    · refine .inr ⟨?_, rfl⟩
      have := multiplicity_eq_one.2 hd
      rcases hjk.eq_or_lt with e | e
      · simp only [c2, hN] at this hNj
        subst e
        omega
      · omega
    · exact .inl ⟨by omega, rfl⟩
  · have hjk : j ≤ l := by
      rcases hnb with e | e <;> have := (near_mem_strip s R hi h h' _).1 e <;>
        rcases this with ⟨c, -⟩ | ⟨c, -⟩ <;> omega
    rw [near_mem_strip s R hi h h']
    obtain ⟨c0, c1, c2, c3⟩ := near_corners s R hR hS.1 (k := l) h'
    have hB1 : B l = 0 := by
      rcases hjk.eq_or_lt with e | e
      · exact e ▸ hNj.2.1
      · exact (hv'.1 e).2
    rcases TwistSite.eq_add_cases (s.dir (l + 1)) a with rfl | rfl | rfl | rfl
    · exact .inl ⟨by omega, rfl⟩
    · refine .inr ⟨?_, rfl⟩
      have := multiplicity_eq_one.2 hd
      rcases hjk.eq_or_lt with e | e
      · simp only [c1, hN] at this hNj
        subst e
        omega
      · omega
    · have := multiplicity_eq_one.2 hd
      simp only [c2, hB] at this hB1
      omega
    · have := multiplicity_eq_one.2 hd
      simp only [c3, hB] at this hv
      omega

/-- **The count across the finger**: one from a generator on the near side to the same one on the
far side, none to the others. -/
theorem labelCount_near_far (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
    (hsmall : HasSmallFaces p₀ edge P) {z w : Finset (Fin m)}
    (hz : IsBorderedGenerator p₀ low up z) (hw : IsBorderedGenerator p₀ low up w)
    (hzr : Reached s R z) (hwr : Reached s R w) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) ∅
        (z.image (sideCrossing s R (near s R))) (w.image (sideCrossing s R (far s R))) =
      if z = w then 1 else 0 := by
  obtain ⟨i, hi, hi', hiz⟩ := exists_pt_of_reached s R hzr
  have hstrip := isCountedPolygon_strip s R hR hi hi' hRP hsmall hz hiz
  have honly : ∀ S : Finset (Fin (m + n + (R + R)) × ZMod 4),
      IsFaceUnion (fingerEdge s R) (fingerMarked s R) S →
      IsCountedPolygon (kept R (old n p₀)) (fingerEdge s R) S
        (z.image (sideCrossing s R (near s R))) (w.image (sideCrossing s R (far s R))) →
      pointLabels (kept R (old n p₀)) S = ∅ → S = fingerStrip s R i ∧ z = w := by
    intro S hS hc hl
    obtain rfl := eq_strip_of_counted s R hR hRP hz hw hwr hi hi' hiz hS hc
      (three_notMem_of_labels R (Finset.notMem_empty _) hl)
    refine ⟨rfl, Finset.image_injective (sideCrossing_injective s R (isSide_far s R)) ?_⟩
    ext p
    by_cases hp : p = kept R (old n p₀)
    · subst hp
      exact iff_of_false (isBorderedGenerator_side s R (isSide_far s R) hz).1
        (isBorderedGenerator_side s R (isSide_far s R) hw).1
    · have e := (hstrip.1 p hp).symm.trans (hc.1 p hp)
      split_ifs at e with a b <;> first | omega | tauto
  split_ifs with hzw
  · subst hzw
    rw [labelCount, Finset.card_eq_one.2 ⟨fingerStrip s R i, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, isFaceUnion_strip s R hR hi hi', hstrip,
        Finset.filter_eq_empty_iff.2 fun j _ => kept_notMem_strip s R hi _ j⟩,
      fun S hS => ?_⟩⟩, Nat.cast_one]
    obtain ⟨-, hu, hc, hl⟩ := Finset.mem_filter.1 hS
    exact (honly S hu hc hl).1
  · rw [labelCount, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS => ?_),
      Nat.cast_zero]
    exact hzw (honly S hS.1 hS.2.1 hS.2.2).2

end FloerTheory.BorderedUniqueness
