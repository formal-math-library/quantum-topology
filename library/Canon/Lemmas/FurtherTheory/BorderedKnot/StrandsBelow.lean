/-
The strands below a row, and a circle that a minimum closes.
-/
import Canon.Lemmas.BorderedKnot.AdaptedRows

/-!
# Strands through a row

A strand that starts below a row runs along the arcs of the row and the pairs of the points above
it, and comes out below at another point.  The product of the bimodule of the row with a type D
structure adapted to the pairs above is adapted to the pairs that these strands make.  A minimum may
also close a circle; then the product is adapted to the other pairs, if it is adapted to any.

## Main results

* `BorderedKnot.DAOperations.crossing_below`, `BorderedKnot.DAOperations.maximum_below`,
  `BorderedKnot.DAOperations.minimum_below`: the pairs below the three kinds of rows.
* `BorderedKnot.positiveCrossing_isAdapted_of_matching`,
  `BorderedKnot.negativeCrossing_isAdapted_of_matching`: crossings, also off the line.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

variable {m k k₂ c : ℕ} {S S₂ : Finset ℕ} {f : ℕ → ℕ} {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}

/-- A chain follows the arcs and the pairs step by step. -/
theorem Chain.reflTransGen {p : ℕ ⊕ ℕ} {u : ℕ} (h : Chain W f p u) :
    Relation.ReflTransGen (fun p q => ∃ s, p = .inr s ∧ q = W (.inr (f s))) p (.inl u) := by
  induction h with
  | out u => rfl
  | turn s u _ ih => exact .head ⟨s, rfl, rfl⟩ ih

namespace DAOperations

variable {A : DAOperations m k S 0 0 ∅}

/-- The strands through a crossing, and the product adapted to them. -/
theorem crossing_below {X : DAOperations m k₂ S₂ m k S} (hX : X.IsAdapted (crossingArcs c))
    (hA : A.IsAdapted (Sum.map f id)) (hB : (X.box A).IsDABimodule) :
    ∃ g, (∀ t, Chain (crossingArcs c) f (crossingArcs c (.inl t)) (g t)) ∧
      (X.box A).IsAdapted (Sum.map g id) :=
  ⟨_, fun _ => .turn _ _ (.out _),
    (isGradedBy_box_crossing hX.1 hA.1 hB).isAdapted_pairs fun p => by
      have h := allowsOccupied_crossingArcs.1 (hX.2 ⟨p.1.1⟩)
      have h' := allowsOccupied_pairs.1 (hA.2 ⟨p.1.2⟩)
      omega⟩

/-- The strands through a maximum, and the product adapted to them. -/
theorem maximum_below (hc : 1 ≤ c) (hcm : c ≤ m + 1) {X : DAOperations (m + 2) k₂ S₂ m k S}
    (hX : X.IsAdapted (maximumArcs c)) (hA : A.IsAdapted (Sum.map f id))
    (hB : (X.box A).IsDABimodule) :
    ∃ g, (∀ t, Chain (maximumArcs c) f (maximumArcs c (.inl t)) (g t)) ∧
      (X.box A).IsAdapted (Sum.map g id) := by
  refine ⟨_, fun t => ?_, (isGradedBy_box_maximum hc hcm hX.1 hA.1 hB).isAdapted_pairs fun p => by
    have h := (allowsOccupied_maximumArcs hc hcm).1 (hX.2 ⟨p.1.1⟩)
    have h' := allowsOccupied_pairs.1 (hA.2 ⟨p.1.2⟩)
    omega⟩
  by_cases h : t = c
  · simpa [maximumArcs, maximumPairing, h] using Chain.out _
  by_cases h' : t = c + 1
  · simpa [maximumArcs, maximumPairing, h'] using Chain.out _
  rw [show maximumArcs c (.inl t) = .inr (dropEnds c t) by simp [maximumArcs, h, h', dropEnds],
    maximumPairing, if_neg h, if_neg h']
  exact .turn _ _ (.out _)

/-- A bimodule of a minimum below a type D structure whose pairing joins the two ends of the
minimum is adapted to the other pairs, if it is adapted to any. -/
theorem isGradedBy_box_circle (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    {X : DAOperations (m - 2) k₂ S₂ m k S} (hX : X.IsGradedBy (minimumArcs c))
    (hA : A.IsGradedBy (Sum.map f id)) (hf : f c = c + 1) (hB : (X.box A).IsDABimodule) {g : ℕ → ℕ}
    (hg : (X.box A).IsGradedBy (Sum.map g id)) :
    (X.box A).IsGradedBy (Sum.map (minimumPairing c f) id) := by
  obtain ⟨hWX, -, gX, hX1, hX2, hX3⟩ := hX
  obtain ⟨hm, γ, hA1, hA2, hA3⟩ := exists_pairing_grading hA
  have hc0 : c ∈ Finset.Icc 1 m := Finset.mem_Icc.2 ⟨hc, by omega⟩
  have hf' : f (c + 1) = c := by rw [← hf, (pairing_spec hm hc0).2.1]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hne : ∀ t ∈ Finset.Icc 1 n, f (shiftUp c t) ∈ Finset.Icc 1 (n + 2) ∧
      f (shiftUp c t) ≠ c ∧ f (shiftUp c t) ≠ c + 1 := fun t ht => by
    obtain ⟨h1, h2, -⟩ := pairing_spec hm (shiftUp_mem_Icc (c := c) ht)
    refine ⟨h1, fun e => (shiftUp_ne c t).2 ?_, fun e => (shiftUp_ne c t).1 ?_⟩
    · rw [← h2, e, hf]
    · rw [← h2, e, hf']
  have hup : ∀ t ∈ Finset.Icc 1 n, minimumPairing c f t ∈ Finset.Icc 1 n ∧
      shiftUp c (minimumPairing c f t) = f (shiftUp c t) := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hne t ht
    rw [minimumPairing, if_neg h2, if_neg h3]
    exact ⟨dropEnds_mem_Icc hc (by omega) h1 h2 h3, shiftUp_dropEnds h2 h3⟩
  have hW : IsOrientedMatching n S₂ 0 ∅ (Sum.map (minimumPairing c f) id) := by
    obtain ⟨-, hS⟩ := minimum_upward hc hcm hWX
    refine pairing_isOrientedMatching fun t ht => ?_
    obtain ⟨h1, h2⟩ := hup t ht
    obtain ⟨-, g2, g3, g4⟩ := pairing_spec hm (shiftUp_mem_Icc (c := c) ht)
    refine ⟨h1, ?_, fun e => g3 ?_, ?_⟩
    · have := congrArg (dropEnds c) ((hup _ h1).2.trans ((congrArg f h2).trans g2))
      rwa [dropEnds_shiftUp, dropEnds_shiftUp] at this
    · rw [← h2, e]
    · rw [hS t ht, hS _ h1, h2, g4]
  by_cases hn : n = 0
  · subst hn
    obtain ⟨-, hM, gr, -, hg2, -⟩ := hg
    refine ⟨hW, hM, gr, fun x p hp => ?_, hg2, fun x as y b hb p hp => ?_⟩ <;>
      simp [boundaryPoints] at hp
  refine isGradedBy_of_halves hB hW (fun g t => gX g.1.1 (Sum.inl t) + γ g.1.2 (shiftUp c t) / 2 +
    if t = 1 then gX g.1.1 (Sum.inr c) + γ g.1.2 c else 0) (fun g => ?_) fun g as h b hb t ht => ?_
  · show X.alexander g.1.1 + A.alexander g.1.2 = _
    have hz : gX g.1.1 (Sum.inr (c + 1)) = gX g.1.1 (Sum.inr c) := by
      simpa [minimumArcs] using hX1 g.1.1 _ (Finset.inr_mem_disjSum.2 hc0)
    have hγ : γ g.1.2 (c + 1) = γ g.1.2 c := by rw [← hf, hA1 g.1.2 c hc0]
    have e1 : ∑ t ∈ Finset.Icc 1 n, gX g.1.1 (Sum.inl t) =
        ∑ t ∈ Finset.Icc 1 n, gX g.1.1 (Sum.inr (shiftUp c t)) :=
      Finset.sum_congr rfl fun t ht => (hX1 g.1.1 _ (Finset.inl_mem_disjSum.2 ht)).symm
    rw [hX2, hA2]
    simp only [boundaryPoints, Finset.sum_disjSum, Finset.sum_add_distrib, Nat.add_sub_cancel]
    rw [sum_shiftUp hc (by omega) (γ g.1.2),
      sum_shiftUp hc (by omega) fun s => gX g.1.1 (Sum.inr s), ← e1, Finset.sum_ite_eq',
      if_pos (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩), hz, hγ, ← Finset.sum_div]
    ring
  · obtain ⟨steps, -, hp, hx⟩ := exists_steps_of_box hb
    obtain ⟨ht', he⟩ := hup t ht
    have e1 := hX3 _ _ _ b hx (Sum.inl t) (Finset.inl_mem_disjSum.2 ht)
    have e2 := hX3 _ _ _ b hx (Sum.inl (minimumPairing c f t)) (Finset.inl_mem_disjSum.2 ht')
    have e3 := hA3 steps _ _ hp _ (shiftUp_mem_Icc (c := c) ht)
    have e4 := hX3 _ _ _ b hx (Sum.inr c) (Finset.inr_mem_disjSum.2 hc0)
    have e5 := hA3 steps _ _ hp _ hc0
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero, he, hf,
      if_true] at e1 e2 e4 e5
    have hK : gX g.1.1 (Sum.inr c) + γ g.1.2 c = gX h.1.1 (Sum.inr c) + γ h.1.2 c := by linarith
    simp only [he, hA1 _ _ (shiftUp_mem_Icc (c := c) ht), hK]
    linarith

/-- The strands through a minimum, and the product adapted to them, if it is adapted to any
pairs. -/
theorem minimum_below (hc : 1 ≤ c) (hcm : c + 1 ≤ m) {X : DAOperations (m - 2) k₂ S₂ m k S}
    (hX : X.IsAdapted (minimumArcs c)) (hA : A.IsAdapted (Sum.map f id))
    (hB : (X.box A).IsDABimodule) {g : ℕ → ℕ} (hg : (X.box A).IsAdapted (Sum.map g id)) :
    ∃ g, (∀ t ∈ Finset.Icc 1 (m - 2), Chain (minimumArcs c) f (minimumArcs c (.inl t)) (g t)) ∧
      (X.box A).IsAdapted (Sum.map g id) := by
  refine ⟨minimumPairing c f, fun t ht => .turn _ _ ?_, ?_⟩
  · have hout : ∀ s, s ≠ c → s ≠ c + 1 →
        Chain (minimumArcs c) f (minimumArcs c (.inr s)) (dropEnds c s) := fun s h h' => by
      simp only [minimumArcs, Sum.elim_inr, h, h', if_false]
      exact .out _
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    obtain ⟨-, a2, a3, -⟩ := pairing_spec hA.1.1 (Finset.mem_Icc.2 ⟨hc, (by omega : c ≤ n + 2)⟩)
    obtain ⟨-, b2, b3, -⟩ := pairing_spec hA.1.1 (Finset.mem_Icc.2 ⟨(by omega : 1 ≤ c + 1), hcm⟩)
    obtain ⟨-, d2, -⟩ := pairing_spec hA.1.1 (shiftUp_mem_Icc (c := c) ht)
    obtain ⟨n1, n2⟩ := shiftUp_ne c t
    change Chain _ _ (minimumArcs c (.inr (f (shiftUp c t)))) _
    unfold minimumPairing
    by_cases h : f (shiftUp c t) = c
    · rw [if_pos h, h, show minimumArcs c (.inr c) = .inr (c + 1) by simp [minimumArcs]]
      exact .turn _ _ (hout _ (fun e => n2 (by rw [← d2, h, ← b2, e])) b3)
    by_cases h' : f (shiftUp c t) = c + 1
    · rw [if_neg h, if_pos h', h', show minimumArcs c (.inr (c + 1)) = .inr c by simp [minimumArcs]]
      exact .turn _ _ (hout _ a3 fun e => n1 (by rw [← d2, h', ← e, a2]))
    · rw [if_neg h, if_neg h']
      exact hout _ h h'
  · refine IsGradedBy.isAdapted_pairs ?_ fun p => allowsOccupied_pairs.1 (hg.2 ⟨p⟩)
    by_cases hf : f c = c + 1
    · exact isGradedBy_box_circle hc hcm hX.1 hA.1 hf hB hg.1
    · exact isGradedBy_box_minimum hc hcm hX.1 hA.1 hf hB

end DAOperations

/-- A bimodule without generators is adapted to every oriented matching. -/
theorem DAOperations.isAdapted_of_isEmpty {m₂ : ℕ} {X : DAOperations m₂ k₂ S₂ m k S}
    (h : IsEmpty X.Gen) (hW : IsOrientedMatching m₂ S₂ m S W) : X.IsAdapted W :=
  ⟨⟨hW, isEmptyElim, fun _ _ => 0, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    fun h' => (not_isEmpty_iff.2 h' h).elim⟩

/-- A crossing has no partial Kauffman states off the line. -/
theorem isEmpty_crossingState (h : ¬ (1 ≤ c ∧ c + 1 ≤ m)) : IsEmpty (CrossingState m k c) :=
  ⟨fun g => h g.2.1⟩

/-- A positive crossing is adapted to its arcs wherever they match the points around it. -/
theorem positiveCrossing_isAdapted_of_matching
    (hW : IsOrientedMatching m (S.image (Equiv.swap c (c + 1))) m S (crossingArcs c)) :
    (positiveCrossing m k S c).IsAdapted (crossingArcs c) := by
  by_cases h : 1 ≤ c ∧ c + 1 ≤ m
  · exact positiveCrossing_isAdapted h.1 h.2
  · exact isAdapted_of_isEmpty (isEmpty_crossingState h) hW

/-- A negative crossing is adapted to its arcs wherever they match the points around it. -/
theorem negativeCrossing_isAdapted_of_matching
    (hW : IsOrientedMatching m (S.image (Equiv.swap c (c + 1))) m S (crossingArcs c)) :
    (negativeCrossing m k S c).IsAdapted (crossingArcs c) := by
  by_cases h : 1 ≤ c ∧ c + 1 ≤ m
  · exact negativeCrossing_isAdapted h.1 h.2
  · exact isAdapted_of_isEmpty (isEmpty_crossingState h) hW

/-- The ends of a maximum lie on the line below it if its arcs match the points around it. -/
theorem maximum_range_of_matching (hW : IsOrientedMatching (m + 2) S₂ m S (maximumArcs c)) :
    1 ≤ c ∧ c ≤ m + 1 := by
  have h : ∀ t, 1 ≤ t → t ≤ m + 2 → maximumArcs c (.inl t) ∈ boundaryPoints (m + 2) m :=
    fun t h h' => (hW _ (Finset.inl_mem_disjSum.2 (Finset.mem_Icc.2 ⟨h, h'⟩))).1
  have h1 := h 1 le_rfl (by omega)
  have h2 := h (m + 2) (by omega) le_rfl
  have h3 := h (m + 1) (by omega) (by omega)
  simp only [maximumArcs, Sum.elim_inl, boundaryPoints] at h1 h2 h3
  split_ifs at h1 h2 h3 <;> simp at h1 h2 h3 <;> omega

/-- The ends of a minimum lie on the line above it if its arcs match the points around it. -/
theorem minimum_range_of_matching (hm : m ≠ 0)
    (hW : IsOrientedMatching (m - 2) S₂ m S (minimumArcs c)) : 1 ≤ c ∧ c + 1 ≤ m := by
  have h : ∀ t, 1 ≤ t → t ≤ m → minimumArcs c (.inr t) ∈ boundaryPoints (m - 2) m :=
    fun t h h' => (hW _ (Finset.inr_mem_disjSum.2 (Finset.mem_Icc.2 ⟨h, h'⟩))).1
  have h1 := h 1 le_rfl (by omega)
  have h2 := h m (by omega) le_rfl
  simp only [minimumArcs, Sum.elim_inr, boundaryPoints] at h1 h2
  split_ifs at h1 h2 <;> simp at h1 h2 <;> omega

end BorderedKnot
