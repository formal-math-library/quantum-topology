/-
The pieces into which the dual cellulation cuts a tetrahedron, in barycentric coordinates.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTables
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pieces of a tetrahedron in its dual cellulation

In barycentric coordinates the two vertices dual to a tetrahedron lie on the segment between the
midpoints of two opposite edges. A piece has one of them as its first corner and, as the others,
the barycentres of a nested chain: the whole tetrahedron or one of the two faces next to that
vertex, an edge in it and a vertex on the edge. The point determines the coordinates in a piece
and, where a coordinate is not zero, the corner; and every point is in a piece.

## Main definitions

* `LatticeConjectures.DualCellulation.axisPoint`: the two vertices dual to the tetrahedron.
* `LatticeConjectures.DualCellulation.chainPoint`: the combinations of the barycentres of a
  chain, in any set of vertices.
* `LatticeConjectures.DualCellulation.IsPiece`: the corners of a piece.
* `LatticeConjectures.DualCellulation.piecePoint`: the point with given coordinates in a piece.

## Main results

* `LatticeConjectures.DualCellulation.chainPoint_eq`: a combination determines its weights and
  the members of the chain with positive weight.
* `LatticeConjectures.DualCellulation.IsPiece.eq_of_piecePoint_eq`: the point determines the
  coordinates and the corners that count.
* `LatticeConjectures.DualCellulation.exists_piecePoint_eq`: the pieces cover the tetrahedron.
-/

open Finset

noncomputable section

namespace LatticeConjectures.DualCellulation

/-- The upper (`s = true`) or lower vertex dual to a tetrahedron: weight `3/8` on the two vertices
opposite to the faces at the other vertex, `1/8` on the others. -/
def axisPoint (pos s : Bool) (i : Fin 4) : ℝ :=
  if isOut pos i = s then 1 / 8 else 3 / 8

/-- The corners of a piece at the vertex `s`: the whole tetrahedron with an edge that joins the two
classes of vertices, or a face at that vertex with any edge of it, and a vertex on the edge. -/
structure IsPiece (pos s : Bool) (E M : Finset (Fin 4)) (w : Fin 4) : Prop where
  card_edge : M.card = 2
  mem_edge : w ∈ M
  edge_subset : M ⊆ E
  face : (E = univ ∧ ∀ b, ∃ i ∈ M, isOut pos i = b) ∨ ∃ j, isOut pos j = s ∧ E = univ.erase j

variable {ι : Type*} [DecidableEq ι]

/-- A chain: three or more vertices, two of them, and one of the two. -/
structure IsChain (E M : Finset ι) (w : ι) : Prop where
  three_le_card : 3 ≤ E.card
  edge_subset : M ⊆ E
  card_edge : M.card = 2
  mem_edge : w ∈ M

/-- The combination of the barycentres of a chain. -/
def chainPoint (E M : Finset ι) (w : ι) (t : Fin 4 → ℝ) (i : ι) : ℝ :=
  (if i ∈ E then t 1 / E.card else 0) + (if i ∈ M then t 2 / 2 else 0) + if i = w then t 3 else 0

/-- The point with coordinates `t` in a piece. -/
def piecePoint (pos s : Bool) (E M : Finset (Fin 4)) (w : Fin 4) (t : Fin 4 → ℝ) (i : Fin 4) :
    ℝ :=
  t 0 * axisPoint pos s i + chainPoint E M w t i

/-- The barycentric coordinates of a dual vertex sum to one. -/
theorem sum_axisPoint : ∀ pos s, ∑ i, axisPoint pos s i = 1 := by
  intro pos s
  cases pos <;> cases s <;> simp [axisPoint, isOut, Fin.sum_univ_four] <;> norm_num

/-- Two of the four vertices are in either class. -/
theorem exists_pair_class : ∀ pos b, ∃ i i', i ≠ i' ∧ isOut pos i = b ∧ isOut pos i' = b ∧
    ∀ k, isOut pos k = b → k = i ∨ k = i' := by
  decide

/-- The chain point depends on the entries of positive weight alone. -/
theorem chainPoint_congr {F F' P P' : Finset ι} {c c' : ι}
    {t : Fin 4 → ℝ} (hF : t 1 ≠ 0 → F = F') (hP : t 2 ≠ 0 → P = P') (hc : t 3 ≠ 0 → c = c') :
    chainPoint F P c t = chainPoint F' P' c' t := by
  funext a
  simp only [chainPoint]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases h : t 1 = 0
    · simp [h]
    · rw [hF h]
  · by_cases h : t 2 = 0
    · simp [h]
    · rw [hP h]
  · by_cases h : t 3 = 0
    · simp [h]
    · rw [hc h]

section Chain

variable {E M E' M' : Finset ι} {w w' : ι} {t t' : Fin 4 → ℝ}

/-- The sum of a chain point over vertices that include the chain. -/
theorem IsChain.sum_chainPoint (h : IsChain E M w) {s : Finset ι} (hs : E ⊆ s) (t : Fin 4 → ℝ) :
    ∑ i ∈ s, chainPoint E M w t i = t 1 + t 2 + t 3 := by
  have hc : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.three_le_card; omega)
  simp only [chainPoint, sum_add_distrib, sum_ite_mem, sum_ite_eq', inter_eq_right.2 hs,
    inter_eq_right.2 (h.edge_subset.trans hs), hs (h.edge_subset h.mem_edge), if_true, sum_const,
    h.card_edge, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The third level of a chain is below the second, and that below the first. -/
theorem IsChain.chain_le (h : IsChain E M w) (ht : ∀ i, 0 ≤ t i) (i : ι) :
    0 ≤ chainPoint E M w t i ∧
      chainPoint E M w t i ≤ t 1 / E.card + t 2 / 2 + t 3 ∧
      (i ≠ w → chainPoint E M w t i ≤ t 1 / E.card + t 2 / 2) ∧
      (i ∉ M → chainPoint E M w t i ≤ t 1 / E.card) := by
  have h1 : 0 ≤ t 1 / E.card := div_nonneg (ht 1) (Nat.cast_nonneg _)
  have h2 : 0 ≤ t 2 / 2 := div_nonneg (ht 2) zero_le_two
  have h3 := ht 3
  have hw : i = w → i ∈ M := fun e => e ▸ h.mem_edge
  simp only [chainPoint]
  split_ifs <;> refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    first | linarith | (exfalso; tauto)

/-- The values of a chain point on its corners. -/
theorem IsChain.chain_values (h : IsChain E M w) :
    chainPoint E M w t w = t 1 / E.card + t 2 / 2 + t 3 ∧
      (∃ m ∈ M, m ≠ w ∧ chainPoint E M w t m = t 1 / E.card + t 2 / 2) ∧
      ∃ n ∈ E, n ∉ M ∧ chainPoint E M w t n = t 1 / E.card := by
  obtain ⟨m, hm, hne⟩ := exists_mem_ne (show 1 < M.card by rw [h.card_edge]; norm_num) w
  obtain ⟨n, hn, hn'⟩ := exists_mem_notMem_of_card_lt_card (s := M) (t := E)
    (by have := h.three_le_card; have := h.card_edge; omega)
  have hnw : n ≠ w := fun e => hn' (e ▸ h.mem_edge)
  exact ⟨by simp [chainPoint, h.edge_subset h.mem_edge, h.mem_edge],
    ⟨m, hm, hne, by simp [chainPoint, h.edge_subset hm, hm, hne]⟩,
    n, hn, hn', by simp [chainPoint, hn, hn', hnw]⟩

/-- The levels of one chain with the point of another are at most the levels of the other. -/
theorem IsChain.levels_le (h : IsChain E M w) (h' : IsChain E' M' w') (ht : ∀ i, 0 ≤ t i)
    (ht' : ∀ i, 0 ≤ t' i) (e : chainPoint E M w t = chainPoint E' M' w' t') :
    t 1 / E.card + t 2 / 2 + t 3 ≤ t' 1 / E'.card + t' 2 / 2 + t' 3 ∧
      t 1 / E.card + t 2 / 2 ≤ t' 1 / E'.card + t' 2 / 2 ∧
      t 1 / E.card ≤ t' 1 / E'.card := by
  obtain ⟨hw, ⟨m, hm, hmw, hmv⟩, n, hn, hnM, hnv⟩ := h.chain_values (t := t)
  have u := fun i => h'.chain_le ht' i
  simp only [← e] at u
  have h2 : 0 ≤ t 2 / 2 := div_nonneg (ht 2) zero_le_two
  have h3 := ht 3
  refine ⟨by linarith [(u w).2.1], ?_, ?_⟩
  · by_cases hw' : w = w'
    · linarith [(u m).2.2.1 (hw' ▸ hmw)]
    · linarith [(u w).2.2.1 hw']
  · obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (t := {w, m, n}) (s := M') (by
      rw [h'.card_edge, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
        simp [hmw.symm, ne_of_mem_of_not_mem hm hnM, ne_of_mem_of_not_mem h.mem_edge hnM])
    have := (u i).2.2.2 hi'
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> linarith

/-- **A chain point determines the weights and the members that count.** -/
theorem chainPoint_eq (hE : 3 ≤ E.card) (hME : M ⊆ E) (hM : M.card = 2) (hw : w ∈ M)
    (hE' : 3 ≤ E'.card) (hME' : M' ⊆ E') (hM' : M'.card = 2) (hw' : w' ∈ M')
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ t' i) (e : chainPoint E M w t = chainPoint E' M' w' t') :
    t 1 = t' 1 ∧ t 2 = t' 2 ∧ t 3 = t' 3 ∧
      (0 < t 1 → E = E') ∧ (0 < t 2 → M = M') ∧ (0 < t 3 → w = w') := by
  have h : IsChain E M w := ⟨hE, hME, hM, hw⟩
  have h' : IsChain E' M' w' := ⟨hE', hME', hM', hw'⟩
  obtain ⟨a1, a2, a3⟩ := h.levels_le h' ht ht' e
  obtain ⟨b1, b2, b3⟩ := h'.levels_le h ht' ht e.symm
  have hs := congrArg (fun z : ι → ℝ => ∑ i ∈ E ∪ E', z i) e
  simp only [h.sum_chainPoint subset_union_left, h'.sum_chainPoint subset_union_right] at hs
  have e3 : t 3 = t' 3 := by linarith
  have e2 : t 2 = t' 2 := by linarith
  have e1 : t 1 = t' 1 := by linarith
  refine ⟨e1, e2, e3, fun pos1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have key : ∀ {E M w} {t : Fin 4 → ℝ}, IsChain E M w → (∀ i, 0 ≤ t i) → 0 < t 1 →
        ∀ i : ι, i ∈ E ↔ 0 < chainPoint E M w t i := by
      intro E M w t h ht h1 i
      have hc : (0 : ℝ) < E.card := Nat.cast_pos.2 (by have := h.three_le_card; omega)
      have h2 : 0 ≤ t 2 / 2 := div_nonneg (ht 2) zero_le_two
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · have := div_pos h1 hc
        simp only [chainPoint, hi, if_true]
        split_ifs <;> linarith [ht 3]
      · by_contra hn
        have hM : i ∉ M := fun hm => hn (h.edge_subset hm)
        simp [chainPoint, hn, hM, show i ≠ w from fun e => hM (e ▸ h.mem_edge)] at hi
    ext i
    rw [key h ht pos1, key h' ht' (e1 ▸ pos1), e]
  · have pos2 : 0 < t 2 / 2 := div_pos h2 two_pos
    have key : ∀ {E M w} {t : Fin 4 → ℝ}, IsChain E M w → (∀ i, 0 ≤ t i) → 0 < t 2 / 2 →
        ∀ i : ι, i ∈ M ↔ t 1 / E.card < chainPoint E M w t i := by
      intro E M w t h ht h2 i
      refine ⟨fun hi => ?_, fun hi => by_contra fun hn => ?_⟩
      · simp only [chainPoint, hi, h.edge_subset hi, if_true]
        split_ifs <;> linarith [ht 3]
      · exact absurd ((h.chain_le ht i).2.2.2 hn) (not_le.2 hi)
    ext i
    rw [key h ht pos2, key h' ht' (e2 ▸ pos2), e, show t 1 / E.card = t' 1 / E'.card by linarith]
  · by_contra hne
    have := (h'.chain_le ht' w).2.2.1 hne
    rw [← e, h.chain_values.1] at this
    linarith

end Chain

variable {pos s s' : Bool} {E M E' M' : Finset (Fin 4)} {w w' : Fin 4} {t t' : Fin 4 → ℝ}

/-- A piece has a face of three or four vertices. -/
theorem IsPiece.three_le_card (h : IsPiece pos s E M w) : 3 ≤ E.card := by
  rcases h.face with ⟨rfl, -⟩ | ⟨j, -, rfl⟩ <;> simp

/-- The corners of a piece other than the first are a chain. -/
theorem IsPiece.isChain (h : IsPiece pos s E M w) : IsChain E M w :=
  ⟨h.three_le_card, h.edge_subset, h.card_edge, h.mem_edge⟩

/-- The point of a piece has sum the sum of the coordinates. -/
theorem IsPiece.sum_piecePoint (h : IsPiece pos s E M w) (t : Fin 4 → ℝ) :
    ∑ i, piecePoint pos s E M w t i = ∑ i, t i := by
  simp only [piecePoint, sum_add_distrib, ← mul_sum, sum_axisPoint,
    h.isChain.sum_chainPoint (subset_univ E)]
  rw [Fin.sum_univ_four]
  ring

/-- The least values of a piece's point on the two classes of vertices. -/
theorem IsPiece.exists_class_mins (h : IsPiece pos s E M w) (ht : ∀ i, 0 ≤ t i) :
    ∃ α β : ℝ, 0 ≤ β ∧ β ≤ α ∧ (β = 0 ∨ α = β) ∧
      (∀ i, isOut pos i = s → t 0 / 8 + β ≤ piecePoint pos s E M w t i) ∧
      (∃ i, isOut pos i = s ∧ piecePoint pos s E M w t i = t 0 / 8 + β) ∧
      (∀ i, isOut pos i = !s → 3 * t 0 / 8 + α ≤ piecePoint pos s E M w t i) ∧
      ∃ i, isOut pos i = !s ∧ piecePoint pos s E M w t i = 3 * t 0 / 8 + α := by
  have small : ∀ i, isOut pos i = s →
      piecePoint pos s E M w t i = t 0 / 8 + chainPoint E M w t i := fun i hi => by
    simp only [piecePoint, axisPoint, hi, if_true]; ring
  have big : ∀ i, isOut pos i = !s →
      piecePoint pos s E M w t i = 3 * t 0 / 8 + chainPoint E M w t i := fun i hi => by
    simp only [piecePoint, axisPoint, hi, Bool.not_eq_self, if_false]; ring
  obtain ⟨ia, ia', -, hia, -, -⟩ := exists_pair_class pos (!s)
  obtain ⟨ja, hja, hjamin⟩ := (univ.filter fun i => isOut pos i = !s).exists_min_image
    (chainPoint E M w t) ⟨ia, by simp [hia]⟩
  simp only [mem_filter, mem_univ, true_and] at hja hjamin
  rcases h.face with ⟨hE, hM⟩ | ⟨j, hj, hE⟩
  · -- outside the edge every value is the level of the whole tetrahedron
    have hmiss : ∀ b, ∃ i, isOut pos i = b ∧ i ∉ M := by
      intro b
      obtain ⟨i, i', hne, hi, hi', -⟩ := exists_pair_class pos b
      obtain ⟨m, hm, hmb⟩ := hM (!b)
      by_contra! hall
      have hsub : ({i, i', m} : Finset (Fin 4)) ⊆ M := by
        simp [insert_subset_iff, hall i hi, hall i' hi', hm]
      have hmi : m ≠ i := fun e => by simp [← e, hmb] at hi
      have hmi' : m ≠ i' := fun e => by simp [← e, hmb] at hi'
      have := card_le_card hsub
      rw [h.card_edge, card_insert_of_notMem (by simp [hne, hmi.symm]),
        card_insert_of_notMem (by simp [hmi'.symm]), card_singleton] at this
      omega
    have hlow : ∀ i, t 1 / E.card ≤ chainPoint E M w t i := fun i => by
      have hi : i ∈ E := hE ▸ mem_univ i
      have h2 : 0 ≤ t 2 / 2 := div_nonneg (ht 2) zero_le_two
      simp only [chainPoint, hi, if_true]
      split_ifs <;> linarith [ht 3]
    have hval : ∀ i, i ∉ M → chainPoint E M w t i = t 1 / E.card := fun i hi =>
      le_antisymm ((h.isChain.chain_le ht i).2.2.2 hi) (hlow i)
    obtain ⟨i, hi, hiM⟩ := hmiss s
    obtain ⟨i', hi', hiM'⟩ := hmiss (!s)
    exact ⟨t 1 / E.card, t 1 / E.card, div_nonneg (ht 1) (Nat.cast_nonneg _), le_rfl, Or.inr rfl,
      fun k hk => by rw [small k hk]; linarith [hlow k],
      ⟨i, hi, by rw [small i hi, hval i hiM]⟩,
      fun k hk => by rw [big k hk]; linarith [hlow k],
      ⟨i', hi', by rw [big i' hi', hval i' hiM']⟩⟩
  · have hjM : j ∉ M := fun hm => by simpa [hE] using h.edge_subset hm
    have hjw : j ≠ w := fun e => hjM (e ▸ h.mem_edge)
    exact ⟨chainPoint E M w t ja, 0, le_rfl, (h.isChain.chain_le ht ja).1, Or.inl rfl,
      fun k hk => by rw [small k hk]; linarith [(h.isChain.chain_le ht k).1],
      ⟨j, hj, by rw [small j hj]; simp [chainPoint, hE, hjM, hjw]⟩,
      fun k hk => by rw [big k hk]; linarith [hjamin k hk], ⟨ja, hja, big ja hja⟩⟩

/-- **A point of a tetrahedron determines its coordinates in a piece and the corners that
count.** -/
theorem IsPiece.eq_of_piecePoint_eq (h : IsPiece pos s E M w) (h' : IsPiece pos s' E' M' w')
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, 0 ≤ t' i)
    (e : piecePoint pos s E M w t = piecePoint pos s' E' M' w' t') :
    t = t' ∧ (t 0 ≠ 0 → s = s') ∧ (t 1 ≠ 0 → E = E') ∧ (t 2 ≠ 0 → M = M') ∧
      (t 3 ≠ 0 → w = w') := by
  obtain ⟨α, β, hβ, hαβ, hc, lo, ⟨i₁, hi₁, hv₁⟩, lo', i₂, hi₂, hv₂⟩ := h.exists_class_mins ht
  obtain ⟨α', β', hβ', hαβ', hc', lo'', ⟨i₃, hi₃, hv₃⟩, lo''', i₄, hi₄, hv₄⟩ :=
    h'.exists_class_mins ht'
  rw [← e] at lo'' hv₃ lo''' hv₄
  have h00 : t 0 = t' 0 ∧ (t 0 ≠ 0 → s = s') := by
    by_cases hs : s = s'
    · subst hs
      refine ⟨?_, fun _ => rfl⟩
      have e1 : t 0 / 8 + β = t' 0 / 8 + β' := by linarith [lo i₃ hi₃, lo'' i₁ hi₁]
      have e2 : 3 * t 0 / 8 + α = 3 * t' 0 / 8 + α' := by linarith [lo' i₄ hi₄, lo''' i₂ hi₂]
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> linarith
    · obtain rfl : s' = !s := Bool.eq_not.2 (Ne.symm hs)
      have e1 : t 0 / 8 + β = 3 * t' 0 / 8 + α' := by
        linarith [lo i₄ (by simpa using hi₄), lo''' i₁ (by simpa using hi₁)]
      have e2 : 3 * t 0 / 8 + α = t' 0 / 8 + β' := by
        linarith [lo' i₃ hi₃, lo'' i₂ hi₂]
      exact ⟨by linarith [ht 0, ht' 0], fun h0 => absurd (by linarith [ht 0, ht' 0]) h0⟩
  obtain ⟨e0, hs⟩ := h00
  have hchain : chainPoint E M w t = chainPoint E' M' w' t' := funext fun i => by
    have := congrFun e i
    simp only [piecePoint] at this
    by_cases h0 : t 0 = 0
    · rw [← e0, h0] at this
      simpa using this
    · rw [← e0, ← hs h0] at this
      linarith
  obtain ⟨e1, e2, e3, hE, hM, hw⟩ := chainPoint_eq h.three_le_card h.edge_subset h.card_edge
    h.mem_edge h'.three_le_card h'.edge_subset h'.card_edge h'.mem_edge ht ht' hchain
  refine ⟨funext fun i => ?_, hs, fun hi => hE ((ht 1).lt_of_ne' hi),
    fun hi => hM ((ht 2).lt_of_ne' hi), fun hi => hw ((ht 3).lt_of_ne' hi)⟩
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- A point with three or four values in order is a chain point. -/
theorem exists_chain (hE : 3 ≤ E.card) {z : Fin 4 → ℝ} {m : Fin 4} (hw : w ∈ E) (hm : m ∈ E)
    (hwm : w ≠ m) {a : ℝ} (hout : ∀ i, i ∉ E → z i = 0) (ha : 0 ≤ a)
    (hrest : ∀ i ∈ E, i ≠ w → i ≠ m → z i = a) (h1 : a ≤ z m) (h2 : z m ≤ z w) (c : ℝ) :
    ∃ u : Fin 4 → ℝ, u 0 = c ∧ (∀ i, i ≠ 0 → 0 ≤ u i) ∧ chainPoint E {w, m} w u = z := by
  refine ⟨![c, E.card * a, 2 * (z m - a), z w - z m], rfl, fun i hi => ?_, funext fun i => ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · simpa using mul_nonneg (Nat.cast_nonneg _) ha
    · simpa using h1
    · simpa using h2
  · have hc : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [chainPoint, Matrix.cons_val, mem_insert, mem_singleton,
      mul_div_cancel_left₀ _ hc, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    by_cases hiw : i = w
    · subst hiw; simp [hw]
    by_cases him : i = m
    · subst him; simp [hm, hiw]
    by_cases hiE : i ∈ E
    · simp [hiw, him, hiE, hrest i hiE hiw him]
    · simp [hiw, him, hiE, hout i hiE]

/-- A nonnegative point that vanishes at a vertex is a chain point in the face opposite to it. -/
theorem exists_facePiece {j : Fin 4} (hs : isOut pos j = s) {z : Fin 4 → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hzj : z j = 0) (c : ℝ) :
    ∃ E w m u, IsPiece pos s E {w, m} w ∧ u 0 = c ∧ (∀ i, i ≠ 0 → 0 ≤ u i) ∧
      chainPoint E {w, m} w u = z := by
  obtain ⟨w, hw, hwmax⟩ := (univ.erase j).exists_max_image z (card_pos.1 (by simp))
  obtain ⟨m, hm, hmmax⟩ := ((univ.erase j).erase w).exists_max_image z
    (card_pos.1 (by rw [card_erase_of_mem hw]; simp))
  obtain ⟨n, hn, hn'⟩ := exists_mem_notMem_of_card_lt_card (t := univ.erase j) (s := {w, m})
    (by rw [card_pair (mem_erase.1 hm).1.symm]; simp)
  simp only [mem_insert, mem_singleton, not_or] at hn'
  obtain ⟨u, h0, hu, e⟩ := exists_chain (E := univ.erase j) (by simp) hw (mem_of_mem_erase hm)
    (mem_erase.1 hm).1.symm (a := z n) (z := z)
    (fun i hi => by simp only [mem_erase, mem_univ, and_true, not_not] at hi; rw [hi, hzj])
    (hz n)
    (fun i hi h1 h2 => by
      have hcard : ({j, w, m, n, i} : Finset (Fin 4)).card ≤ 4 :=
        (card_le_univ _).trans_eq (Fintype.card_fin 4)
      by_contra hne'
      have hin : i ≠ n := fun e => hne' (e ▸ rfl)
      rw [card_insert_of_notMem (by simp [(mem_erase.1 hw).1.symm,
          (mem_erase.1 (mem_of_mem_erase hm)).1.symm, (mem_erase.1 hn).1.symm,
          (mem_erase.1 hi).1.symm]),
        card_insert_of_notMem (by simp [(mem_erase.1 hm).1.symm, Ne.symm hn'.1, h1.symm]),
        card_insert_of_notMem (by simp [Ne.symm hn'.2, h2.symm]),
        card_insert_of_notMem (by simp [hin.symm]), card_singleton] at hcard
      omega)
    (hmmax n (mem_erase.2 ⟨hn'.1, hn⟩)) (hwmax m (mem_of_mem_erase hm)) c
  exact ⟨_, w, m, u, ⟨card_pair (mem_erase.1 hm).1.symm, by simp,
    by simp [insert_subset_iff, (mem_erase.1 hw).1, (mem_erase.1 (mem_of_mem_erase hm)).1],
    Or.inr ⟨j, hs, rfl⟩⟩, h0, hu, e⟩

/-- **The pieces cover the tetrahedron.** -/
theorem exists_piecePoint_eq (pos : Bool) {y : Fin 4 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∃ s E M w t, IsPiece pos s E M w ∧ (∀ i, 0 ≤ t i) ∧ piecePoint pos s E M w t = y := by
  -- the class with the smaller least value and its least vertex
  obtain ⟨j, -, hj⟩ := (univ : Finset (Fin 4)).exists_min_image y univ_nonempty
  set s := isOut pos j with hs
  obtain ⟨ia, ia', hne, hia, hia', hall⟩ := exists_pair_class pos (!s)
  wlog hle : y ia ≤ y ia' generalizing ia ia'
  · exact this ia' ia hne.symm hia' hia (fun k hk => (hall k hk).symm) (le_of_not_ge hle)
  obtain ⟨jb, hjb, hjbs⟩ : ∃ jb, jb ≠ j ∧ isOut pos jb = s := by
    obtain ⟨i, i', h, hi, hi', -⟩ := exists_pair_class pos s
    by_cases h' : i = j
    · exact ⟨i', fun e => h (h'.trans e.symm), hi'⟩
    · exact ⟨i, h', hi⟩
  have hbig : ∀ i, isOut pos i = !s → y ia ≤ y i := fun i hi => by
    rcases hall i hi with rfl | rfl
    · exact le_rfl
    · exact hle
  -- the first coordinate
  let c := min (8 * y j) (4 * (y ia - y j))
  have hc : 0 ≤ c := le_min (by linarith [hy j]) (by linarith [hj ia (mem_univ _)])
  let z : Fin 4 → ℝ := fun i => y i - c * axisPoint pos s i
  have hc1 : c ≤ 8 * y j := min_le_left _ _
  have hc2 : c ≤ 4 * (y ia - y j) := min_le_right _ _
  have hz : ∀ i, z j ≤ z i ∧ 0 ≤ z i := fun i => by
    have hjv : z j = y j - c / 8 := by simp [z, axisPoint, ← hs]; ring
    have : z j ≤ z i := by
      rcases Bool.eq_or_eq_not (isOut pos i) s with h | h
      · simp [z, axisPoint, h, ← hs, hj i (mem_univ _)]
      · simp only [z, axisPoint, h, ← hs, Bool.not_eq_self, if_false, if_true]
        linarith [hbig i h]
    exact ⟨this, by rw [hjv] at this; linarith⟩
  have hfin : ∀ (E : Finset (Fin 4)) (w m : Fin 4) (u : Fin 4 → ℝ), IsPiece pos s E {w, m} w →
      u 0 = c → (∀ i, i ≠ 0 → 0 ≤ u i) → chainPoint E {w, m} w u = z →
      ∃ s E M w t, IsPiece pos s E M w ∧ (∀ i, 0 ≤ t i) ∧ piecePoint pos s E M w t = y :=
    fun E w m u h h0 hu e => ⟨s, E, {w, m}, w, u, h,
      fun i => if hi : i = 0 then by rw [hi, h0]; exact hc else hu i hi,
      funext fun i => by simp [piecePoint, e, h0, z]⟩
  rcases le_total (8 * y j) (4 * (y ia - y j)) with hout | hmid
  · -- the least value is used up: a face
    have hzj : z j = 0 := by
      simp [z, axisPoint, ← hs, c, min_eq_left hout]; ring
    obtain ⟨E, w, m, u, h, h0, hu, e⟩ := exists_facePiece hs.symm (fun i => (hz i).2) hzj c
    exact hfin E w m u h h0 hu e
  · -- the two least values meet: the whole tetrahedron
    have hza : z ia = z j := by
      simp only [z, axisPoint, hia, ← hs, Bool.not_eq_self, if_false, if_true, c,
        min_eq_right hmid]
      ring
    have hrest : ∀ i, i ≠ jb → i ≠ ia' → z i = z j := fun i h1 h2 => by
      rcases Bool.eq_or_eq_not (isOut pos i) s with h | h
      · obtain ⟨k, k', -, -, -, hk⟩ := exists_pair_class pos s
        rcases hk j hs.symm with e | e <;> rcases hk jb hjbs with e' | e' <;>
          rcases hk i h with e'' | e'' <;>
          first
          | exact absurd (e'.trans e.symm) hjb
          | exact absurd (e''.trans e'.symm) h1
          | rw [e'', ← e]
      · rcases hall i h with rfl | rfl
        · exact hza
        · exact absurd rfl h2
    have hjia : jb ≠ ia' := fun e => by simp [e, hia'] at hjbs
    have hM : ∀ M : Finset (Fin 4), M = {jb, ia'} ∨ M = {ia', jb} →
        M.card = 2 ∧ ∀ b, ∃ i ∈ M, isOut pos i = b := by
      rintro M (rfl | rfl) <;> refine ⟨by simp [hjia, hjia.symm], fun b => ?_⟩ <;>
        rcases Bool.eq_or_eq_not b s with rfl | rfl
      all_goals first | exact ⟨jb, by simp, hjbs⟩ | exact ⟨ia', by simp, hia'⟩
    rcases le_total (z jb) (z ia') with h | h
    · obtain ⟨u, h0, hu, e⟩ := exists_chain (E := univ) (by simp) (mem_univ ia') (mem_univ jb)
        hjia.symm (a := z j) (z := z) (by simp) (hz j).2 (fun i _ h1 h2 => hrest i h2 h1)
        (hz jb).1 h c
      exact hfin _ ia' jb u ⟨(hM _ (Or.inr rfl)).1, by simp, subset_univ _,
        Or.inl ⟨rfl, (hM _ (Or.inr rfl)).2⟩⟩ h0 hu e
    · obtain ⟨u, h0, hu, e⟩ := exists_chain (E := univ) (by simp) (mem_univ jb) (mem_univ ia')
        hjia (a := z j) (z := z) (by simp) (hz j).2 (fun i _ h1 h2 => hrest i h1 h2)
        (hz ia').1 h c
      exact hfin _ jb ia' u ⟨(hM _ (Or.inl rfl)).1, by simp, subset_univ _,
        Or.inl ⟨rfl, (hM _ (Or.inl rfl)).2⟩⟩ h0 hu e

end LatticeConjectures.DualCellulation
