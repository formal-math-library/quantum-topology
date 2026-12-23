/-
Families of partial Kauffman states as official upper Kauffman states.
-/
import Canon.Lemmas.Links2.Proofs.BorderedKnot.UpperRegions

/-!
# Families of states and upper Kauffman states

The proofs on the knot complex of a marked diagram follow a Kauffman state down the rows: a family
`MarkedSlicedDiagram.IsFamily j q x` consists of the corners `q` at the crossings above the line `j`
and of a state `x i` for every line, such that every row above the line is a partial Kauffman state.
The official notion `Published2.BorderedKnot.IsUpperKauffmanState` only looks at the corners and at
the state of the line `j`, which together occupy the bounded regions of the upper part once each.

## Main results

* `Published2.Links.UpperKauffman.exists_isFamily_iff`: the corners and the last states of families
  are the official upper Kauffman states.
* `Published2.Links.UpperKauffman.eq_of_isFamily`: they determine the other states of the family.
-/

open BorderedKnot BorderedKnot.MarkedSlicedDiagram BorderedKnot.Regions BorderedKnot.StateSum
open Diagram Finset
open Published2.BorderedKnot (UpperRegion upperRegionOf upperCornerRegion IsUpperKauffmanState)

namespace Published2.Links.UpperKauffman

variable {D : MarkedSlicedDiagram} {j : ℕ}

/-- The number of crossings above a line. -/
theorem countP_crossingRows (hj : j ≤ D.word.length) :
    D.crossingRows.countP (· < j) = D.crossIndex j := by
  obtain ⟨r, hr⟩ : ∃ r, D.word.length = j + r := ⟨D.word.length - j, by omega⟩
  rw [crossingRows, hr, List.range_add, List.filter_append, List.countP_append, crossIndex,
    List.countP_eq_length.2, List.countP_eq_zero.2, Nat.add_zero]
  · intro i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hi).1
    simp
  · intro i hi
    simpa using (List.mem_filter.1 hi).1

/-- The crossings above a line are counted by their numbers. -/
theorem crossIndex_mono {i k : ℕ} (h : i ≤ k) : D.crossIndex i ≤ D.crossIndex k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [crossIndex, crossIndex, List.range_add, List.filter_append, List.length_append]
  exact Nat.le_add_right _ _

/-- The row of a crossing above a line. -/
theorem getD_crossingRows (hj : j ≤ D.word.length) (i : Fin (D.crossingRows.countP (· < j))) :
    D.crossingRows.getD i 0 < j ∧ (piece D.word (D.crossingRows.getD i 0)).isCross = true ∧
      D.crossIndex (D.crossingRows.getD i 0) = i := by
  obtain ⟨h₁, h₂, h₃⟩ := D.crossingRows_getD (i.isLt.trans_le List.countP_le_length)
  refine ⟨?_, h₂, h₃⟩
  by_contra h
  have := crossIndex_mono (D := D) (not_lt.1 h)
  have := countP_crossingRows hj
  omega

/-- The corners of a crossing are slab regions. -/
theorem cornerNode_lt {i : ℕ} (hi : i < D.word.length) (hc : (piece D.word i).isCross = true)
    (c : Corner) : cornerNode (place D.word i) c < slabCount D.word i := by
  obtain ⟨s, h⟩ := D.isRowDiagram.shape hi
  rw [slabCount_eq h, show place D.word i = turnAt (Sliced.layer D.word i) from rfl]
  revert hc
  unfold piece
  cases turnPiece (Sliced.layer D.word i) <;> cases c <;>
    simp [Elementary.isCross, nodeCount, cornerNode] <;> omega

/-- The slab regions of the items above the line `j`: the unbounded region at the top, the chosen
corners and the chosen intervals of the line. -/
def itemNode (hj₀ : 0 < j) (hj : j ≤ D.word.length)
    (κ : Fin (D.crossingRows.countP (· < j)) → Corner) {I : Finset ℕ}
    (hI : I ⊆ range (lineCount D.word j + 1)) :
    Option (Fin (D.crossingRows.countP (· < j)) ⊕ I) → UpperNode D j
  | none => ⟨⟨0, hj₀⟩, ⟨topNode (piece D.word 0) (place D.word 0) 0,
      (node_lt_slabCount D.isRowDiagram (by omega) 0).1 (Nat.zero_le _)⟩⟩
  | some (.inl i) => ⟨⟨D.crossingRows.getD i 0, (getD_crossingRows hj i).1⟩,
      ⟨cornerNode (place D.word (D.crossingRows.getD i 0)) (κ i),
        cornerNode_lt ((getD_crossingRows hj i).1.trans_le hj) (getD_crossingRows hj i).2.1 _⟩⟩
  | some (.inr t) => ⟨⟨j - 1, by omega⟩,
      ⟨botNode (piece D.word (j - 1)) (place D.word (j - 1)) t,
        (node_lt_slabCount D.isRowDiagram (by omega) t).2 (by
          have := mem_range.1 (hI t.2)
          rw [show j - 1 + 1 = j by omega]
          exact Nat.le_of_lt_succ this)⟩⟩

/-- The official region at a corner of a crossing above the line `j`. -/
theorem upperCornerRegion_eq (hj : j ≤ D.word.length) {i : ℕ} (hi : i < j)
    (hc : (piece D.word i).isCross = true) (c : Corner) :
    upperCornerRegion D j i c = nodeRegion hj ⟨⟨i, hi⟩,
      ⟨cornerNode (place D.word i) c, cornerNode_lt (hi.trans_le hj) hc c⟩⟩ := by
  obtain ⟨r, h⟩ := D.isRowDiagram.shape (hi.trans_le hj)
  have ht : lineCount D.word i = _ := h.top
  have hb : lineCount D.word (i + 1) = _ := h.bottom
  have hn : ∀ a, topNode (piece D.word i) (place D.word i) a =
      (if a ≤ place D.word i + 1 then a else a + 1) ∧
      botNode (piece D.word i) (place D.word i) a =
        (if a ≤ place D.word i then a else a + 1) := fun a => by
    revert hc
    cases piece D.word i <;> simp [Elementary.isCross, topNode, botNode]
  have he : (turnPiece (Sliced.layer D.word i)).ends true = 2 ∧
      (turnPiece (Sliced.layer D.word i)).ends false = 2 := by
    revert hc
    unfold piece
    cases turnPiece (Sliced.layer D.word i) <;> simp [Elementary.isCross, Elementary.ends]
  rw [he.1] at ht
  rw [he.2] at hb
  have hp : place D.word i = turnAt (Sliced.layer D.word i) := rfl
  cases c <;> simp only [upperCornerRegion, pieceIndex_eq_turnAt, ← hp, Nat.add_sub_cancel,
    cornerNode]
  · exact upperRegionOf_top hj hi (by omega) ((hn _).1.trans (if_pos le_rfl))
  · exact upperRegionOf_bot hj hi (by omega) ((hn _).2.trans (if_neg (by omega)))
  · exact upperRegionOf_top hj hi (by omega) ((hn _).1.trans (if_pos (by omega)))
  · exact upperRegionOf_top hj hi (by omega) ((hn _).1.trans (if_neg (by omega)))

/-- The regions of the items. -/
theorem nodeRegion_itemNode (hj₀ : 0 < j) (hj : j ≤ D.word.length)
    (κ : Fin (D.crossingRows.countP (· < j)) → Corner) {I : Finset ℕ}
    (hI : I ⊆ range (lineCount D.word j + 1)) (s) :
    nodeRegion hj (itemNode hj₀ hj κ hI s) = s.elim (upperRegionOf D j (0, 0))
      (Sum.elim (fun i : Fin _ => upperCornerRegion D j (D.crossingRows.getD i 0) (κ i))
        fun t : I => upperRegionOf D j (j, t)) := by
  rcases s with _ | i | t
  · exact (upperRegionOf_top hj hj₀ (Nat.zero_le _) rfl).symm
  · exact (upperCornerRegion_eq hj (getD_crossingRows hj i).1 (getD_crossingRows hj i).2.1 _).symm
  · have ht : t.1 ≤ lineCount D.word (j - 1 + 1) := by
      have := mem_range.1 (hI t.2)
      rw [show j - 1 + 1 = j by omega]
      exact Nat.le_of_lt_succ this
    exact (upperRegionOf_bot hj (show j - 1 < j by omega) ht rfl).symm.trans
      (congrArg (fun k => upperRegionOf D j (k, t.1)) (show j - 1 + 1 = j by omega))

/-- Every region of the upper part holds a slab region. -/
theorem nodeRegion_surjective (hj₀ : 0 < j) (hj : j ≤ D.word.length) :
    Function.Surjective (nodeRegion (D := D) hj) := by
  intro r
  obtain ⟨⟨⟨⟨i, a⟩, hi, ha⟩, hij⟩, rfl⟩ := Quot.exists_rep r
  rw [← upperRegionOf_eq_mk ⟨hi, ha⟩ hij]
  have hij : i ≤ j := hij
  rcases hij.lt_or_eq with h | rfl
  · exact ⟨_, (upperRegionOf_top hj h ha (n := ⟨_, (node_lt_slabCount D.isRowDiagram
      (by omega) a).1 ha⟩) rfl).symm⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨_, (upperRegionOf_bot hj (Nat.lt_succ_self k) ha (n := ⟨_, (node_lt_slabCount
      D.isRowDiagram (by omega) a).2 ha⟩) rfl).symm⟩

/-- A map is a bijection onto the complement of a point exactly when it becomes a bijection after
one more element is sent to that point. -/
theorem bijOn_compl_iff {S R : Type*} (f : S → R) (ω : R) :
    Set.BijOn f Set.univ {ω}ᶜ ↔ Function.Bijective fun s : Option S => s.elim ω f := by
  constructor
  · intro h
    refine ⟨?_, fun r => ?_⟩
    · rintro (_ | s) (_ | s') hs
      · rfl
      · exact absurd hs.symm (h.mapsTo (Set.mem_univ s'))
      · exact absurd hs (h.mapsTo (Set.mem_univ s))
      · exact congrArg some (h.injOn (Set.mem_univ s) (Set.mem_univ s') hs)
    · by_cases hr : r = ω
      · exact ⟨none, hr.symm⟩
      · obtain ⟨s, -, hs⟩ := h.surjOn hr
        exact ⟨some s, hs⟩
  · intro h
    refine ⟨fun s _ hs => ?_, fun s _ s' _ hs => Option.some_injective _ (h.1 hs), fun r hr => ?_⟩
    · exact absurd (h.1 (a₁ := some s) (a₂ := none) hs) (Option.some_ne_none s)
    · obtain ⟨_ | s, hs⟩ := h.2 r
      · exact absurd hs.symm hr
      · exact ⟨s, Set.mem_univ s, hs⟩

open Classical in
/-- The official upper Kauffman states are the corners and intervals with one item in every region
of the upper part, the top counting as an item. -/
theorem isUpperKauffmanState_iff (hj₀ : 0 < j) (hj : j ≤ D.word.length)
    (κ : Fin (D.crossingRows.countP (· < j)) → Corner)
    (I : IdemState (lineCount D.word j) (lineCount D.word j / 2)) :
    IsUpperKauffmanState D j κ I ↔ ∀ v₀, ∑ v with nodeRegion hj v = nodeRegion hj v₀,
      (univ.filter fun s => itemNode hj₀ hj κ (mem_powersetCard.1 I.2).1 s = v).card = 1 := by
  have hsum : ∀ v₀, ∑ v with nodeRegion hj v = nodeRegion hj v₀,
      (univ.filter fun s => itemNode hj₀ hj κ (mem_powersetCard.1 I.2).1 s = v).card =
        (univ.filter fun s => nodeRegion hj (itemNode hj₀ hj κ (mem_powersetCard.1 I.2).1 s) =
          nodeRegion hj v₀).card := by
    intro v₀
    rw [card_eq_sum_card_fiberwise (f := itemNode hj₀ hj κ (mem_powersetCard.1 I.2).1)
      (t := univ.filter fun v => nodeRegion hj v = nodeRegion hj v₀)
      fun s hs => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hs).2⟩]
    refine sum_congr rfl fun v hv => ?_
    rw [filter_filter]
    refine congrArg card (filter_congr fun s _ => ⟨?_, fun h => h.2⟩)
    rintro rfl
    exact ⟨(mem_filter.1 hv).2, rfl⟩
  refine (bijOn_compl_iff _ _).trans ?_
  rw [Function.bijective_iff_existsUnique, (nodeRegion_surjective hj₀ hj).forall]
  refine forall_congr' fun v₀ => ?_
  rw [hsum, card_eq_one, singleton_iff_unique_mem]
  simp only [mem_filter, mem_univ, true_and, nodeRegion_itemNode]

/-- Slab regions are equal when their numbers are. -/
theorem upperNode_eq_iff {u v : UpperNode D j} :
    u = v ↔ u.1.val = v.1.val ∧ u.2.val = v.2.val := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, ?_⟩
  obtain ⟨⟨i, hi⟩, ⟨n, hn⟩⟩ := u
  obtain ⟨⟨i', hi'⟩, ⟨n', hn'⟩⟩ := v
  rintro ⟨h₁, h₂⟩
  dsimp only at h₁ h₂
  subst h₁ h₂
  rfl

/-- The intervals of one line between the lines. -/
theorem card_filter_edge {k : ℕ} (hk : k < j - 1) (P : ℕ → Prop) [DecidablePred P]
    (Q : UpperEdge D j → Prop) [DecidablePred Q] (hQ : ∀ e, Q e ↔ e.1.val = k ∧ P e.2.val) :
    (univ.filter Q).card = ((range (lineCount D.word (k + 1) + 1)).filter P).card := by
  refine card_bij (fun e _ => e.2.val) (fun e he => ?_) (fun e he e' he' h => ?_) fun a ha => ?_
  · obtain ⟨h₁, h₂⟩ := (hQ e).1 (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_range.2 (h₁ ▸ e.2.isLt), h₂⟩
  · obtain ⟨h₁, -⟩ := (hQ e).1 (mem_filter.1 he).2
    obtain ⟨h₂, -⟩ := (hQ e').1 (mem_filter.1 he').2
    obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := e
    obtain ⟨⟨i', hi'⟩, ⟨a', ha'⟩⟩ := e'
    dsimp only at h h₁ h₂
    subst h₁ h₂ h
    rfl
  · obtain ⟨h₁, h₂⟩ := mem_filter.1 ha
    exact ⟨⟨⟨k, hk⟩, ⟨a, mem_range.1 h₁⟩⟩, mem_filter.2 ⟨mem_univ _, (hQ _).2 ⟨rfl, h₂⟩⟩, rfl⟩

open Classical in
/-- The free intervals above a slab region. -/
theorem card_free (hj₀ : 0 < j) (hj : j ≤ D.word.length)
    (κ : Fin (D.crossingRows.countP (· < j)) → Corner) {I : Finset ℕ}
    (hI : I ⊆ range (lineCount D.word j + 1)) {x : ℕ → Finset ℕ} (hx : x 0 = ∅) {i n : ℕ}
    (hi : i < j) (hn : n < slabCount D.word i) :
    ((range (lineCount D.word i + 1)).filter fun a =>
      topNode (piece D.word i) (place D.word i) a = n ∧ a ∉ x i).card =
      (univ.filter fun e : UpperEdge D j =>
        upHead hj e = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩ ∧ e.2.val ∉ x (e.1.val + 1)).card +
        if itemNode hj₀ hj κ hI none = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩ then 1 else 0 := by
  rcases i with _ | k
  · have h₀ : (univ.filter fun e : UpperEdge D j =>
        upHead hj e = ⟨⟨0, hi⟩, ⟨n, hn⟩⟩ ∧ e.2.val ∉ x (e.1.val + 1)).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ h =>
        Nat.succ_ne_zero _ (upperNode_eq_iff.1 h.1).1)
    have h₁ : itemNode hj₀ hj κ hI none = ⟨⟨0, hi⟩, ⟨n, hn⟩⟩ ↔
        topNode (piece D.word 0) (place D.word 0) 0 = n :=
      upperNode_eq_iff.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
    rw [h₀, Nat.zero_add, if_congr h₁ rfl rfl, hx, lineCount_zero D.isRowDiagram]
    split_ifs with h
    · exact card_eq_one.2 ⟨0, by ext a; simp; rintro rfl; exact h⟩
    · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha h' => h (by
        obtain rfl : a = 0 := by simpa using ha
        exact h'.1))
  · have h₀ : itemNode hj₀ hj κ hI none ≠ ⟨⟨k + 1, hi⟩, ⟨n, hn⟩⟩ := fun h =>
      Nat.succ_ne_zero _ (upperNode_eq_iff.1 h).1.symm
    rw [if_neg h₀]
    refine (card_filter_edge (by omega) _ _ fun e => ?_).symm.trans (Nat.add_zero _).symm
    rw [upperNode_eq_iff]
    change (e.1.val + 1 = k + 1 ∧ topNode (piece D.word (e.1.val + 1)) (place D.word (e.1.val + 1))
      e.2.val = n) ∧ e.2.val ∉ x (e.1.val + 1) ↔ _
    constructor
    · rintro ⟨⟨h₁, h₂⟩, h₃⟩
      obtain rfl := Nat.succ_injective h₁
      exact ⟨rfl, h₂, h₃⟩
    · rintro ⟨rfl, h₂, h₃⟩
      exact ⟨⟨rfl, h₂⟩, h₃⟩

open Classical in
/-- The occupied intervals below a slab region. -/
theorem card_occupied (hj₀ : 0 < j) (hj : j ≤ D.word.length)
    (κ : Fin (D.crossingRows.countP (· < j)) → Corner) {I : Finset ℕ}
    (hI : I ⊆ range (lineCount D.word j + 1)) {x : ℕ → Finset ℕ} (hx : x j = I) {i n : ℕ}
    (hi : i < j) (hn : n < slabCount D.word i) :
    ((range (lineCount D.word (i + 1) + 1)).filter fun a =>
      botNode (piece D.word i) (place D.word i) a = n ∧ a ∈ x (i + 1)).card =
      (univ.filter fun e : UpperEdge D j =>
        upTail hj e = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩ ∧ e.2.val ∈ x (e.1.val + 1)).card +
        (univ.filter fun t : I =>
          itemNode hj₀ hj κ hI (some (.inr t)) = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩).card := by
  by_cases hij : i + 1 < j
  · have h₀ : (univ.filter fun t : I =>
        itemNode hj₀ hj κ hI (some (.inr t)) = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun t _ h => by
        have : j - 1 = i := (upperNode_eq_iff.1 h).1
        omega)
    rw [h₀]
    refine (card_filter_edge (by omega) _ _ fun e => ?_).symm.trans (Nat.add_zero _).symm
    rw [upperNode_eq_iff]
    change (e.1.val = i ∧ botNode (piece D.word e.1.val) (place D.word e.1.val)
      e.2.val = n) ∧ e.2.val ∈ x (e.1.val + 1) ↔ _
    constructor
    · rintro ⟨⟨rfl, h₂⟩, h₃⟩
      exact ⟨rfl, h₂, h₃⟩
    · rintro ⟨rfl, h₂, h₃⟩
      exact ⟨⟨rfl, h₂⟩, h₃⟩
  · obtain rfl : j = i + 1 := by omega
    have h₀ : (univ.filter fun e : UpperEdge D (i + 1) =>
        upTail hj e = ⟨⟨i, hi⟩, ⟨n, hn⟩⟩ ∧ e.2.val ∈ x (e.1.val + 1)).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun e _ h => by
        have h₁ : e.1.val = i := (upperNode_eq_iff.1 h.1).1
        have := e.1.isLt
        omega)
    rw [h₀, Nat.zero_add]
    refine (card_bij (fun t _ => t.1) (fun t ht => ?_) (fun t _ t' _ h => Subtype.ext h)
      fun a ha => ?_).symm
    · have h₁ := (upperNode_eq_iff.1 (mem_filter.1 ht).2).2
      exact mem_filter.2 ⟨hI t.2, h₁, hx ▸ t.2⟩
    · obtain ⟨-, h₁, h₂⟩ := mem_filter.1 ha
      exact ⟨⟨a, hx ▸ h₂⟩, mem_filter.2 ⟨mem_univ _, upperNode_eq_iff.2 ⟨rfl, h₁⟩⟩, rfl⟩

open Classical in
/-- The corner chosen in a slab region. -/
theorem card_corner (hj₀ : 0 < j) (hj : j ≤ D.word.length) (q : List Corner) {I : Finset ℕ}
    (hI : I ⊆ range (lineCount D.word j + 1)) {i n : ℕ} (hi : i < j)
    (hn : n < slabCount D.word i) :
    D.cornerInd q i n = (univ.filter fun k : Fin (D.crossingRows.countP (· < j)) =>
      itemNode hj₀ hj (fun k => q.getD k .north) hI (some (.inl k)) =
        ⟨⟨i, hi⟩, ⟨n, hn⟩⟩).card := by
  unfold cornerInd
  split_ifs with h
  · obtain ⟨h₁, h₂⟩ := D.getD_crossingRows_crossIndex (hi.trans_le hj) h.1
    have hlt : D.crossIndex i < D.crossingRows.countP (· < j) := by
      rw [countP_crossingRows hj]
      refine lt_of_lt_of_le ?_ (crossIndex_mono (D := D) (show i + 1 ≤ j from hi))
      rw [crossIndex, crossIndex, List.range_succ, List.filter_append, List.length_append]
      simp [pieceKind_layer, h.1]
    refine (card_eq_one.2 ⟨⟨_, hlt⟩, ext fun k => ?_⟩).symm
    rw [mem_filter, mem_singleton, upperNode_eq_iff]
    constructor
    · rintro ⟨-, h₃, -⟩
      have h₃ : D.crossingRows.getD k 0 = i := h₃
      exact Fin.ext ((getD_crossingRows hj k).2.2.symm.trans (congrArg D.crossIndex h₃))
    · rintro rfl
      exact ⟨mem_univ _, h₂, (congrArg (fun k => cornerNode (place D.word k) (D.cornerAt q i))
        h₂).trans h.2.symm⟩
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun k _ hk => h ?_)).symm
    obtain ⟨h₁, h₂⟩ := upperNode_eq_iff.1 hk
    have h₁ : D.crossingRows.getD k 0 = i := h₁
    have h₂ : cornerNode (place D.word (D.crossingRows.getD k 0)) (q.getD k .north) = n := h₂
    obtain ⟨-, h₃, h₄⟩ := getD_crossingRows hj k
    rw [h₁] at h₂ h₃ h₄
    exact ⟨h₃, by rw [cornerAt, h₄, h₂]⟩

/-- The state of a line in a family holds half as many intervals as the line has points. -/
theorem two_mul_card_of_isFamily (hj : j ≤ D.word.length) {q : List Corner} {x : ℕ → Finset ℕ}
    (hx : D.IsFamily j q x) {i : ℕ} (hi : i ≤ j) : 2 * (x i).card = lineCount D.word i := by
  induction i with
  | zero => rw [hx.start, card_empty, lineCount_zero D.isRowDiagram]
  | succ i ih =>
    have ih := ih (by omega)
    have hiw : i < D.word.length := by omega
    obtain ⟨r, h⟩ := D.isRowDiagram.shape hiw
    have ht : lineCount D.word i = place D.word i + (piece D.word i).ends true + r := h.top
    have hb : lineCount D.word (i + 1) = place D.word i + (piece D.word i).ends false + r :=
      h.bottom
    have hn : slabCount D.word i = nodeCount (piece D.word i) (place D.word i) r := slabCount_eq h
    have hsum := sum_congr (rfl : range (slabCount D.word i) = _) fun n hn =>
      hx.load_eq (show i < j by omega) hiw (mem_range.1 hn)
    have hfib : ∀ {m : ℕ} {f : ℕ → ℕ} (P : ℕ → Prop) [DecidablePred P],
        (∀ a ≤ m, f a < slabCount D.word i) → ∑ n ∈ range (slabCount D.word i),
          ((range (m + 1)).filter fun a => f a = n ∧ P a).card =
            ((range (m + 1)).filter P).card := by
      intro m f P _ hf
      rw [card_eq_sum_card_fiberwise (f := f) fun a ha =>
        mem_range.2 (hf a (Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 ha).1)))]
      exact sum_congr rfl fun n _ => congrArg card (by
        rw [filter_filter]
        exact filter_congr fun a _ => and_comm)
    have hk := node_lt_slabCount D.isRowDiagram hiw
    unfold rowLoad load at hsum
    rw [sum_add_distrib, sum_add_distrib, hfib _ fun a ha => (hk a).1 ha,
      hfib _ fun a ha => (hk a).2 ha, filter_notMem_eq_sdiff, filter_mem_eq_inter,
      inter_eq_right.2 (hx.bound (i + 1) hi), sum_const, card_range, smul_eq_mul, mul_one] at hsum
    have hX : (range (simpleEnds (Sliced.layer D.word i) true + 1) \ x i).card + (x i).card =
        lineCount D.word i + 1 :=
      (card_sdiff_add_card_eq_card (hx.bound i (by omega))).trans (card_range _)
    have hC : ∑ n ∈ range (slabCount D.word i), D.cornerInd q i n =
        if (piece D.word i).isCross = true then 1 else 0 := by
      by_cases hc : (piece D.word i).isCross = true
      · simp [cornerInd, hc, cornerNode_lt hiw hc]
      · simp [cornerInd, hc]
    rw [hC, hn] at hsum
    have hne : piece D.word i ≠ Elementary.id := h.ne_id
    clear hn hC hk hfib h
    generalize piece D.word i = e at hsum ht hb hne
    cases e <;> simp only [ne_eq, not_true, Elementary.ends, Elementary.isCross, nodeCount,
      if_true, if_false, Bool.false_eq_true] at hsum ht hb hne <;> omega

open Classical in
/-- What a slab region above the line `j` receives: the intervals between the lines that are given
to it, and its items. -/
theorem rowLoad_add_cornerInd (hj₀ : 0 < j) (hj : j ≤ D.word.length) (q : List Corner)
    {I : Finset ℕ} (hI : I ⊆ range (lineCount D.word j + 1)) {x : ℕ → Finset ℕ} (hx₀ : x 0 = ∅)
    (hx : x j = I) (v : UpperNode D j) :
    rowLoad D.word x v.1 v.2 + D.cornerInd q v.1 v.2 =
      (univ.filter fun e : UpperEdge D j =>
        upTail hj e = v ∧ e.2.val ∈ x (e.1.val + 1)).card +
      (univ.filter fun e : UpperEdge D j =>
        upHead hj e = v ∧ e.2.val ∉ x (e.1.val + 1)).card +
      (univ.filter fun s => itemNode hj₀ hj (fun k => q.getD k .north) hI s = v).card := by
  have h₁ := card_free hj₀ hj (fun k => q.getD k .north) hI hx₀ v.1.isLt v.2.isLt
  have h₂ := card_occupied hj₀ hj (fun k => q.getD k .north) hI hx v.1.isLt v.2.isLt
  have h₃ := card_corner hj₀ hj q hI v.1.isLt v.2.isLt
  have h₄ : ∀ {A B : Type} [Fintype A] [Fintype B] (P : Option (A ⊕ B) → Prop) [DecidablePred P],
      (univ.filter P).card = (if P none then 1 else 0) +
        ((univ.filter fun a => P (some (.inl a))).card +
          (univ.filter fun b => P (some (.inr b))).card) := fun P _ => by
    rw [card_filter, Fintype.sum_option, Fintype.sum_sum_type, ← card_filter, ← card_filter]
  rw [h₄, h₃]
  refine Eq.trans (congrArg (· + _) (congrArg₂ (· + ·) h₁ h₂)) ?_
  simp only [Fin.eta, Sigma.eta]
  omega

/-- **Families are upper Kauffman states.**  Let the line `j` lie between two rows, and let `q` list
one corner for each crossing above it.  Then a state `I` of this line is the last one of a family of
the proofs with the corners `q` exactly when it has half as many intervals as the line has points
and `q` and `I` form an official upper Kauffman state. -/
theorem exists_isFamily_iff (hj₀ : 0 < j) (hj : j < D.word.length) {q : List Corner}
    (hq : q.length = D.crossIndex j) (I : Finset ℕ) :
    (∃ x, D.IsFamily j q x ∧ x j = I) ↔
      ∃ h : I ∈ powersetCard (simpleEnds (Sliced.layer D.word j) true / 2)
          (range (simpleEnds (Sliced.layer D.word j) true + 1)),
        IsUpperKauffmanState D j (fun i => q.getD i .north) ⟨I, h⟩ := by
  classical
  have key : ∀ h : I ∈ powersetCard (simpleEnds (Sliced.layer D.word j) true / 2)
      (range (simpleEnds (Sliced.layer D.word j) true + 1)), _ ↔
        IsUpperKauffmanState D j (fun i => q.getD i .north) ⟨I, h⟩ := fun h =>
    (exists_orientation_iff (nodeRegion_upTail hj.le)
      (fun g hg v v' hv => eq_of_nodeRegion_eq hj.le hg hv)
      (fun y hy => eq_zero_of_divergence_eq_zero hj hy) _).trans
      (isUpperKauffmanState_iff hj₀ hj.le _ ⟨I, h⟩).symm
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hI : x j ∈ powersetCard (simpleEnds (Sliced.layer D.word j) true / 2)
        (range (simpleEnds (Sliced.layer D.word j) true + 1)) :=
      mem_powersetCard.2 ⟨hx.bound j le_rfl, by
        have : 2 * (x j).card = simpleEnds (Sliced.layer D.word j) true :=
          two_mul_card_of_isFamily hj.le hx le_rfl
        omega⟩
    refine ⟨hI, (key hI).1 ⟨fun e => decide (e.2.val ∈ x (e.1.val + 1)), fun v => ?_⟩⟩
    have h := (rowLoad_add_cornerInd hj₀ hj.le q (mem_powersetCard.1 hI).1 hx.start rfl
      v).symm.trans (hx.load_eq v.1.isLt (v.1.isLt.trans hj) v.2.isLt)
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    convert h
  · rintro ⟨hI, h⟩
    obtain ⟨toTail, ht⟩ := (key hI).2 h
    have hI' := (mem_powersetCard.1 hI).1
    let x : ℕ → Finset ℕ := fun i => if i = j then I else
      (range (lineCount D.word i + 1)).filter fun a =>
        ∃ e : UpperEdge D j, e.1.val + 1 = i ∧ e.2.val = a ∧ toTail e = true
    have hxj : x j = I := if_pos rfl
    have hx₀ : x 0 = ∅ := (if_neg hj₀.ne).trans
      (filter_eq_empty_iff.2 fun a _ ⟨e, he, _⟩ => Nat.succ_ne_zero _ he)
    have hxe : ∀ e : UpperEdge D j, e.2.val ∈ x (e.1.val + 1) ↔ toTail e = true := by
      intro e
      rw [show x (e.1.val + 1) = _ from if_neg (by omega)]
      refine ⟨fun h => ?_, fun h => mem_filter.2 ⟨mem_range.2 e.2.isLt, e, rfl, rfl, h⟩⟩
      obtain ⟨-, e', h₁, h₂, h₃⟩ := mem_filter.1 h
      obtain rfl : e' = e := by
        obtain ⟨⟨i, hi⟩, ⟨a, ha⟩⟩ := e
        obtain ⟨⟨i', hi'⟩, ⟨a', ha'⟩⟩ := e'
        dsimp only at h₁ h₂
        obtain rfl : i' = i := by omega
        subst h₂
        rfl
      exact h₃
    have hb : ∀ i ≤ j, x i ⊆ range (lineCount D.word i + 1) := by
      intro i _
      by_cases h : i = j
      · rw [show x i = I from if_pos h, h]
        exact hI'
      · rw [show x i = _ from if_neg h]
        exact filter_subset _ _
    refine ⟨x, ⟨hx₀, hb, hq, fun i hi => ?_⟩, hxj⟩
    refine (D.rowGood_iff (hi.trans hj) (hb i hi.le) (hb (i + 1) hi)).2 fun n hn => ?_
    have h := rowLoad_add_cornerInd hj₀ hj.le q hI' hx₀ hxj ⟨⟨i, hi⟩, ⟨n, hn⟩⟩
    refine h.trans ?_
    simp only [hxe, Bool.not_eq_true]
    convert ht ⟨⟨i, hi⟩, ⟨n, hn⟩⟩

/-- The corners and the last state of a family determine its other states. -/
theorem eq_of_isFamily (hj : j < D.word.length) {q : List Corner} {x x' : ℕ → Finset ℕ}
    (hx : D.IsFamily j q x) (hx' : D.IsFamily j q x') (h : x j = x' j) {i : ℕ} (hi : i ≤ j) :
    x i = x' i := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [hx.start, hx'.start]
  let z : (ℕ → Finset ℕ) → ℕ → Finset ℕ := fun x k => if k ≤ j then x k else ∅
  have hz : ∀ x, ∀ k ≤ j, z x k = x k := fun _ _ hk => if_pos hk
  have hz' : ∀ x, ∀ k, ¬k ≤ j → z x k = ∅ := fun _ _ hk => if_neg hk
  have hzz : ∀ k, j ≤ k → z x k = z x' k := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [hz _ _ le_rfl, hz _ _ le_rfl, h]
    · rw [hz' _ _ (by omega), hz' _ _ (by omega)]
  refine ext fun a => ?_
  by_cases ha : a ≤ lineCount D.word i
  · rw [← hz x i hi, ← hz x' i hi]
    refine eq_of_load_eq D.isRowDiagram D.sameCycle_stepPerm ?_ (hzz _ hj.le) ?_
      (fun k hk n hn => ?_) hpos (by omega) ha
    · rw [hz _ _ (Nat.zero_le _), hz _ _ (Nat.zero_le _), hx.start, hx'.start]
    · rw [hz _ _ (by omega), hz _ _ (by omega)]
      exact iff_of_false (hx.outer hj.le (by omega)).1 (hx'.outer hj.le (by omega)).1
    · rcases Nat.lt_or_ge k j with hkj | hkj
      · have h₁ := hx.load_eq hkj hk hn
        have h₂ := hx'.load_eq hkj hk hn
        unfold rowLoad at h₁ h₂ ⊢
        rw [hz _ k hkj.le, hz _ k hkj.le, hz _ (k + 1) hkj, hz _ (k + 1) hkj]
        omega
      · unfold rowLoad
        rw [hzz k hkj, hzz (k + 1) (by omega)]
  · exact iff_of_false (fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx.bound i hi h))))
      fun h => ha (Nat.lt_succ_iff.1 (mem_range.1 (hx'.bound i hi h)))

end Published2.Links.UpperKauffman
