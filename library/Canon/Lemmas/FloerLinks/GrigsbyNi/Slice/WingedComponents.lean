/-
Components of winged grids have at most two ends.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedParts

/-!
# Components of winged grids

Two marked cells are neighbours if they share a row other than the last or a column other than
the first.  As a line of total degree two has at most two marks, a cell has at most as many
neighbours as two less its ends.  A set grown from a cell by neighbours gains at least one
adjacency with each cell, so the part it finally becomes has at most two ends
(`Grid.IsWinged.exists_part_ends_le_two`).

## Main results

* `Grid.IsWinged.exists_part_ends_le_two`.
-/

open Finset

namespace Grid

variable {N : ℕ}

/-- Two different cells in one row other than the last or one column other than the first. -/
private def Neighbour (v u : Fin (N + 1) × Fin (N + 1)) : Prop :=
  u ≠ v ∧ (u.2 = v.2 ∧ v.2 ≠ Fin.last N ∨ u.1 = v.1 ∧ v.1 ≠ 0)

/-- Being neighbours is symmetric. -/
private theorem Neighbour.symm {v u : Fin (N + 1) × Fin (N + 1)} (h : Neighbour v u) :
    Neighbour u v :=
  ⟨h.1.symm, h.2.imp (fun e => ⟨e.1.symm, fun e' => e.2 (e.1.symm.trans e')⟩)
    fun e => ⟨e.1.symm, fun e' => e.2 (e.1.symm.trans e')⟩⟩

variable {d : Fin (N + 1) × Fin (N + 1) → ℕ}

open scoped Classical in
/-- The neighbours of a marked cell and its ends make at most two. -/
private theorem card_neighbour_add_le (h : IsWinged d) {T : Finset (Fin (N + 1) × Fin (N + 1))}
    (hT : ∀ u ∈ T, 0 < d u) {v : Fin (N + 1) × Fin (N + 1)} (hv : v ∈ T)
    (hne : v ≠ (0, Fin.last N)) :
    (T.filter (Neighbour v)).card + ((if v.1 = 0 then d v else 0) +
      if v.2 = Fin.last N then d v else 0) ≤ 2 := by
  obtain ⟨a, b⟩ := v
  have hsub : T.filter (Neighbour (a, b)) ⊆
      ((univ.erase a).filter fun x => b ≠ Fin.last N ∧ 0 < d (x, b)).image (fun x => (x, b)) ∪
        ((univ.erase b).filter fun y => a ≠ 0 ∧ 0 < d (a, y)).image (fun y => (a, y)) := by
    rintro ⟨x, y⟩ hu
    obtain ⟨huT, hne', hnb⟩ := mem_filter.1 hu
    simp only at hnb
    rcases hnb with ⟨rfl, hy⟩ | ⟨rfl, hx⟩
    · exact mem_union_left _ (mem_image.2 ⟨x,
        mem_filter.2 ⟨mem_erase.2 ⟨fun e => hne' (by rw [e]), mem_univ _⟩, hy, hT _ huT⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨y,
        mem_filter.2 ⟨mem_erase.2 ⟨fun e => hne' (by rw [e]), mem_univ _⟩, hx, hT _ huT⟩, rfl⟩)
  have hpos := hT _ hv
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (add_le_add card_image_le card_image_le))
  have hle : ∀ (s : Finset (Fin (N + 1))) (f : Fin (N + 1) → ℕ) (p : Fin (N + 1) → Prop),
      (∀ x, p x → 0 < f x) → (s.filter p).card ≤ ∑ x ∈ s, f x := fun s f p hp => by
    rw [card_filter]
    exact sum_le_sum fun x _ => by
      split_ifs with hx
      · exact hp x hx
      · exact Nat.zero_le _
  have hrow := hle (univ.erase a) (fun x => d (x, b)) (fun x => b ≠ Fin.last N ∧ 0 < d (x, b))
    fun x hx => hx.2
  have hcol := hle (univ.erase b) (fun y => d (a, y)) (fun y => a ≠ 0 ∧ 0 < d (a, y))
    fun y hy => hy.2
  by_cases hb : b = Fin.last N
  · have ha : a ≠ 0 := fun e => hne (by rw [e, hb])
    have hs := h.col_sum a ha
    rw [← add_sum_erase univ _ (mem_univ b)] at hs
    simp only [ne_eq, hb, not_true_eq_false, false_and, filter_false, card_empty, ha,
      not_false_eq_true, true_and, if_false, if_true] at hcard hrow hcol hs hpos ⊢
    omega
  · have hs := h.row_sum b hb
    rw [← add_sum_erase univ _ (mem_univ a)] at hs
    by_cases ha : a = 0
    · simp only [ne_eq, hb, not_true_eq_false, false_and, filter_false, card_empty, ha,
        not_false_eq_true, true_and, if_false, if_true] at hcard hrow hcol hs hpos ⊢
      omega
    · have hs' := h.col_sum a ha
      rw [← add_sum_erase univ _ (mem_univ b)] at hs'
      simp only [ne_eq, hb, ha, not_false_eq_true, true_and, if_false] at hcard hrow hcol hs hs' ⊢
      omega

/-- The ends of a finite set of cells, cell by cell. -/
private theorem ends_coe (T : Finset (Fin (N + 1) × Fin (N + 1))) :
    colEnds d ↑T + rowEnds d ↑T =
      ∑ v ∈ T, ((if v.1 = 0 then d v else 0) + if v.2 = Fin.last N then d v else 0) := by
  classical
  rw [sum_add_distrib, colEnds, rowEnds]
  simp only [Set.indicator_apply, mem_coe]
  congr 1
  · refine ((Fintype.sum_ite_mem T _).symm.trans ?_).symm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single 0 fun x hx =>
      sum_eq_zero fun y _ => by simp [hx]]
    simp
  · refine ((Fintype.sum_ite_mem T _).symm.trans ?_).symm
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single (Fin.last N) fun y hy => by simp [hy]]
    simp

/-- **Every marked cell but the corner lies in a part with at most two ends.** -/
theorem IsWinged.exists_part_ends_le_two (h : IsWinged d) {v : Fin (N + 1) × Fin (N + 1)}
    (hv : 0 < d v) (hne : v ≠ (0, Fin.last N)) :
    ∃ S, IsWingPart d S ∧ v ∈ S ∧ colEnds d S + rowEnds d S ≤ 2 := by
  classical
  let good : Finset (Finset (Fin (N + 1) × Fin (N + 1))) := univ.filter fun T =>
    v ∈ T ∧ (∀ u ∈ T, 0 < d u ∧ u ≠ (0, Fin.last N)) ∧
      2 * T.card ≤ ∑ u ∈ T, (T.filter (Neighbour u)).card + 2
  have hgood : good.Nonempty :=
    ⟨{v}, mem_filter.2 ⟨mem_univ _, mem_singleton_self v,
      fun u hu => mem_singleton.1 hu ▸ ⟨hv, hne⟩, by rw [card_singleton]; omega⟩⟩
  obtain ⟨T, hT, hmax⟩ := good.exists_max_image card hgood
  simp only [good, mem_filter, mem_univ, true_and] at hT hmax
  obtain ⟨hvT, hmem, hcount⟩ := hT
  -- a neighbour outside would enlarge the set
  have hclosed : ∀ a ∈ T, ∀ b, 0 < d b → b ≠ (0, Fin.last N) → Neighbour a b → b ∈ T := by
    intro a ha b hb hbne hab
    by_contra hbT
    have hbig := hmax (insert b T) ⟨mem_insert_of_mem hvT, fun u hu => ?_, ?_⟩
    · rw [card_insert_of_notMem hbT] at hbig
      omega
    · rcases mem_insert.1 hu with rfl | hu
      exacts [⟨hb, hbne⟩, hmem u hu]
    · have hold : ∀ u ∈ T, ((insert b T).filter (Neighbour u)).card =
          (T.filter (Neighbour u)).card + if Neighbour u b then 1 else 0 := fun u _ => by
        rw [filter_insert]
        split_ifs
        · rw [card_insert_of_notMem fun hm => hbT (mem_filter.1 hm).1]
        · rw [add_zero]
      have h1 : 1 ≤ ((insert b T).filter (Neighbour b)).card :=
        card_pos.2 ⟨a, mem_filter.2 ⟨mem_insert_of_mem ha, hab.symm⟩⟩
      have h2 : 1 ≤ ∑ u ∈ T, if Neighbour u b then 1 else 0 :=
        le_of_eq_of_le (if_pos hab).symm
          (single_le_sum (f := fun u => if Neighbour u b then 1 else 0) (fun _ _ => Nat.zero_le _) ha)
      rw [card_insert_of_notMem hbT, sum_insert hbT, sum_congr rfl hold, sum_add_distrib]
      omega
  refine ⟨↑T, ⟨fun u hu => (hmem u hu).1, fun u hu => (hmem u hu).2, fun u hu hlast x hx => ?_,
    fun u hu hzero y hy => ?_⟩, hvT, ?_⟩
  · by_cases e : (x, u.2) = u
    · rwa [e]
    · exact hclosed u hu _ hx (fun e' => hlast (congrArg Prod.snd e' :)) ⟨e, Or.inl ⟨rfl, hlast⟩⟩
  · by_cases e : (u.1, y) = u
    · rwa [e]
    · exact hclosed u hu _ hy (fun e' => hzero (congrArg Prod.fst e' :)) ⟨e, Or.inr ⟨rfl, hzero⟩⟩
  · rw [ends_coe]
    have := sum_le_sum fun u (hu : u ∈ T) =>
      card_neighbour_add_le h (fun u hu => (hmem u hu).1) hu (hmem u hu).2
    rw [sum_add_distrib, sum_const, smul_eq_mul] at this
    omega

end Grid
