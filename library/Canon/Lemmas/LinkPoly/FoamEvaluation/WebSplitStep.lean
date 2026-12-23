/-
Square steps between webs with cut segments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebSplit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Square steps of cut webs

If the sides of the quadrilateral of a square step are not cut, the cut webs differ by the same
square step.

* `GlFoam.IsSquareStep.split`: the step of the cut webs.
-/

namespace GlFoam

variable {Γ Γ₁ : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ → ℕ}

/-- A segment is not inside a pair of points. -/
theorem not_segment_subset_pair {a b : ℝ × ℝ} (hab : a ≠ b) :
    ¬ segment ℝ a b ⊆ ({a, b} : Set (ℝ × ℝ)) := fun h => by
  have hm : AffineMap.lineMap a b (1 / 2 : ℝ) ∈ segment ℝ a b := by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  rcases h hm with hh | hh
  · rcases AffineMap.lineMap_eq_left_iff.1 hh with hh | hh
    exacts [hab hh, by norm_num at hh]
  · rcases AffineMap.lineMap_eq_right_iff.1 (Set.mem_singleton_iff.1 hh) with hh | hh
    exacts [hab hh, by norm_num at hh]

/-- A segment of one of two cut webs is a piece of a segment of one of the two. -/
theorem exists_union_piece (κ : ℝ × ℝ → ℝ × ℝ → ℕ) (Γ Γ₁ : PlaneWeb)
    (y : Fin (Γ.split κ).numEdges ⊕ Fin (Γ₁.split κ).numEdges) :
    ∃ x i, i ≤ κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) ∧
      unionTail Γ Γ₁ x ≠ unionHead Γ Γ₁ x ∧
      unionTail (Γ.split κ) (Γ₁.split κ) y =
        cutPoint κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) i ∧
      unionHead (Γ.split κ) (Γ₁.split κ) y =
        cutPoint κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) (i + 1) := by
  rcases y with y | y
  · exact ⟨.inl (Γ.splitEquiv κ y).1, (Γ.splitEquiv κ y).2,
      Nat.le_of_lt_succ (Γ.splitEquiv κ y).2.isLt, Γ.tail_ne_head _, rfl, rfl⟩
  · exact ⟨.inr (Γ₁.splitEquiv κ y).1, (Γ₁.splitEquiv κ y).2,
      Nat.le_of_lt_succ (Γ₁.splitEquiv κ y).2.isLt, Γ₁.tail_ne_head _, rfl, rfl⟩

/-- Where no segment runs against another, the flow of a cut web is the sum of those of the
segments, over any set of pairs of points that holds their ends. -/
theorem PlaneWeb.sum_split_eq (Γ : PlaneWeb) (κ : ℝ × ℝ → ℝ × ℝ → ℕ)
    (U : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hU : ∀ e, (Γ.tail e, Γ.head e) ∈ U)
    (hrev : ∀ u ∈ U, ∀ e, ¬ (Γ.tail e = u.2 ∧ Γ.head e = u.1)) (p q : ℝ × ℝ) :
    open Classical in
    ∑ x ∈ Finset.univ.filter (fun x => (Γ.split κ).tail x = p ∧ (Γ.split κ).head x = q),
        ((Γ.split κ).thickness x : ℤ) =
      ∑ u ∈ U, Γ.netFlow u.1 u.2 * ∑ i : Fin (κ u.1 u.2 + 1),
        if cutPoint κ u.1 u.2 i = p ∧ cutPoint κ u.1 u.2 (i + 1) = q then 1 else 0 := by
  classical
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (Γ.splitEquiv κ) _ (fun a =>
      if cutPoint κ (Γ.tail a.1) (Γ.head a.1) a.2 = p ∧
        cutPoint κ (Γ.tail a.1) (Γ.head a.1) (a.2 + 1) = q then (Γ.thickness a.1 : ℤ) else 0)
      fun x => ?_).trans ?_
  · exact if_congr Iff.rfl rfl rfl
  rw [Fintype.sum_sigma,
    ← Finset.sum_fiberwise_of_maps_to (t := U) (g := fun e => (Γ.tail e, Γ.head e))
      fun e _ => hU e]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [netFlow, Finset.filter_eq_empty_iff.2 fun e _ => hrev u hu e, Finset.sum_empty, sub_zero,
    Finset.sum_mul]
  refine Finset.sum_congr (Finset.filter_congr fun e _ => Prod.ext_iff) fun e he => ?_
  obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 he).2
  rw [← ht, ← hh, Finset.mul_sum]
  simp

/-- **Square steps with uncut sides go to square steps of the cut webs.** -/
theorem IsSquareStep.split (hs : IsSquareStep Γ Γ₁ P)
    (hκ : ∀ j, κ (P j) (P (j + 1)) = 0 ∧ κ (P (j + 1)) (P j) = 0) :
    IsSquareStep (Γ.split κ) (Γ₁.split κ) P := by
  classical
  have hmeet : ∀ x y, (unionTail (Γ.split κ) (Γ₁.split κ) x = unionTail (Γ.split κ) (Γ₁.split κ) y ∧
      unionHead (Γ.split κ) (Γ₁.split κ) x = unionHead (Γ.split κ) (Γ₁.split κ) y) ∨
      segment ℝ (unionTail (Γ.split κ) (Γ₁.split κ) x) (unionHead (Γ.split κ) (Γ₁.split κ) x) ∩
          segment ℝ (unionTail (Γ.split κ) (Γ₁.split κ) y)
            (unionHead (Γ.split κ) (Γ₁.split κ) y) ⊆
        ({unionTail (Γ.split κ) (Γ₁.split κ) x, unionHead (Γ.split κ) (Γ₁.split κ) x} :
            Set (ℝ × ℝ)) ∩
          {unionTail (Γ.split κ) (Γ₁.split κ) y, unionHead (Γ.split κ) (Γ₁.split κ) y} := by
    intro x y
    obtain ⟨a, i, hi, ha, h1, h2⟩ := exists_union_piece κ Γ Γ₁ x
    obtain ⟨b, k, hk, hb, h3, h4⟩ := exists_union_piece κ Γ Γ₁ y
    rw [h1, h2, h3, h4]
    by_cases h : unionTail Γ Γ₁ a = unionTail Γ Γ₁ b ∧ unionHead Γ Γ₁ a = unionHead Γ Γ₁ b ∧ i = k
    · exact .inl ⟨by rw [h.1, h.2.1, h.2.2], by rw [h.1, h.2.1, h.2.2]⟩
    · exact .inr (piece_inter κ ha hb (hs.meet a b) hi hk h)
  refine ⟨hs.convex, fun p q => ?_, hmeet, fun x y h => ?_, fun y => ?_, fun p => ?_⟩
  · set U := Finset.univ.image fun x => (unionTail Γ Γ₁ x, unionHead Γ Γ₁ x)
    set S := fun a b : ℝ × ℝ =>
      ((Finset.univ.filter fun j => P j = a ∧ P (j + 1) = b).card : ℤ) with hS
    set m := fun (p q : ℝ × ℝ) (u : (ℝ × ℝ) × (ℝ × ℝ)) => ∑ i : Fin (κ u.1 u.2 + 1),
      if cutPoint κ u.1 u.2 i = p ∧ cutPoint κ u.1 u.2 (i + 1) = q then (1 : ℤ) else 0 with hm
    have hrev : ∀ u ∈ U, ∀ x, ¬ (unionTail Γ Γ₁ x = u.2 ∧ unionHead Γ Γ₁ x = u.1) := by
      intro u hu x
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hu
      exact hs.not_against x y
    have hU : ∀ x, (unionTail Γ Γ₁ x, unionHead Γ Γ₁ x) ∈ U := fun x =>
      Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hside : ∀ a b, S a b - S b a ≠ 0 → κ a b = 0 := fun a b h => by
      by_contra hk
      have h0 : ∀ j, ¬ (P j = a ∧ P (j + 1) = b) ∧ ¬ (P j = b ∧ P (j + 1) = a) := fun j =>
        ⟨fun hj => hk (hj.1 ▸ hj.2 ▸ (hκ j).1), fun hj => hk (hj.1 ▸ hj.2 ▸ (hκ j).2)⟩
      refine h ?_
      simp [hS, Finset.filter_eq_empty_iff.2 fun j _ => (h0 j).1,
        Finset.filter_eq_empty_iff.2 fun j _ => (h0 j).2]
    have hdiff : ∀ p q, ∑ u ∈ U, (S u.1 u.2 - S u.2 u.1) * m p q u =
        if (p, q) ∈ U then S p q - S q p else 0 := by
      intro p q
      rw [← Finset.sum_ite_eq' U (p, q) fun u => S u.1 u.2 - S u.2 u.1]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h0 : S u.1 u.2 - S u.2 u.1 = 0
      · rw [h0, zero_mul, ite_self]
      have hk := hside _ _ h0
      simp only [hm]
      rw [show (∑ i : Fin (κ u.1 u.2 + 1), if cutPoint κ u.1 u.2 i = p ∧
          cutPoint κ u.1 u.2 (i + 1) = q then (1 : ℤ) else 0) =
          if u.1 = p ∧ u.2 = q then 1 else 0 from ?_]
      · simp only [mul_ite, mul_one, mul_zero, Prod.ext_iff]
      have hl := cutPoint_last κ u.1 u.2
      rw [hk] at hl
      refine (Finset.sum_eq_single 0 (fun i _ hne => absurd (Fin.ext (by omega)) hne) (by simp)).trans
        ?_
      simp only [Fin.val_zero, cutPoint_zero, hl, zero_add]
    have hnet : ∀ u ∈ U, Γ₁.netFlow u.1 u.2 = Γ.netFlow u.1 u.2 + (S u.1 u.2 - S u.2 u.1) :=
      fun u _ => (hs.step u.1 u.2).trans (add_sub_assoc _ _ _)
    have hF : ∀ p q, ∑ u ∈ U, Γ₁.netFlow u.1 u.2 * m p q u =
        ∑ u ∈ U, Γ.netFlow u.1 u.2 * m p q u + if (p, q) ∈ U then S p q - S q p else 0 := by
      intro p q
      rw [← hdiff, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u hu => by rw [hnet u hu, add_mul]
    rw [PlaneWeb.netFlow, PlaneWeb.netFlow,
      Γ.sum_split_eq κ U (fun e => hU (.inl e)) (fun u hu e => hrev u hu (.inl e)),
      Γ.sum_split_eq κ U (fun e => hU (.inl e)) (fun u hu e => hrev u hu (.inl e)),
      Γ₁.sum_split_eq κ U (fun e => hU (.inr e)) (fun u hu e => hrev u hu (.inr e)),
      Γ₁.sum_split_eq κ U (fun e => hU (.inr e)) (fun u hu e => hrev u hu (.inr e))]
    have h1 := hF p q
    have h2 := hF q p
    simp only [hm, hS] at h1 h2 ⊢
    rw [h1, h2]
    by_cases hpq : (p, q) ∈ U
    · have hqp : (q, p) ∉ U := fun h => by
        obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
        exact hrev _ hpq x (Prod.ext_iff.1 hx)
      rw [if_pos hpq, if_neg hqp]
      ring
    by_cases hqp : (q, p) ∈ U
    · rw [if_neg hpq, if_pos hqp]
      ring
    have hzero : ∀ G : PlaneWeb, (∀ e, (G.tail e, G.head e) ∈ U) → G.netFlow p q = 0 := by
      intro G hG
      rw [PlaneWeb.netFlow, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
      · intro e he
        exact absurd ((Finset.mem_filter.1 he).2.1 ▸ (Finset.mem_filter.1 he).2.2 ▸ hG e) hqp
      · intro e he
        exact absurd ((Finset.mem_filter.1 he).2.1 ▸ (Finset.mem_filter.1 he).2.2 ▸ hG e) hpq
    have hst := hs.step p q
    rw [hzero Γ fun e => hU (.inl e), hzero Γ₁ fun e => hU (.inr e)] at hst
    rw [if_neg hpq, if_neg hqp]
    linarith
  · obtain ⟨a, i, hi, ha, h1, h2⟩ := exists_union_piece κ Γ Γ₁ x
    have hne : unionTail (Γ.split κ) (Γ₁.split κ) x ≠ unionHead (Γ.split κ) (Γ₁.split κ) x := by
      rw [h1, h2]
      exact fun h => absurd (cutPoint_injective κ ha h) (by omega)
    rcases hmeet x y with h' | h'
    · exact hne (h.1.trans h'.2.symm)
    · refine not_segment_subset_pair hne fun z hz => (h' ⟨hz, ?_⟩).1
      rwa [← h.1, ← h.2, segment_symm]
  · obtain ⟨a, i, hi, ha, h1, h2⟩ := exists_union_piece κ Γ Γ₁ y
    rw [h1, h2]
    rcases hs.quad a with ⟨j, hj⟩ | hq
    · have hk : κ (unionTail Γ Γ₁ a) (unionHead Γ Γ₁ a) = 0 := by
        rcases Set.pair_eq_pair_iff.1 hj with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
        exacts [(hκ j).1, (hκ j).2]
      have hl := cutPoint_last κ (unionTail Γ Γ₁ a) (unionHead Γ Γ₁ a)
      rw [hk] at hl
      obtain rfl : i = 0 := by omega
      exact .inl ⟨j, by rw [cutPoint_zero, hl, hj]⟩
    · refine .inr fun z hz => ?_
      have := hq ⟨hz.1, piece_subset κ hi hz.2⟩
      exact ⟨this.1, end_mem_piece κ ha this.2 hz.2⟩
  · set N := {q | ∃ x, (unionTail Γ Γ₁ x = p ∧ unionHead Γ Γ₁ x = q) ∨
      (unionTail Γ Γ₁ x = q ∧ unionHead Γ Γ₁ x = p)}
    -- a piece at `p` is at an end of its segment, or the neighbours are the two next cut points
    by_cases hp : ∃ x n, 0 < n ∧ n ≤ κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) ∧
        unionTail Γ Γ₁ x ≠ unionHead Γ Γ₁ x ∧
        cutPoint κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) n = p
    · obtain ⟨x, n, h0, h1, hx, rfl⟩ := hp
      refine (Set.ncard_le_ncard (t := ({cutPoint κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) (n + 1),
        cutPoint κ (unionTail Γ Γ₁ x) (unionHead Γ Γ₁ x) (n - 1)} : Set (ℝ × ℝ))) ?_
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by simp))
      rintro q ⟨y, hy⟩
      obtain ⟨a, i, hi, ha, e1, e2⟩ := exists_union_piece κ Γ Γ₁ y
      rw [e1, e2] at hy
      rcases hy with ⟨hy1, rfl⟩ | ⟨rfl, hy2⟩
      · obtain ⟨t, h, rfl⟩ := eq_of_cutPoint_eq κ hx (hs.meet x a) h0 h1 (by omega) hy1.symm
        exact .inl (by rw [t, h])
      · obtain ⟨t, h, rfl⟩ := eq_of_cutPoint_eq κ hx (hs.meet x a) h0 h1 (by omega) hy2.symm
        exact .inr (by simp [t, h])
    · let φ : ℝ × ℝ → ℝ × ℝ := fun q =>
        if ∃ x, unionTail Γ Γ₁ x = p ∧ unionHead Γ Γ₁ x = q then cutPoint κ p q 1
        else cutPoint κ q p (κ q p)
      have hfin : N.Finite := ((Set.finite_range (unionTail Γ Γ₁)).union
        (Set.finite_range (unionHead Γ Γ₁))).subset fun q ⟨x, hx⟩ =>
          hx.elim (fun h => .inr ⟨x, h.2⟩) fun h => .inl ⟨x, h.1⟩
      refine (Set.ncard_le_ncard (t := φ '' N) ?_ (hfin.image φ)).trans
        ((Set.ncard_image_le hfin).trans (hs.valence p))
      rintro q ⟨y, hy⟩
      obtain ⟨a, i, hi, ha, e1, e2⟩ := exists_union_piece κ Γ Γ₁ y
      rw [e1, e2] at hy
      rcases hy with ⟨hy1, rfl⟩ | ⟨rfl, hy2⟩
      · obtain rfl : i = 0 := by
          by_contra h
          exact hp ⟨a, i, Nat.pos_of_ne_zero h, hi, ha, hy1⟩
        rw [cutPoint_zero] at hy1
        refine ⟨unionHead Γ Γ₁ a, ⟨a, .inl ⟨hy1, rfl⟩⟩, ?_⟩
        rw [show φ (unionHead Γ Γ₁ a) = _ from if_pos ⟨a, hy1, rfl⟩, hy1]
      · obtain rfl : i = κ (unionTail Γ Γ₁ a) (unionHead Γ Γ₁ a) := by
          by_contra h
          exact hp ⟨a, i + 1, i.succ_pos, by omega, ha, hy2⟩
        rw [cutPoint_last] at hy2
        refine ⟨unionTail Γ Γ₁ a, ⟨a, .inr ⟨rfl, hy2⟩⟩, ?_⟩
        rw [show φ (unionTail Γ Γ₁ a) = _ from if_neg fun ⟨x, hx⟩ =>
          hs.not_against x a ⟨hx.1.trans hy2.symm, hx.2⟩, hy2]

end GlFoam
