/-
Lemmas only: the states off a lattice point with four marked cells and a row free of other marks.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Grid.HopfSum.Exact

/-!
# A row with no marks away from a lattice point

Let all four cells at a lattice point be marked and let one of the two rows at it carry no other
mark.  Rectangles with a side on the point give a homotopy on the states off the point from the
identity to a composite through the states at the point, so the complex of the former is exact
as soon as that of the latter is, on any set of states closed under the rectangles avoiding the
marks outside that row (`Grid.isExactWithin_off_of_upper_row`,
`Grid.isExactWithin_off_of_lower_row`).
-/

open Finsupp

namespace Grid

variable {n : ℕ} {k : Type*} [CommRing k] (S : SignAssignment n) {Q : Set (Fin n × Fin n)}
  {w : Fin n × Fin n → k}

/-- With weight zero on `Q` and one elsewhere, a rectangle has weight one when it avoids `Q` and
zero otherwise. -/
theorem cellWeight_indicator (hw0 : ∀ p ∈ Q, w p = 0) (hw1 : ∀ p ∉ Q, w p = 1) (r : RectB n)
    [Decidable (r.Avoids Q)] : cellWeight w r.chain = if r.Avoids Q then 1 else 0 := by
  split_ifs with h
  · refine Finset.prod_eq_one fun p _ => ?_
    by_cases hp : p ∈ Q
    · rw [h p hp, Int.toNat_zero, pow_zero]
    · rw [hw1 p hp, one_pow]
  · simp only [RectB.Avoids, not_forall] at h
    obtain ⟨p, hp, hr⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    rw [hw0 p hp, zero_pow]
    have := r.chain_nonneg p
    omega

/-- With weight zero on `Q` and one elsewhere the weighted boundary is the count of the rectangles
avoiding `Q`. -/
theorem weightedBoundary_eq_avoidingBoundary (hw0 : ∀ p ∈ Q, w p = 0)
    (hw1 : ∀ p ∉ Q, w p = 1) : weightedBoundary S w = avoidingBoundary k S.sign Q := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, weightedBoundary, rectCount_single,
    avoidingBoundary_single, cellWeight_indicator hw0 hw1]
  rw [← Finset.filter_filter, Finset.sum_filter (p := fun r : EmptyRectB n => r.rect.Avoids Q)]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [smul_single, zsmul_eq_mul, mul_one]
  · rw [single_zero, smul_zero]

/-- The square of the count of rectangles avoiding `Q` vanishes if every row and column meets
`Q`. -/
theorem avoidingBoundary_avoidingBoundary_of_lines (hn : 2 ≤ n) (hr : ∀ u, ∃ i, (i, u) ∈ Q)
    (hc : ∀ i, ∃ u, (i, u) ∈ Q) (z : Equiv.Perm (Fin n) →₀ k) :
    avoidingBoundary k S.sign Q (avoidingBoundary k S.sign Q z) = 0 := by
  classical
  let v : Fin n × Fin n → k := fun p => if p ∈ Q then 0 else 1
  have hp : potential v = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨a, ha⟩ := hr i
    obtain ⟨b, hb⟩ := hc i
    have e1 : ∏ x, v (x, i) = 0 := Finset.prod_eq_zero (Finset.mem_univ a) (if_pos ha)
    have e2 : ∏ x, v (i, x) = 0 := Finset.prod_eq_zero (Finset.mem_univ b) (if_pos hb)
    rw [e1, e2, sub_zero]
  have h := LinearMap.congr_fun (weightedBoundary_comp_weightedBoundary S hn v) z
  rwa [weightedBoundary_eq_avoidingBoundary S (w := v) (fun p hp => if_pos hp)
    (fun p hp => if_neg hp), hp, zero_smul, LinearMap.zero_apply] at h

/-- A block operator maps the chains of one set of states into those of another if the rectangles
it counts do. -/
theorem blockOp_mem_supported {c : Fin n × Fin n} {m : ℤ × ℤ × ℤ × ℤ}
    (hw0 : ∀ p ∈ Q, w p = 0) {A B : Set (Equiv.Perm (Fin n))}
    (h : ∀ e : EmptyRectB n, blockMult c e.rect.chain = m →
      (∀ p ∈ Q, p ∉ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) → e.rect.chain p = 0) →
      e.src ∈ A → e.tgt ∈ B)
    {z : Equiv.Perm (Fin n) →₀ k} (hz : z ∈ supported k k A) :
    blockOp S w c m z ∈ supported k k B := by
  classical
  rw [supported_eq_span_single] at hz
  refine Submodule.span_induction (p := fun z _ => blockOp S w c m z ∈ supported k k B)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x, hx, rfl⟩
    rw [blockOp, rectCount_single]
    refine Submodule.sum_mem _ fun e he => ?_
    by_cases hm : blockMult c e.rect.chain = m
    · rw [if_pos hm]
      by_cases h0 : cellWeight (offBlock w c) e.rect.chain = 0
      · simp [h0]
      refine zsmul_mem (single_mem_supported k _
        (h e hm (fun p hp hpb => ?_) ((Finset.mem_filter.1 he).2 ▸ hx))) _
      by_contra hne
      refine h0 (Finset.prod_eq_zero (Finset.mem_univ p) ?_)
      rw [offBlock, if_neg hpb, hw0 p hp, zero_pow]
      have := e.rect.chain_nonneg p
      omega
    · simp [hm]
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro a b _ hb
    rw [map_smul]
    exact Submodule.smul_mem _ a hb

/-- With all four cells at the point in `Q` only the rectangles with no cell there count. -/
theorem blockOp_zero_eq_avoidingBoundary (hn : 2 ≤ n) {c : Fin n × Fin n}
    (hblock : ∀ p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
      (c.1, predCircle c.2)} : Finset (Fin n × Fin n)), p ∈ Q)
    (hw0 : ∀ p ∈ Q, w p = 0) (hw1 : ∀ p ∉ Q, w p = 1) :
    blockOp S w c (0, 0, 0, 0) = avoidingBoundary k S.sign Q := by
  rw [← weightedBoundary_eq_avoidingBoundary S hw0 hw1, weightedBoundary_eq_sum_blockOp S w c hn,
    Finset.sum_eq_single (0, 0, 0, 0)]
  · simp [blockMonomial]
  · intro m hm hne
    have h1 := hw0 _ (hblock _ (by simp : c ∈ _))
    have h2 := hw0 _ (hblock (predCircle c.1, predCircle c.2) (by simp))
    have h3 := hw0 _ (hblock (predCircle c.1, c.2) (by simp))
    have h4 := hw0 _ (hblock (c.1, predCircle c.2) (by simp))
    simp only [blockClasses, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [blockMonomial, h1, h2, h3, h4]
  · intro h
    simp [blockClasses] at h

/-- The product of the weights outside the block is one in a row free of other marks. -/
theorem rowProd_eq_one {c : Fin n × Fin n} {u : Fin n} (hu : u = c.2 ∨ u = predCircle c.2)
    (hrow : ∀ i, (i, u) ∈ Q → i = c.1 ∨ i = predCircle c.1) (hw1 : ∀ p ∉ Q, w p = 1) :
    rowProd c w u = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold offBlock
  split_ifs with h
  · rfl
  · refine hw1 _ fun hi => h ?_
    rcases hrow i hi with e | e <;> rcases hu with e' | e' <;> subst e e' <;> simp

open Classical in
/-- **Upper row free.**  If all four cells at `c` are marked and the upper row has no other mark,
the states off `c` in a set closed under the rectangles avoiding the marks outside that row are
exact when those through `c` are. -/
theorem isExactWithin_off_of_upper_row (hn : 2 ≤ n) {c : Fin n × Fin n}
    (hblock : ∀ p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
      (c.1, predCircle c.2)} : Finset (Fin n × Fin n)), p ∈ Q)
    (hrow : ∀ i, (i, c.2) ∈ Q → i = c.1 ∨ i = predCircle c.1)
    {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder {p | p ∈ Q ∧ p.2 ≠ c.2} C)
    (hX : IsExactWithin (avoidingBoundary k S.sign Q) {x | x ∈ C ∧ x c.1 = c.2}) :
    IsExactWithin (avoidingBoundary k S.sign Q) {x | x ∈ C ∧ ¬ x c.1 = c.2} := by
  set w : Fin n × Fin n → k := fun p => if p ∈ Q then 0 else 1 with hw
  have hw0 : ∀ p ∈ Q, w p = 0 := fun p hp => if_pos hp
  have hw1 : ∀ p ∉ Q, w p = 1 := fun p hp => if_neg hp
  rw [← blockOp_zero_eq_avoidingBoundary S hn hblock hw0 hw1] at hX ⊢
  -- the rectangles of a vector with no cell in the lower row keep `C`
  have hkeep : ∀ e : EmptyRectB n, (blockMult c e.rect.chain).2.1 = 0 →
      (blockMult c e.rect.chain).2.2.2 = 0 →
      (∀ p ∈ Q, p ∉ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) → e.rect.chain p = 0) →
      (e.src ∈ C ↔ e.tgt ∈ C) := by
    intro e h2 h4 hout
    refine hC e fun p hp => ?_
    by_cases hpb : p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpb
      rcases hpb with rfl | rfl | rfl | rfl
      · exact absurd rfl hp.2
      · exact h2
      · exact absurd rfl hp.2
      · exact h4
    · exact hout p hp.1 hpb
  -- composites with a given total vector
  have hsum := fun m z => LinearMap.congr_fun (sum_blockOp_comp_blockOp S w c hn m) z
  refine hX.of_homotopy (h := blockOp S w c (1, 0, 1, 0)) (φ := blockOp S w c (0, 0, 1, 0))
    (ψ := blockOp S w c (1, 0, 0, 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      (through_iff_of_blockMult_eq_zero hm).1 he.2⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      fun h => he.2 ((through_iff_of_blockMult_eq_zero hm).2 h)⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    refine ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1, fun h => ?_⟩
    have := blockMult_of_tgt_through h
    simp [hm] at this
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      tgt_through_of_blockMult (by simp [hm])⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    refine ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1, fun h => ?_⟩
    have := blockMult_of_tgt_through h
    simp [hm] at this
  · intro z hz
    have h0 : blockOp S w c (1, 0, 0, 0) z = 0 := by
      have := blockOp_mem_supported S (w := w) (c := c) (m := (1, 0, 0, 0)) hw0
        (A := {x | x ∈ C ∧ ¬ x c.1 = c.2}) (B := ∅)
        (fun e hm _ he => absurd (src_through_of_blockMult (by simp [hm])) he.2) hz
      rwa [supported_empty, Submodule.mem_bot] at this
    have h := hsum (1, 0, 1, 0) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn,
      rowProd_eq_one (.inl rfl) hrow hw1, h0] at h
    linear_combination (norm := module) h
  · intro z _
    have h := hsum (0, 0, 1, 0) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn] at h
    linear_combination (norm := module) h
  · intro z _
    have h := hsum (1, 0, 0, 0) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn] at h
    linear_combination (norm := module) h

open Classical in
/-- **Lower row free.**  If all four cells at `c` are marked and the lower row has no other mark,
the states off `c` in a set closed under the rectangles avoiding the marks outside that row are
exact when those through `c` are. -/
theorem isExactWithin_off_of_lower_row (hn : 2 ≤ n) {c : Fin n × Fin n}
    (hblock : ∀ p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
      (c.1, predCircle c.2)} : Finset (Fin n × Fin n)), p ∈ Q)
    (hrow : ∀ i, (i, predCircle c.2) ∈ Q → i = c.1 ∨ i = predCircle c.1)
    {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder {p | p ∈ Q ∧ p.2 ≠ predCircle c.2} C)
    (hX : IsExactWithin (avoidingBoundary k S.sign Q) {x | x ∈ C ∧ x c.1 = c.2}) :
    IsExactWithin (avoidingBoundary k S.sign Q) {x | x ∈ C ∧ ¬ x c.1 = c.2} := by
  set w : Fin n × Fin n → k := fun p => if p ∈ Q then 0 else 1 with hw
  have hw0 : ∀ p ∈ Q, w p = 0 := fun p hp => if_pos hp
  have hw1 : ∀ p ∉ Q, w p = 1 := fun p hp => if_neg hp
  rw [← blockOp_zero_eq_avoidingBoundary S hn hblock hw0 hw1] at hX ⊢
  have hkeep : ∀ e : EmptyRectB n, (blockMult c e.rect.chain).1 = 0 →
      (blockMult c e.rect.chain).2.2.1 = 0 →
      (∀ p ∈ Q, p ∉ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n)) → e.rect.chain p = 0) →
      (e.src ∈ C ↔ e.tgt ∈ C) := by
    intro e h1 h3 hout
    refine hC e fun p hp => ?_
    by_cases hpb : p ∈ ({c, (predCircle c.1, predCircle c.2), (predCircle c.1, c.2),
        (c.1, predCircle c.2)} : Finset (Fin n × Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpb
      rcases hpb with rfl | rfl | rfl | rfl
      · exact h1
      · exact absurd rfl hp.2
      · exact h3
      · exact absurd rfl hp.2
    · exact hout p hp.1 hpb
  have hsum := fun m z => LinearMap.congr_fun (sum_blockOp_comp_blockOp S w c hn m) z
  refine hX.of_homotopy (h := blockOp S w c (0, 1, 0, 1)) (φ := blockOp S w c (0, 0, 0, 1))
    (ψ := blockOp S w c (0, 1, 0, 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      (through_iff_of_blockMult_eq_zero hm).1 he.2⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      fun h => he.2 ((through_iff_of_blockMult_eq_zero hm).2 h)⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    refine ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1, fun h => ?_⟩
    have := blockMult_of_tgt_through h
    simp [hm] at this
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    exact ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1,
      tgt_through_of_blockMult (by simp [hm])⟩
  · refine fun z hz => blockOp_mem_supported S hw0 (fun e hm hout he => ?_) hz
    refine ⟨(hkeep e (by rw [hm]) (by rw [hm]) hout).1 he.1, fun h => ?_⟩
    have := blockMult_of_tgt_through h
    simp [hm] at this
  · intro z hz
    have h0 : blockOp S w c (0, 1, 0, 0) z = 0 := by
      have := blockOp_mem_supported S (w := w) (c := c) (m := (0, 1, 0, 0)) hw0
        (A := {x | x ∈ C ∧ ¬ x c.1 = c.2}) (B := ∅)
        (fun e hm _ he => absurd (src_through_of_blockMult (by simp [hm])) he.2) hz
      rwa [supported_empty, Submodule.mem_bot] at this
    have h := hsum (0, 1, 0, 1) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn,
      rowProd_eq_one (.inr rfl) hrow hw1, h0] at h
    linear_combination (norm := module) h
  · intro z _
    have h := hsum (0, 0, 0, 1) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn] at h
    linear_combination (norm := module) h
  · intro z _
    have h := hsum (0, 1, 0, 0) z
    simp (config := {decide := true}) [blockClasses, blockOp_eq_zero, blockConst_eq c w hn] at h
    linear_combination (norm := module) h

end Grid
