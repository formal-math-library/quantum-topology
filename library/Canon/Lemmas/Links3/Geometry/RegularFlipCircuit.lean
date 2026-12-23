import Canon.Lemmas.Links3.Geometry.Refinement
import Canon.Published3.PointConfiguration.Flip

/-!
# The circuit of a flip

Two triangulations that are connected by a flip supported on an almost-triangulation arise from each
other by the flip on its circuit.
-/

open Set

namespace Published3.RegularFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {S : Set (Set E)} {l : E → ℝ}

namespace IsWall

variable (W : IsWall A S l)
include W

/-- The convex hulls of the two parts of the circuit have a common point, a sum of the points of
either part with positive weights. -/
theorem exists_weight : ∃ v w : E → ℝ, (∀ y, 0 ≤ v y) ∧ (∀ y, 0 ≤ w y) ∧
    (∀ y, v y ≠ 0 ↔ 0 < l y) ∧ (∀ y, w y ≠ 0 ↔ l y < 0) ∧ ∑ y ∈ A, v y = 1 ∧ ∑ y ∈ A, w y = 1 ∧
    ∑ y ∈ A, v y • y = ∑ y ∈ A, w y • y := by
  obtain ⟨C, hC, hCi⟩ := W.exists_cell
  obtain ⟨x, hx⟩ := W.exists_pos
  have hl := W.isDependence hC hCi
  have hxA : x ∈ A := W.subset C hC (not_not.1 fun h => hx.ne' (hl.1 x h))
  have hpos : 0 < ∑ y ∈ A, (l y)⁺ :=
    Finset.sum_pos' (fun y _ => posPart_nonneg _) ⟨x, hxA, posPart_pos hx⟩
  have h1 : ∑ y ∈ A, (l y)⁺ = ∑ y ∈ A, (l y)⁻ := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [posPart_sub_negPart] using hl.2.1
  have h2 : ∑ y ∈ A, (l y)⁺ • y = ∑ y ∈ A, (l y)⁻ • y := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [← sub_smul, posPart_sub_negPart] using hl.2.2
  have ht := inv_pos.2 hpos
  refine ⟨fun y => (∑ y ∈ A, (l y)⁺)⁻¹ * (l y)⁺, fun y => (∑ y ∈ A, (l y)⁺)⁻¹ * (l y)⁻,
    fun y => mul_nonneg ht.le (posPart_nonneg _), fun y => mul_nonneg ht.le (negPart_nonneg _),
    fun y => by simp [ht.ne'], fun y => by simp [ht.ne'], ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']
  · rw [← Finset.mul_sum, ← h1, inv_mul_cancel₀ hpos.ne']
  · simp only [mul_smul, ← Finset.smul_sum, h2]

/-- A cell that is not a simplex contains both parts of the circuit. -/
theorem subset_of_not_affineIndependent {C : Set E} (hC : C ∈ S)
    (hCi : ¬ AffineIndependent ℝ ((↑) : C → E)) : {y | 0 < l y} ∪ {y | l y < 0} ⊆ C :=
  fun y hy => not_not.1 fun h => hy.elim (fun h' => h'.ne' ((W.isDependence hC hCi).1 y h))
    fun h' => h'.ne ((W.isDependence hC hCi).1 y h)

/-- A cell that contains one part of the circuit is not a simplex. -/
theorem not_affineIndependent {C : Set E} (hC : C ∈ S) (h : {y | l y < 0} ⊆ C) :
    ¬ AffineIndependent ℝ ((↑) : C → E) := fun hCi => by
  obtain ⟨D, hD, hDi⟩ := W.exists_cell
  obtain ⟨v, w, hv0, hw0, hv, hw, hv1, hw1, hvw⟩ := W.exists_weight
  have hlC (y) (hy : 0 < l y) : y ∈ C :=
    W.isSubdivision.mem_of_weight_ne_zero hD hC hv0 (fun y hy => not_not.1 fun h' => hy
      (W.subset_of_not_affineIndependent hD hDi (Or.inl ((hv y).1 h')))) hv1
      ((mem_convexHull_iff_weight (W.subset C hC)).2 ⟨w, hw0, fun y hy => not_not.1 fun h' =>
        hy (h ((hw y).1 h')), hw1, hvw.symm⟩) ((hv y).2 hy)
  refine W.ne_zero ((affineIndependent_iff_dependence (W.subset C hC)).1 hCi l
    ⟨fun y hy => ?_, (W.isDependence hD hDi).2⟩)
  exact le_antisymm (not_lt.1 fun h' => hy (hlC y h')) (not_lt.1 fun h' => hy (h h'))

/-- The positive and the negative coefficients determine a circuit. -/
theorem isCircuit : PointConfiguration.IsCircuit (id : E → E) {y | 0 < l y} {y | l y < 0} := by
  obtain ⟨C, hC, hCi⟩ := W.exists_cell
  have hsub := W.subset_of_not_affineIndependent hC hCi
  have hCA := W.subset C hC
  refine ⟨disjoint_left.2 fun y hy => lt_asymm (show 0 < l y from hy), ?_, fun x hx => ?_⟩
  · obtain ⟨v, w, hv0, hw0, hv, hw, hv1, hw1, hvw⟩ := W.exists_weight
    rw [image_id, image_id]
    exact ⟨_, (mem_convexHull_iff_weight ((subset_union_left.trans hsub).trans hCA)).2
      ⟨v, hv0, fun y hy => not_not.1 fun h => hy ((hv y).1 h), hv1, rfl⟩,
      (mem_convexHull_iff_weight ((subset_union_right.trans hsub).trans hCA)).2
      ⟨w, hw0, fun y hy => not_not.1 fun h => hy ((hw y).1 h), hw1, hvw.symm⟩⟩
  · refine (affineIndependent_iff_dependence ((sdiff_subset.trans hsub).trans hCA)).2 fun w hw => ?_
    obtain ⟨t, rfl⟩ := W.eq_smul hC hCi (hw.mono (sdiff_subset.trans hsub))
    have h := hw.1 x fun h => h.2 rfl
    rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_left (hx.elim (fun h => h.ne') fun h => h.ne)] at h
    rw [h, zero_smul]

/-- The refinements along the two parts of the circuit differ by the flip on it. -/
theorem isFlip : PointConfiguration.IsFlip (id : E → E) {y | 0 < l y} {y | l y < 0}
    (refineAlong S {y | 0 < l y}) (refineAlong S {y | l y < 0}) := by
  set P := {y | 0 < l y}
  set N := {y | l y < 0}
  have hPN {x : E} (hx : x ∈ P) (hx' : x ∈ N) : False := lt_asymm (show 0 < l x from hx) hx'
  have hZ {C : Set E} (hC : C ∈ S) (hCi : ¬ AffineIndependent ℝ ((↑) : C → E)) {x : E}
      (hx : x ∈ P ∪ N) : C \ {x} = (P ∪ N) \ {x} ∪ C \ (P ∪ N) := by
    rw [union_comm, sdiff_union_sdiff_cancel (W.subset_of_not_affineIndependent hC hCi)
      (singleton_subset_iff.2 hx)]
  have hS {σ : Set E} (hσ : σ ∈ S) (hσi : AffineIndependent ℝ ((↑) : σ → E)) {x : E} (hx : x ∈ P) :
      ¬ (P ∪ N) \ {x} ⊆ σ := fun h =>
    W.not_affineIndependent hσ (fun y hy => h ⟨Or.inr hy, fun h' => hPN hx (h' ▸ hy)⟩) hσi
  refine ⟨W.isCircuit, {τ | ∃ C ∈ S, ¬ AffineIndependent ℝ ((↑) : C → E) ∧ τ = C \ (P ∪ N)},
    ?_, ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨C, hC, hCi⟩ := W.exists_cell
    exact ⟨_, C, hC, hCi, rfl⟩
  · rintro _ ⟨C, -, -, rfl⟩
    exact disjoint_sdiff_left
  · ext σ
    constructor
    · rintro ⟨⟨hσ, hσi⟩ | ⟨C, hC, hCi, y, hy, rfl⟩, h⟩
      · exact absurd h (hS hσ hσi hx)
      · obtain rfl : y = x := not_not.1 fun hyx => (h ⟨Or.inl hy, hyx⟩).2 rfl
        exact ⟨_, ⟨C, hC, hCi, rfl⟩, hZ hC hCi (Or.inl hx)⟩
    · rintro ⟨_, ⟨C, hC, hCi, rfl⟩, rfl⟩
      exact ⟨Or.inr ⟨C, hC, hCi, x, hx, (hZ hC hCi (Or.inl hx)).symm⟩, subset_union_left⟩
  · ext σ
    constructor
    · rintro (⟨hσ, hσi⟩ | ⟨C, hC, hCi, y, hy, rfl⟩)
      · exact Or.inl ⟨Or.inl ⟨hσ, hσi⟩, fun x hx => hS hσ hσi hx⟩
      · exact Or.inr ⟨y, hy, _, ⟨C, hC, hCi, rfl⟩, hZ hC hCi (Or.inr hy)⟩
    · rintro (⟨h | ⟨C, hC, hCi, y, hy, rfl⟩, h'⟩ | ⟨y, hy, _, ⟨C, hC, hCi, rfl⟩, rfl⟩)
      · exact Or.inl h
      · exact absurd (hZ hC hCi (Or.inl hy) ▸ subset_union_left) (h' y hy)
      · exact Or.inr ⟨C, hC, hCi, y, hy, (hZ hC hCi (Or.inr hy)).symm⟩

end IsWall

/-- Two triangulations that are connected by a flip supported on an almost-triangulation arise from
each other by the flip on a circuit. -/
theorem IsFlipOn.exists_isFlip {A : Set E} (hA : A.Finite) {S T T' : Set (Set E)}
    (H : IsFlipOn A S T T') :
    ∃ P N : Set E, PointConfiguration.IsFlip (id : E → E) P N T T' := by
  lift A to Finset E using hA
  obtain ⟨C, hC, l, hl, hl0⟩ := H.1.exists_isDependence
  have W := H.1.isWall hC hl hl0
  have H' := H.1.isFlipOn hC hl hl0
  have h1 := W.neg.isFlip
  simp only [Pi.neg_apply, neg_pos, neg_lt_zero] at h1
  have h (U) : U = T ∨ U = T' ↔ _ := (H.2.2 U).symm.trans (H'.2.2 U)
  obtain hT | hT := (h T).1 (Or.inl rfl) <;> obtain hT' | hT' := (h T').1 (Or.inr rfl)
  · exact absurd (hT.trans hT'.symm) H.2.1
  · exact ⟨_, _, hT ▸ hT' ▸ W.isFlip⟩
  · exact ⟨_, _, hT ▸ hT' ▸ h1⟩
  · exact absurd (hT.trans hT'.symm) H.2.1

end Published3.RegularFlip
