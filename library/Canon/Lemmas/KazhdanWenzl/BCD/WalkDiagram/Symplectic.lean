/-
The walk rule of the symplectic fusion label sets.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Canon.Lemmas.KazhdanWenzl.BCD.WalkDiagram.Exponents

/-!
# The symplectic fusion label sets

For `q ^ 2` a primitive root of unity of order `2 (N + M + 1)` and `r = -q ^ (2 N + 1)` the
diagrams with at most `N` rows and at most `M` columns are regular: all nodes are contents of
integers in an interval shorter than the order, and the numerators of the gains vanish at the
contents `-N` and `M` of the boxes outside the rectangle.

* `TubaWenzl.isRegular_symplecticLabels`: the regularity.
-/

namespace TubaWenzl

open Finset

variable {k : Type*} [Field k] {N M : ℕ}

/-- A label has at most `N` rows and `M` columns. -/
theorem mem_symplecticLabels_iff {μ : YoungDiagram} :
    μ ∈ symplecticLabels N M ↔ μ.colLen 0 ≤ N ∧ μ.rowLen 0 ≤ M :=
  Iff.rfl

/-- The content of an addable box is bounded by the two sides. -/
theorem addContent_bounds {μ : YoungDiagram} {i A B : ℕ} (hi : i ∈ addRows μ)
    (hA : μ.colLen 0 ≤ A) (hB : μ.rowLen 0 ≤ B) :
    -(A : ℤ) ≤ addContent μ i ∧ addContent μ i ≤ B := by
  have h1 := mem_range.1 (mem_filter.1 hi).1
  have h2 := μ.rowLen_anti 0 i (Nat.zero_le i)
  simp only [addContent]
  omega

/-- The content of a box is bounded by the two sides. -/
theorem cellContent_bounds {μ : YoungDiagram} {x : ℕ × ℕ} {A B : ℕ} (hx : x ∈ μ)
    (hA : μ.colLen 0 ≤ A) (hB : μ.rowLen 0 ≤ B) :
    1 - (A : ℤ) ≤ cellContent x ∧ cellContent x ≤ (B : ℤ) - 1 := by
  obtain ⟨a, b⟩ := x
  have h1 := YoungDiagram.mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le b) hx)
  have h2 := YoungDiagram.mem_iff_lt_rowLen.1 (μ.up_left_mem (Nat.zero_le a) le_rfl hx)
  simp only [cellContent]
  omega

/-- The content of a removable box is bounded by the two sides. -/
theorem remContent_bounds {μ : YoungDiagram} {i A B : ℕ} (hi : i ∈ remRows μ)
    (hA : μ.colLen 0 ≤ A) (hB : μ.rowLen 0 ≤ B) :
    1 - (A : ℤ) ≤ remContent μ i ∧ remContent μ i ≤ (B : ℤ) - 1 := by
  obtain ⟨x, hx, e⟩ := exists_cell_remContent hi
  rw [← e]
  exact cellContent_bounds hx hA hB

/-- The symplectic fusion label sets are regular for their parameters. -/
theorem isRegular_symplecticLabels (P : Param k)
    (hq : IsPrimitiveRoot ((P.q : k) ^ 2) (2 * (N + M + 1)))
    (hq' : (P.q : k) ^ (2 * (N + M + 1)) = -1)
    (hr : (P.r : k) = -(P.q : k) ^ (2 * N + 1)) :
    P.IsRegular (symplecticLabels N M) := by
  have hη := Param.eta_ne_zero (by omega) hq
  have hr2 : (P.r : k) ^ 2 = (P.q : k) ^ (2 * (2 * (N : ℤ) + 1)) := by
    rw [hr, neg_sq, ← pow_mul, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have hnode := Param.node_eq_content hη hr2
  have heq : ∀ {a b : ℤ}, P.content a = P.content b →
      -(2 * (N : ℤ) + M) ≤ a → a ≤ M → -(2 * (N : ℤ) + M) ≤ b → b ≤ M → a = b :=
    fun h ha ha' hb hb' => Param.eq_of_content_eq hq h
      (abs_lt.2 ⟨by push_cast; omega, by push_cast; omega⟩)
  have hinj : ∀ μ ∈ symplecticLabels N M,
      Set.InjOn (P.node μ) (steps μ) := by
    intro μ hμ s hs t ht e
    rw [hnode, hnode] at e
    rcases s with i | i <;> rcases t with j | j <;>
      simp only [mem_coe, steps, inl_mem_disjSum, inr_mem_disjSum] at hs ht <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := addContent_bounds hs hμ.1 hμ.2
      have := addContent_bounds ht hμ.1 hμ.2
      exact congrArg _ (addContent_injective μ (heq e (by omega) (by omega) (by omega) (by omega)))
    · have := addContent_bounds hs hμ.1 hμ.2
      have := remContent_bounds ht hμ.1 hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      omega
    · have := remContent_bounds hs hμ.1 hμ.2
      have := addContent_bounds ht hμ.1 hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      omega
    · have := remContent_bounds hs hμ.1 hμ.2
      have := remContent_bounds ht hμ.1 hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      exact congrArg _ (remContent_injective μ (by omega))
  refine Param.IsRegular.of_injOn ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mem_symplecticLabels_iff, YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro μ hμ ν hν
    exact ⟨(colLen_mono hν 0).trans hμ.1, (rowLen_mono hν 0).trans hμ.2⟩
  · exact hinj
  · intro μ hμ i hi hout
    have hc := hμ.1
    have hrow := hμ.2
    rw [mem_symplecticLabels_iff, colLen_addRow hi, rowLen_addRow hi] at hout
    have hcase : addContent μ i = -(N : ℤ) ∨ addContent μ i = M := by
      have := mem_range.1 (mem_filter.1 hi).1
      simp only [addContent]
      split_ifs at hout with h1 h2 h2
      all_goals first
        | (subst h2; omega)
        | omega
    refine Param.gain_eq_zero_of_num hη (hinj μ hμ) hi ?_
    rw [P.scale_content]
    rcases hcase with e | e <;> rw [e, hr]
    · refine Or.inl ?_
      rw [← zpow_natCast (P.q : k) (2 * N + 1), neg_mul, ← zpow_add₀ P.q.ne_zero]
      push_cast
      rw [show 2 * (N : ℤ) + 1 + 2 * -(N : ℤ) = 1 by ring, zpow_one, neg_add_cancel]
    · refine Or.inr ?_
      rw [show (2 : ℤ) * (M : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_neg,
        mul_neg, sub_neg_eq_add]
      have h1 : (P.q : k) * (P.q : k) ^ (2 * N + 1) * (P.q : k) ^ (2 * M) = -1 := by
        rw [← hq', ← pow_succ', ← pow_add]
        congr 1
        ring
      have h2 := P.q.ne_zero
      have h3 : (P.q : k) * (P.q : k) ^ (2 * N + 1) ≠ 0 := mul_ne_zero h2 (pow_ne_zero _ h2)
      rw [← mul_inv]
      refine mul_left_cancel₀ h3 ?_
      rw [mul_add, h1, mul_inv_cancel₀ h3, mul_zero]
      ring
  · intro μ hμ i hi hν
    have hc := remContent_bounds (mem_remRows_addRow hi) hν.1 hν.2
    rw [remContent_addRow hi] at hc
    rw [Param.conj_content hη hr2, ← P.content_add_one, ← P.content_sub_one]
    refine Or.inr ⟨fun s hs e => ?_,
      fun e => by have := heq e (by omega) (by omega) (by omega) (by omega); omega,
      fun e => by have := heq e (by omega) (by omega) (by omega) (by omega); omega⟩
    rw [hnode] at e
    rcases s with j | j <;> simp only [steps, inl_mem_disjSum, inr_mem_disjSum] at hs <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at e
    · have := addContent_bounds hs hμ.1 hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      omega
    · have := remContent_bounds hs hμ.1 hμ.2
      have := heq e (by omega) (by omega) (by omega) (by omega)
      exact addContent_ne_remContent hi hs (by omega)
  · intro μ hμ x hx y hy e he h
    have := cellContent_bounds hx hμ.1 hμ.2
    have := cellContent_bounds hy hμ.1 hμ.2
    exact heq h (by omega) (by omega) (by omega) (by omega)

end TubaWenzl
