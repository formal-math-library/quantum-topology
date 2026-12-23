import Canon.Lemmas.Links2.PlanePolygon.Quadrilateral
import Canon.Published2.Polygon.Simple

/-!
# The unit square as a simple polygon

The unit square is a simple polygon, it lies to the left of its sides, and it bounds the closed unit
square.
-/

open Set Complex Filter
open scoped Topology

namespace Published2.PlanePolygon

/-- The unit square is simple. -/
theorem isSimple_square : Polygon.IsSimple square := by
  refine ⟨by norm_num, fun i j h => ?_, fun i j hij z hz => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [square, Complex.ext_iff] at h ⊢
  · obtain ⟨⟨s, ⟨hs0, hs1⟩, rfl⟩, ⟨t, ⟨ht0, ht1⟩, h⟩⟩ := hz
    fin_cases i <;> fin_cases j <;>
      simp [square, finRotate_apply, AffineMap.lineMap_apply, Complex.ext_iff] at h hij ⊢ <;>
      obtain ⟨h1, h2⟩ := h <;> subst_vars <;> norm_num at * <;>
      exact ⟨.inr (by linarith), by linarith⟩

/-- The region that the unit square bounds. -/
theorem inside_union_boundary_square : Jordan.inside (square.boundary ℝ) ∪ square.boundary ℝ =
    {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧ 0 ≤ z.im ∧ z.im ≤ 1} := by
  have hb : square.boundary ℝ ⊆ {z : ℂ | (0 ≤ z.re ∧ z.re ≤ 1) ∧ 0 ≤ z.im ∧ z.im ≤ 1} := by
    intro z hz
    rcases (mem_boundary_four _ _ _ _).1 hz with h | h | h | h <;>
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  refine Subset.antisymm (union_subset (fun z hz => ?_) hb) fun z hz => ?_
  · by_contra h
    have key : ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, 0 ≤ t → z + t • v ∉ square.boundary ℝ := by
      simp only [mem_ofPred_eq, not_and_or, not_le] at h
      rcases h with (h | h) | h | h
      · exact ⟨-1, by simp, fun t ht h' => by have := (hb h').1.1; simp at this; linarith⟩
      · exact ⟨1, by simp, fun t ht h' => by have := (hb h').1.2; simp at this; linarith⟩
      · exact ⟨-I, by simp, fun t ht h' => by have := (hb h').2.1; simp at this; linarith⟩
      · exact ⟨I, by simp, fun t ht h' => by have := (hb h').2.2; simp at this; linarith⟩
    obtain ⟨v, hv, hv'⟩ := key
    exact notMem_inside hv hv' hz
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    refine or_iff_not_imp_right.2 fun hzb => subset_inside_square ?_
    refine ⟨⟨h1.lt_of_ne fun e => hzb ?_, h2.lt_of_ne fun e => hzb ?_⟩,
      h3.lt_of_ne fun e => hzb ?_, h4.lt_of_ne fun e => hzb ?_⟩ <;>
      refine (mem_boundary_four _ _ _ _).2 ?_
    · exact .inr (.inr (.inr ⟨z.im, 1 - z.im, h3, by linarith, by ring,
        Complex.ext (by simp [← e]) (by simp)⟩))
    · exact .inr (.inl ⟨1 - z.im, z.im, by linarith, h3, by ring,
        Complex.ext (by simp [e]) (by simp)⟩)
    · exact .inl ⟨1 - z.re, z.re, by linarith, h1, by ring,
        Complex.ext (by simp) (by simp [← e])⟩
    · exact .inr (.inr (.inl ⟨z.re, 1 - z.re, h1, by linarith, by ring,
        Complex.ext (by simp) (by simp [e])⟩))

/-- The unit square lies to the left of its sides. -/
theorem left_mem_inside_square (i : Fin 4) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    square i + (1 / 2 + ε * I) * (square (finRotate _ i) - square i) ∈
      Jordan.inside (square.boundary ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  refine subset_inside_square ?_
  obtain ⟨h0, h1⟩ := hε
  fin_cases i <;> simp [square, finRotate_apply] <;> norm_num <;> constructor <;> linarith

end Published2.PlanePolygon
