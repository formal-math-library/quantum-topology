import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Three points on a line

Convex hulls and affine spans of the points `0`, `1` and `2` of the real line.
-/

open Set

namespace Published3.ThreePoints

theorem convexHull_pair {a b : ℝ} (h : a ≤ b) : convexHull ℝ ({a, b} : Set ℝ) = Icc a b := by
  rw [_root_.convexHull_pair, segment_eq_Icc h]

theorem convexHull_three : convexHull ℝ ({0, 1, 2} : Set ℝ) = Icc 0 2 := by
  refine (convexHull_min ?_ (convex_Icc 0 2)).antisymm ?_
  · rintro x (rfl | rfl | rfl) <;> norm_num
  · rw [← convexHull_pair (by norm_num)]
    exact convexHull_mono (by rintro x (rfl | rfl) <;> simp)

/-- Two different points span the line. -/
theorem affineSpan_eq_top {C : Set ℝ} {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (h : a ≠ b) :
    affineSpan ℝ C = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have h1 := AffineMap.lineMap_mem (Q := affineSpan ℝ C) ((x - a) / (b - a))
    (subset_affineSpan ℝ C ha) (subset_affineSpan ℝ C hb)
  have h2 : b - a ≠ 0 := sub_ne_zero.2 h.symm
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul, div_mul_cancel₀ _ h2,
    sub_add_cancel] at h1
  exact h1

/-- Less than two points do not span the line. -/
theorem not_subsingleton {C : Set ℝ} (h : affineSpan ℝ C = ⊤) : ¬ C.Subsingleton := by
  intro hC
  obtain rfl | ⟨x, rfl⟩ := hC.eq_empty_or_singleton
  · simp at h
  · have : x + 1 ∈ affineSpan ℝ {x} := h ▸ AffineSubspace.mem_top ℝ ℝ _
    rw [AffineSubspace.mem_affineSpan_singleton] at this
    linarith

/-- The sets of at least two of the three points. -/
theorem eq_of_affineSpan_eq {C : Set ℝ} (h : C ⊆ {0, 1, 2})
    (hs : affineSpan ℝ C = affineSpan ℝ ({0, 1, 2} : Set ℝ)) :
    C = {0, 1, 2} ∨ C = {0, 1} ∨ C = {1, 2} ∨ C = {0, 2} := by
  have hC := not_subsingleton (hs.trans (affineSpan_eq_top (C := {0, 1, 2}) (a := 0) (b := 1)
    (by simp) (by simp) (by simp)))
  have key (D : Set ℝ) (hD : ∀ x ∈ ({0, 1, 2} : Set ℝ), x ∈ C ↔ x ∈ D) (hD' : D ⊆ {0, 1, 2}) :
      C = D :=
    Subset.antisymm (fun x hx => (hD x (h hx)).1 hx) fun x hx => (hD x (hD' hx)).2 hx
  by_cases h0 : (0 : ℝ) ∈ C <;> by_cases h1 : (1 : ℝ) ∈ C <;> by_cases h2 : (2 : ℝ) ∈ C
  · exact Or.inl (key _ (by simp [h0, h1, h2]) subset_rfl)
  · exact Or.inr (Or.inl (key _ (by simp [h0, h1, h2]) (by rintro x (rfl | rfl) <;> simp)))
  · exact Or.inr (Or.inr (Or.inr (key _ (by simp [h0, h1, h2])
      (by rintro x (rfl | rfl) <;> simp))))
  · exact absurd (key {0} (by simp [h0, h1, h2]) (by simp) ▸ subsingleton_singleton) hC
  · exact Or.inr (Or.inr (Or.inl (key _ (by simp [h0, h1, h2])
      (by rintro x (rfl | rfl) <;> simp))))
  · exact absurd (key {1} (by simp [h0, h1, h2]) (by simp) ▸ subsingleton_singleton) hC
  · exact absurd (key {2} (by simp [h0, h1, h2]) (by simp) ▸ subsingleton_singleton) hC
  · exact absurd (key ∅ (by simp [h0, h1, h2]) (by simp) ▸ subsingleton_empty) hC

/-- Two different points are affinely independent. -/
theorem affineIndependent_pair {a b : ℝ} (h : a ≠ b) :
    AffineIndependent ℝ ((↑) : ({a, b} : Set ℝ) → ℝ) := by
  have := (affineIndependent_of_ne ℝ h).range
  rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    singleton_union] at this

/-- The three points are affinely dependent. -/
theorem not_affineIndependent_three :
    ¬ AffineIndependent ℝ ((↑) : ({0, 1, 2} : Set ℝ) → ℝ) := by
  intro h
  have h1 := h.notMem_affineSpan_sdiff ⟨1, by simp⟩ univ
  refine h1 (?_ : (1 : ℝ) ∈ _)
  rw [affineSpan_eq_top (a := 0) (b := 2) ?_ ?_ (by simp)]
  · exact AffineSubspace.mem_top ℝ ℝ _
  · exact ⟨⟨0, by simp⟩, by simp, rfl⟩
  · exact ⟨⟨2, by simp⟩, by simp, rfl⟩

/-- The three points are a minimal dependent set. -/
theorem minimal_three :
    Minimal (fun D : Set ℝ => ¬ AffineIndependent ℝ ((↑) : D → ℝ)) {0, 1, 2} := by
  refine ⟨not_affineIndependent_three, fun D hD h => ?_⟩
  have key {a b : ℝ} (hab : a ≠ b) : ¬ D ⊆ {a, b} := fun h =>
    hD ((affineIndependent_pair hab).mono h)
  rintro x (rfl | rfl | rfl) <;> by_contra hx
  · exact key (a := 1) (b := 2) (by norm_num) fun y hy =>
      (h hy).resolve_left fun h => hx (h ▸ hy)
  · refine key (a := 0) (b := 2) (by norm_num) fun y hy => ?_
    obtain h | h | h := h hy
    exacts [Or.inl h, absurd (h ▸ hy) hx, Or.inr h]
  · refine key (a := 0) (b := 1) (by norm_num) fun y hy => ?_
    obtain h | h | h := h hy
    exacts [Or.inl h, Or.inr h, absurd (h ▸ hy) hx]

end Published3.ThreePoints
