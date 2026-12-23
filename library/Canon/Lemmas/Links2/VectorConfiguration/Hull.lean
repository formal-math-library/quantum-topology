import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cones over labelled vectors

Combinations with non-negative coefficients of labelled vectors, and three vectors in the plane as
an example.
-/

namespace Published2.VectorConfiguration

open PointedCone

section General

variable {𝕜 J V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] {v : J → V} {A : Set J} {x : V}

/-- The cone over finitely many labelled vectors consists of their linear combinations with
non-negative coefficients. -/
theorem mem_hull_image_iff {C : Finset J} :
    x ∈ hull 𝕜 (v '' C) ↔ ∃ c : J → 𝕜, (∀ j ∈ C, 0 ≤ c j) ∧ ∑ j ∈ C, c j • v j = x := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, h⟩ ↦ h ▸ sum_mem fun j hj ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_image_finset_iff_exists_fun' _ |>.1 h
    exact ⟨fun j ↦ c j, fun j _ ↦ (c j).2, rfl⟩
  · exact smul_mem _ (hc j hj) (subset_hull ⟨j, hj, rfl⟩)

/-- A vector of the cone over a set of labels is a combination with positive coefficients of
finitely many vectors with labels in this set. -/
theorem exists_subset_pos (h : x ∈ hull 𝕜 (v '' A)) :
    ∃ D : Finset J, (D : Set J) ⊆ A ∧
      ∃ c : J → 𝕜, (∀ j ∈ D, 0 < c j) ∧ ∑ j ∈ D, c j • v j = x := by
  classical
  obtain ⟨C, hC, h⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 h
  obtain ⟨c, hc, h⟩ := mem_hull_image_iff.1
    ((Submodule.mem_span_image_finset_iff_exists_fun _).2 h)
  refine ⟨C.filter (c · ≠ 0), fun j hj ↦ hC (C.filter_subset _ hj), c, fun j hj ↦ ?_, h ▸ ?_⟩
  · exact (hc j (Finset.mem_filter.1 hj).1).lt_of_ne (Finset.mem_filter.1 hj).2.symm
  · exact Finset.sum_filter_of_ne fun j _ h h' ↦ h (by rw [h', zero_smul])

/-- If a combination with positive coefficients of the vectors with labels in `C` lies in the cone
over `D`, then `C` is contained in `D`, provided that the vectors are linearly independent. -/
theorem subset_of_pos_mem_hull {C : Finset J} {B D : Set J} (hB : LinearIndepOn 𝕜 v B)
    (hC : (C : Set J) ⊆ B) (hD : D ⊆ B) {c : J → 𝕜} (hc : ∀ j ∈ C, 0 < c j)
    (h : ∑ j ∈ C, c j • v j ∈ hull 𝕜 (v '' D)) : (C : Set J) ⊆ D := by
  classical
  obtain ⟨E, hE, e, -, h⟩ := exists_subset_pos h
  intro j hj
  by_contra hjD
  have h' : ∑ i ∈ C ∪ E, ((if i ∈ C then c i else 0) - if i ∈ E then e i else 0) • v i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right, h, sub_self]
  have := linearIndepOn_finset_iff.1
    (hB.mono (by simpa using ⟨hC, hE.trans hD⟩) : LinearIndepOn 𝕜 v ↑(C ∪ E)) _ h' j
    (Finset.mem_union_left _ hj)
  rw [if_pos (by exact_mod_cast hj), if_neg fun h : j ∈ E ↦ hjD (hE h), sub_zero] at this
  exact (hc j hj).ne' this

/-- The cones over two sets of linearly independent vectors meet in the cone over the common
vectors, if all the vectors together are linearly independent. -/
theorem hull_inf_hull_le {B C D : Set J} (hB : LinearIndepOn 𝕜 v B) (hC : C ⊆ B) (hD : D ⊆ B) :
    hull 𝕜 (v '' C) ⊓ hull 𝕜 (v '' D) ≤ hull 𝕜 (v '' (C ∩ D)) := by
  rintro x ⟨hxC, hxD⟩
  obtain ⟨E, hE, c, hc, rfl⟩ := exists_subset_pos hxC
  have hED := subset_of_pos_mem_hull hB (hE.trans hC) hD hc hxD
  exact sum_mem fun j hj ↦ smul_mem _ (hc j hj).le (subset_hull ⟨j, ⟨hE hj, hED hj⟩, rfl⟩)

/-- The convex hull of labelled points `p j` is the part at height one of the cone over the vectors
`(1, p j)`. -/
theorem mem_convexHull_image_iff {p : J → V} :
    x ∈ convexHull 𝕜 (p '' A) ↔ ((1 : 𝕜), x) ∈ hull 𝕜 ((fun j ↦ ((1 : 𝕜), p j)) '' A) := by
  refine ⟨fun h ↦ convexHull_min (t := {x | ((1 : 𝕜), x) ∈ hull 𝕜 ((fun j ↦ ((1 : 𝕜), p j)) '' A)})
    ?_ ?_ h, fun h ↦ ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact subset_hull ⟨j, hj, rfl⟩
  · intro x (hx : _ ∈ hull 𝕜 _) y (hy : _ ∈ hull 𝕜 _) a b ha hb hab
    simpa [hab] using add_mem (smul_mem _ ha hx) (smul_mem _ hb hy)
  · obtain ⟨D, hD, c, hc, h⟩ := exists_subset_pos h
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at h
    rw [← h.2]
    exact (convex_convexHull 𝕜 _).sum_mem (fun j hj ↦ (hc j hj).le) h.1
      fun j hj ↦ subset_convexHull 𝕜 _ ⟨j, hD hj, rfl⟩

end General

/-- The configuration of the three vectors `(1, 0)`, `(1, 1)` and `(0, 1)` of the plane. -/
def three : Fin 3 → ℚ × ℚ := ![(1, 0), (1, 1), (0, 1)]

/-- The coefficients of a combination of some of the three vectors, with zero for the others. -/
def threeCoeff (C : Finset (Fin 3)) (c : Fin 3 → ℚ) (j : Fin 3) : ℚ := if j ∈ C then c j else 0

/-- The combinations of the three vectors in coordinates. -/
theorem sum_three (C : Finset (Fin 3)) (c : Fin 3 → ℚ) :
    ∑ j ∈ C, c j • three j =
      (threeCoeff C c 0 + threeCoeff C c 1, threeCoeff C c 1 + threeCoeff C c 2) := by
  have : ∑ j ∈ C, c j • three j = ∑ j, threeCoeff C c j • three j := by
    simp [threeCoeff, ite_smul, Finset.sum_ite_mem]
  rw [this, Fin.sum_univ_three]
  simp [three]

/-- Two of the three vectors are linearly independent. -/
theorem linearIndepOn_three {C : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ C) :
    LinearIndepOn ℚ three (C : Set (Fin 3)) := by
  refine linearIndepOn_finset_iff.2 fun c hc j hj ↦ ?_
  rw [sum_three] at hc
  have hi : threeCoeff C c i = 0 := if_neg hi
  have hj : threeCoeff C c j = c j := if_pos hj
  rw [← hj]
  simp only [Prod.mk_eq_zero] at hc
  fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- The cone over the three vectors is the quadrant. -/
theorem mem_hull_three (x : ℚ × ℚ) :
    x ∈ hull ℚ (three '' Set.univ) ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 := by
  rw [← Finset.coe_univ, mem_hull_image_iff]
  refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun h ↦ ⟨![x.1, 0, x.2], ?_, ?_⟩⟩
  · have h₀ := hc 0 (Finset.mem_univ _)
    have h₁ := hc 1 (Finset.mem_univ _)
    have h₂ := hc 2 (Finset.mem_univ _)
    rw [← h]
    simpa [Fin.sum_univ_three, three] using ⟨add_nonneg h₀ h₁, add_nonneg h₁ h₂⟩
  · intro j _
    fin_cases j <;> simp [h]
  · simp [Fin.sum_univ_three, three]

end Published2.VectorConfiguration
