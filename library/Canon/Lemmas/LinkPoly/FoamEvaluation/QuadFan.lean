/-
Triangles about a point, for fans.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Triangles about a point and faces of convex hulls

Coordinates in a triangle, the affine function of a line, and facts on hulls of parts of segments,
for walls and membranes of foams, which are fans of triangles about a point.

* `GlFoam.mem_convexHull_face`: a convex hull meets a supporting plane in the hull of the points
  on it.
* `GlFoam.convexHull_inter_of_subset_pair`: parts of one segment meet in their common part.
* `GlFoam.quadFan`: the four triangles about a point in a quadrilateral.
* `GlFoam.exists_coeff_of_mem_triangle`, `GlFoam.sideForm`, `GlFoam.triangle_affineIndependent`:
  coordinates in a triangle and the affine function of a line.
-/

namespace GlFoam

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a convex hull at which an affine function, nonnegative on the points, vanishes is
in the hull of the points at which it vanishes. -/
theorem mem_convexHull_face (f : E →ᵃ[ℝ] ℝ) {s : Set E} (hs : ∀ y ∈ s, 0 ≤ f y) {x : E}
    (hx : x ∈ convexHull ℝ s) (hfx : f x = 0) : x ∈ convexHull ℝ (s ∩ {y | f y = 0}) := by
  let C : Set E := {y | 0 ≤ f y ∧ (0 < f y ∨ y ∈ convexHull ℝ (s ∩ {y | f y = 0}))}
  have hC : Convex ℝ C := by
    intro a ha b hb u v hu hv huv
    have hf : f (u • a + v • b) = u * f a + v * f b := by
      rw [Convex.combo_affine_apply huv]
      simp
    refine ⟨hf ▸ add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1), ?_⟩
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [zero_add] at huv
      simpa [huv] using hb.2
    rcases eq_or_lt_of_le hv with rfl | hv'
    · rw [add_zero] at huv
      simpa [huv] using ha.2
    rcases ha.2 with ha' | ha'
    · exact Or.inl (hf ▸ add_pos_of_pos_of_nonneg (mul_pos hu' ha') (mul_nonneg hv hb.1))
    rcases hb.2 with hb' | hb'
    · exact Or.inl (hf ▸ add_pos_of_nonneg_of_pos (mul_nonneg hu ha.1) (mul_pos hv' hb'))
    exact Or.inr (convex_convexHull ℝ _ ha' hb' hu hv huv)
  have hsub : s ⊆ C := fun y hy => ⟨hs y hy, (hs y hy).lt_or_eq.imp id
    fun h => subset_convexHull ℝ _ ⟨hy, h.symm⟩⟩
  exact ((convexHull_min hsub hC hx).2).resolve_left (by simp [hfx])

/-- Parts of one pair of points span hulls meeting in the hull of their common part. -/
theorem convexHull_inter_of_subset_pair {a b : E} {S S' : Set E} (hS : S ⊆ {a, b})
    (hS' : S' ⊆ {a, b}) :
    convexHull ℝ S ∩ convexHull ℝ S' ⊆ convexHull ℝ (S ∩ S') := by
  rintro x ⟨hx, hx'⟩
  rcases Set.subset_pair_iff_eq.1 hS with rfl | rfl | rfl | rfl <;>
    rcases Set.subset_pair_iff_eq.1 hS' with rfl | rfl | rfl | rfl <;>
    simp_all [Set.inter_comm]

/-- An end of a segment in the hull of some of its ends is one of them. -/
theorem mem_of_mem_convexHull_pair {a b x : E} {S : Set E} (hS : S ⊆ {a, b})
    (hend : x = a ∨ x = b) (hx : x ∈ convexHull ℝ S) : x ∈ S := by
  have h := convexHull_inter_of_subset_pair hS
    (Set.singleton_subset_iff.2 hend : ({x} : Set E) ⊆ {a, b})
    ⟨hx, subset_convexHull ℝ _ rfl⟩
  by_contra hn
  rw [Set.inter_singleton_eq_empty.2 hn] at h
  simp at h

/-- The triangles about `C` in the quadrilateral with corners `Q`. -/
def quadFan {α : Type*} (Q : Fin 4 → α) (C : α) (j : Fin 4) : Fin 3 → α :=
  ![Q j, Q (j + 1), C]

/-- The corners of a triangle of a fan. -/
theorem range_quadFan {α : Type*} (Q : Fin 4 → α) (C : α) (j : Fin 4) :
    Set.range (quadFan Q C j) = {Q j, Q (j + 1), C} := by
  ext x
  simp [quadFan]
  tauto

/-- The coordinates of a point of a triangle. -/
theorem exists_coeff_of_mem_triangle {a b c x : ℝ × ℝ}
    (hx : x ∈ convexHull ℝ (Set.range ![a, b, c])) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ x = c + u • (a - c) + v • (b - c) := by
  refine convexHull_min (t := {x | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧
    x = c + u • (a - c) + v • (b - c)}) ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
    · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
  · rintro _ ⟨u, v, hu, hv, huv, rfl⟩ _ ⟨u', v', hu', hv', huv', rfl⟩ s t hs ht hst
    refine ⟨s * u + t * u', s * v + t * v', by positivity, by positivity, ?_, ?_⟩
    · nlinarith
    · have ht' : t = 1 - s := by linarith
      subst ht'
      module

/-- The affine function that vanishes on the line through `a` and `b`, with sign `σ`. -/
noncomputable def sideForm (σ : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ →ᵃ[ℝ] ℝ :=
  let L : ℝ × ℝ →ₗ[ℝ] ℝ := (σ * (b.1 - a.1)) • LinearMap.snd ℝ ℝ ℝ -
    (σ * (b.2 - a.2)) • LinearMap.fst ℝ ℝ ℝ
  L.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) (L a)

/-- The affine function of a line is a determinant. -/
theorem sideForm_apply (σ : ℝ) (a b y : ℝ × ℝ) :
    sideForm σ a b y = σ * det2 (b - a) (y - a) := by
  simp [sideForm, det2]
  ring

/-- A triangle with a turn at one corner is not degenerate. -/
theorem triangle_affineIndependent {a b c : ℝ × ℝ} (h : det2 (a - c) (b - c) ≠ 0) :
    AffineIndependent ℝ ![a, b, c] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  simp only [Fin.sum_univ_three, Matrix.cons_val] at hw hsum
  have e1 := congrArg Prod.fst hsum
  have e2 := congrArg Prod.snd hsum
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at e1 e2 h
  have h0 : w 0 = 0 := by
    have : w 0 * ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) = 0 := by
      linear_combination (b.2 - c.2) * e1 - (b.1 - c.1) * e2 -
        (c.1 * (b.2 - c.2) - c.2 * (b.1 - c.1)) * hw
    exact (mul_eq_zero.1 this).resolve_right h
  have h1 : w 1 = 0 := by
    have : w 1 * ((a.1 - c.1) * (b.2 - c.2) - (a.2 - c.2) * (b.1 - c.1)) = 0 := by
      linear_combination -(a.2 - c.2) * e1 + (a.1 - c.1) * e2 +
        (c.1 * (a.2 - c.2) - c.2 * (a.1 - c.1)) * hw
    exact (mul_eq_zero.1 this).resolve_right h
  have h2 : w 2 = 0 := by linarith
  intro k
  fin_cases k <;> assumption

end GlFoam
