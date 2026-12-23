/-
The angles of triangles with a common corner.
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Angles of triangles

If two triangles meet at most in a common edge or corner, then so do the angles that they span at a
common corner.

## Main results

* `GlFoam.eq_of_mem_angles`: the angles at a common corner.
* `GlFoam.eq_zero_of_affineIndependent`: the sides of a triangle at a corner are independent.
-/

open Set

namespace GlFoam

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {v p q p' q' : E}

/-- A point of the angle spanned by a triangle at its corner, moved towards the corner, lies in the
triangle. -/
theorem add_smul_mem_convexHull {s t ε : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hε : 0 ≤ ε)
    (h : ε * (s + t) ≤ 1) :
    v + ε • (s • (p - v) + t • (q - v)) ∈ convexHull ℝ ({v, p, q} : Set E) := by
  have hc := convex_convexHull ℝ ({v, p, q} : Set E)
  have hsub := subset_convexHull ℝ ({v, p, q} : Set E)
  have h0 : s + t ≠ 0 := by positivity
  have h1 := hc.add_smul_sub_mem (hsub (by simp : p ∈ _)) (hsub (by simp : q ∈ _))
    (t := t / (s + t)) ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have h2 := hc.add_smul_sub_mem (hsub (by simp : v ∈ _)) h1 (t := ε * (s + t)) ⟨by positivity, h⟩
  convert h2 using 2
  rw [mul_smul]
  congr 1
  match_scalars <;> field_simp <;> ring

/-- **The angles of two triangles at a common corner** meet at most in a common edge, if the
triangles do. -/
theorem eq_of_mem_angles {S S' : Set E} (hS : S = {v, p, q}) (hS' : S' = {v, p', q'})
    (hne : S ≠ S') (hind : ∀ r s : ℝ, r • (p - v) + s • (q - v) = 0 → r = 0 ∧ s = 0)
    (hind' : ∀ r s : ℝ, r • (p' - v) + s • (q' - v) = 0 → r = 0 ∧ s = 0)
    (hmeet : convexHull ℝ S ∩ convexHull ℝ S' ⊆ convexHull ℝ (S ∩ S')) {s t s' t' : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (hs' : 0 < s') (ht' : 0 ≤ t')
    (h : s • (p - v) + t • (q - v) = s' • (p' - v) + t' • (q' - v)) : t = 0 ∧ t' = 0 ∧ p = p' := by
  have hne3 {p q : E} (hind : ∀ r s : ℝ, r • (p - v) + s • (q - v) = 0 → r = 0 ∧ s = 0) :
      p ≠ v ∧ q ≠ v ∧ p ≠ q := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · exact one_ne_zero (hind 1 0 (by simp)).1
    · exact one_ne_zero (hind 0 1 (by simp)).2
    · exact one_ne_zero (hind 1 (-1) (by simp)).1
  obtain ⟨n1, n2, n3⟩ := hne3 hind
  obtain ⟨n1', n2', n3'⟩ := hne3 hind'
  set ε := (s + t + (s' + t'))⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ s + t + (s' + t')) :
      ε * (a + b) ≤ 1 := by
    rw [hε, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hab
  set z := v + ε • (s • (p - v) + t • (q - v)) with hz
  have hz' : z = v + ε • (s' • (p' - v) + t' • (q' - v)) := by rw [hz, h]
  have hzm : z ∈ convexHull ℝ (S ∩ S') := hmeet ⟨by
    rw [hS]
    exact add_smul_mem_convexHull hs ht hε0.le (hle hs.le ht (by linarith)), by
    rw [hS', hz']
    exact add_smul_mem_convexHull hs' ht' hε0.le (hle hs'.le ht' (by linarith))⟩
  have hline {x : E} (hx : S ∩ S' ⊆ {v, x}) : ∃ μ : ℝ, z = v + μ • (x - v) := by
    have h1 := convexHull_mono hx hzm
    rw [convexHull_pair, segment_eq_image'] at h1
    obtain ⟨μ, -, h1⟩ := h1
    exact ⟨μ, h1.symm⟩
  -- the first end lies on both triangles
  have hpS : p ∈ S' := by
    by_contra hp
    obtain ⟨μ, h1⟩ := hline (x := q) fun x hx => by
      rw [hS] at hx
      rcases hx with ⟨rfl | rfl | rfl, hx'⟩
      exacts [by simp, absurd hx' hp, by simp]
    have h2 := (hind (ε * s) (ε * t - μ) (by
      rw [← sub_eq_zero.2 (hz.symm.trans h1)]
      module)).1
    exact (mul_pos hε0 hs).ne' h2
  have hpS' : p' ∈ S := by
    by_contra hp
    obtain ⟨μ, h1⟩ := hline (x := q') fun x hx => by
      rw [hS'] at hx
      rcases hx with ⟨hx', rfl | rfl | rfl⟩
      exacts [by simp, absurd hx' hp, by simp]
    have h2 := (hind' (ε * s') (ε * t' - μ) (by
      rw [← sub_eq_zero.2 (hz'.symm.trans h1)]
      module)).1
    exact (mul_pos hε0 hs').ne' h2
  have hq : q ∉ S' := fun hq => hne (by
    rw [hS'] at hpS hq
    rw [hS, hS']
    rcases hpS with h1 | rfl | rfl
    · exact absurd h1 n1
    · rcases hq with h1 | h1 | rfl
      exacts [absurd h1 n2, absurd h1.symm n3, rfl]
    · rcases hq with h1 | rfl | h1
      exacts [absurd h1 n2, by rw [pair_comm], absurd h1.symm n3])
  have hq' : q' ∉ S := fun hq => hne (by
    rw [hS] at hpS' hq
    rw [hS, hS']
    rcases hpS' with h1 | rfl | rfl
    · exact absurd h1 n1'
    · rcases hq with h1 | h1 | rfl
      exacts [absurd h1 n2', absurd h1.symm n3', rfl]
    · rcases hq with h1 | rfl | h1
      exacts [absurd h1 n2', by rw [pair_comm], absurd h1.symm n3'])
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨μ, h1⟩ := hline (x := p) fun x hx => by
      rw [hS] at hx
      rcases hx with ⟨rfl | rfl | rfl, hx'⟩
      exacts [by simp, by simp, absurd hx' hq]
    have h2 := (hind (ε * s - μ) (ε * t) (by
      rw [← sub_eq_zero.2 (hz.symm.trans h1)]
      module)).2
    exact (mul_eq_zero.1 h2).resolve_left hε0.ne'
  · obtain ⟨μ, h1⟩ := hline (x := p') fun x hx => by
      rw [hS'] at hx
      rcases hx with ⟨hx', rfl | rfl | rfl⟩
      exacts [by simp, by simp, absurd hx' hq']
    have h2 := (hind' (ε * s' - μ) (ε * t') (by
      rw [← sub_eq_zero.2 (hz'.symm.trans h1)]
      module)).2
    exact (mul_eq_zero.1 h2).resolve_left hε0.ne'
  · rw [hS'] at hpS
    rcases hpS with h1 | h1 | rfl
    · exact absurd h1 n1
    · exact h1
    · exact absurd (hS ▸ by simp) hq'

/-- The sides of a non-degenerate triangle at a corner are linearly independent. -/
theorem eq_zero_of_affineIndependent {p : Fin 3 → E} (h : AffineIndependent ℝ p) (k : Fin 3)
    (r s : ℝ) (h0 : r • (p (k + 1) - p k) + s • (p (k + 2) - p k) = 0) : r = 0 ∧ s = 0 := by
  have h1 := affineIndependent_iff.1 h Finset.univ
    (fun i => if i = k then -(r + s) else if i = k + 1 then r else s)
  have h2 : ∑ i, (if i = k then -(r + s) else if i = k + 1 then r else s) = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp
  have h3 : ∑ i, (if i = k then -(r + s) else if i = k + 1 then r else s) • p i = 0 := by
    rw [← h0, Fin.sum_univ_three]
    fin_cases k <;> simp <;> module
  have h4 := h1 h2 h3
  have h5 := h4 (k + 1) (Finset.mem_univ _)
  have h6 := h4 (k + 2) (Finset.mem_univ _)
  fin_cases k <;> simp_all

end GlFoam
