/-
The simplices that carry the simplices of a subdivision.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearSubdivision

/-!
# Carriers

A map of complexes that is linear on simplices and onto sends every simplex into one.

## Main results

* `FurtherTheory.RTDefect.exists_vertexPoint`: the vertices as points.
* `FurtherTheory.RTDefect.exists_carrier`: the simplex that holds the image of a simplex.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}
  {R : StratifiedComplex L c'}

/-- A vertex is a point, with its value under a linear map. -/
theorem exists_vertexPoint {v : ℕ} (hv : v ∈ R.vertices) :
    ∃ x : R.Space, x.1 = Pi.single v 1 ∧ ∀ g : ℕ → ℕ → ℝ, evalAt R g x = g v := by
  have h := mem_points_of_mem_faces (P := R) (s := {v}) (x := (Pi.single v 1 : ℕ → ℝ)) hv
    (fun j => by by_cases h : j = v <;> simp [h])
    (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)
  refine ⟨⟨_, h⟩, rfl, fun g => ?_⟩
  rw [evalAt_eq_sum R g _ (subset_vertexFinset hv) fun j hj => mem_singleton.2 <|
    by_contra fun hj' => (ne_zero_iff_mem_support ⟨_, h⟩ j).2 hj (Pi.single_eq_of_ne hj' _)]
  simp

/-- A map linear on simplices sends every simplex into one. -/
theorem exists_carrier (f : R.Space → P.Space) {g : ℕ → ℕ → ℝ}
    (hf : ∀ x, (f x).1 = evalAt R g x) {s : Finset ℕ} (hs : s ∈ R.faces) :
    ∃ t ∈ P.faces, ∀ x : R.Space, R.support x.1 ⊆ s → P.support (f x).1 ⊆ t := by
  classical
  have hk : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast card_pos.2 (nonempty_of_mem_faces hs))
  have hg : ∀ p ∈ s, ∀ u, 0 ≤ g p u := fun p hp u => by
    obtain ⟨x, -, hx⟩ := exists_vertexPoint (mem_vertices_of_mem hs hp)
    rw [← hx g, ← hf]
    exact (f x).2.1 u
  obtain ⟨c, hc⟩ : ∃ c : R.Space, (f c).1 = ∑ v ∈ s, (s.card : ℝ)⁻¹ • g v := by
    refine ⟨⟨fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0, mem_points_of_mem_faces hs
      (fun v => by split_ifs; exacts [hk.le, le_rfl]) (fun v hv => if_neg hv)
      ((sum_congr rfl fun v hv => if_pos hv).trans (by
        rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hk).ne']))⟩, ?_⟩
    rw [hf, evalAt_eq_sum _ g _ (subset_vertexFinset hs) fun v hv => by_contra fun hvs =>
      (ne_zero_iff_mem_support _ v).2 hv (if_neg hvs)]
    exact sum_congr rfl fun v hv => by simp [hv]
  refine ⟨_, (f c).2.2.2.1, fun x hx u hu => (ne_zero_iff_mem_support (f c) u).1 ?_⟩
  have hu' := (ne_zero_iff_mem_support (f x) u).2 hu
  rw [hf, evalAt_eq_sum R g x (subset_vertexFinset hs) hx, Finset.sum_apply] at hu'
  obtain ⟨p, hp, hpu⟩ := exists_ne_zero_of_sum_ne_zero hu'
  rw [hc, Finset.sum_apply]
  exact (sum_pos' (fun q hq => mul_nonneg hk.le (hg q hq u)) ⟨p, hp, mul_pos hk
    (lt_of_le_of_ne (hg p hp u) (right_ne_zero_of_mul hpu).symm)⟩).ne'

end FurtherTheory.RTDefect

end
