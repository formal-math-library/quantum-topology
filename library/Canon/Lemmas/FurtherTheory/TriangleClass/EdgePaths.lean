/-
Three subsets have triangles with given vertices exactly when paths in them bound.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corners
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs

/-!
# The paths that bound a triangle

A Whitney triangle shows that its edge in the first subset is homotopic to the other two in turn.
Conversely a homotopy between such paths fills a triangle.  So the classes with given vertices are
obstructed by nothing else.

## Main results

* `FurtherTheory.nonempty_triangleClass_iff`: a class exists exactly when such paths do.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis
open scoped unitInterval

namespace FurtherTheory

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- Homotopic paths, one in the first subset and one through the second and the third, are the
edges of a Whitney triangle. -/
theorem exists_isWhitneyTriangle_of_homotopic {p : Path x v} {q : Path x y} {r : Path y v}
    (hp : ∀ t, p t ∈ Tα) (hq : ∀ t, q t ∈ Tβ) (hr : ∀ t, r t ∈ Tγ) (h : p.Homotopic (q.trans r)) :
    ∃ u, IsWhitneyTriangle Tα Tβ Tγ x y v u := by
  obtain ⟨H⟩ := h.symm
  have hqr : ∀ t : I, ((t : ℝ) ≤ 1 / 2 → (q.trans r) t ∈ Tβ) ∧
      (1 / 2 ≤ (t : ℝ) → (q.trans r) t ∈ Tγ) := fun t => by
    rw [Path.trans_apply]
    refine ⟨fun h => by rw [dif_pos h]; exact hq _, fun h => ?_⟩
    rcases h.eq_or_lt with e | e
    · rw [dif_pos e.ge, show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        simp only [Icc.coe_one]; linarith), q.target, ← r.source]
      exact hr _
    · rw [dif_neg (not_le.2 e)]
      exact hr _
  obtain ⟨u, hu, hbd, -⟩ := exists_isWhitneyDisk_of_homotopic (Tβ := Tβ ∪ Tγ) hp
    (fun t => (le_total (t : ℝ) (1 / 2)).elim (fun h => Or.inl ((hqr t).1 h))
      fun h => Or.inr ((hqr t).2 h)) H
  refine ⟨u, hu.1, fun z hz => ?_, hu.2.1, hu.2.2.1, fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩
  · have hh : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2 := rfl
    obtain rfl : WhitneyPath.strip (⟨1 / 2, by norm_num, by norm_num⟩, 0) = z := by
      refine Subtype.ext (Eq.trans ?_ hz.symm)
      rw [coe_strip_left, hh]
      norm_num [Complex.exp_pi_mul_I]
    rw [(hbd _).2, Path.trans_apply, dif_pos hh.le]
    exact (congrArg q (Subtype.ext (by simp))).trans q.target
  · obtain ⟨t, ht, hlo, -⟩ := Surgery.exists_strip_zero_eq hz hr
    obtain rfl : WhitneyPath.strip (t, 0) = z := Subtype.ext ht
    exact (hbd t).2 ▸ (hqr t).1 (hlo hi)
  · obtain ⟨t, ht, -, hhi⟩ := Surgery.exists_strip_zero_eq hz hr
    obtain rfl : WhitneyPath.strip (t, 0) = z := Subtype.ext ht
    exact (hbd t).2 ▸ (hqr t).2 (hhi hi)

/-- **The obstruction.**  There is a class of triangles exactly when some paths in the three
subsets between the vertices bound. -/
theorem nonempty_triangleClass_iff :
    Nonempty (TriangleClass Tα Tβ Tγ x y v) ↔ ∃ (p : Path x v) (q : Path x y) (r : Path y v),
      (∀ t, p t ∈ Tα) ∧ (∀ t, q t ∈ Tβ) ∧ (∀ t, r t ∈ Tγ) ∧ p.Homotopic (q.trans r) := by
  constructor
  · rintro ⟨⟨u, hu⟩⟩
    exact FarFloer.Signs.exists_paths_of_triangle hu
  · rintro ⟨p, q, r, hp, hq, hr, h⟩
    obtain ⟨u, hu⟩ := exists_isWhitneyTriangle_of_homotopic hp hq hr h
    exact ⟨Quot.mk _ ⟨u, hu⟩⟩

end FurtherTheory
