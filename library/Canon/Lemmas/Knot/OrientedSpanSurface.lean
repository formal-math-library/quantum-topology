/-
A two-sided spanning surface of a knot is an oriented surface with the knot as oriented boundary.
-/
import Canon.Lemmas.Knot.OrientedSpanNormal
import Canon.Lemmas.Knot.SeifertTwoSided
import Canon.Lemmas.Knot.SpanBoundaryOrientation

/-!
# The positive normal field of a two-sided spanning surface of a knot

The continuous unit normal field of a two-sided spanning surface is the restriction of a smooth
vector field (`Knot.exists_contDiff_normal_of_charts`), and this field or its opposite induces on
the knot the direction in which it runs
(`Knot.IsOrientedSpan.forall_det_nonneg_or_forall_det_nonpos`).

## Main results

* `Knot.IsOrientedSpan.exists_isOrientedSurface`, `Knot.IsSeifertSurface.exists_isOrientedSurface`:
  a two-sided spanning surface of a knot, in particular a Seifert surface, has a smooth vector
  field as positive unit normal.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {g : ℕ}

/-- Replacing the middle row of a `3 × 3` determinant of vectors of `ℝ³` by its opposite changes
the sign of the determinant. -/
theorem det_neg_middle (w v k : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![w.ofLp, (-v).ofLp, k.ofLp]).det = -(Matrix.of ![w.ofLp, v.ofLp, k.ofLp]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- For some smooth vector field a two-sided spanning surface of a knot is an oriented surface
whose oriented boundary is the knot and whose positive unit normal is the field. -/
theorem IsOrientedSpan.exists_isOrientedSurface (h : IsOrientedSpan K F ν)
    (hg : Surface.IsOfType F g 1 0) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSeifertMatrix.IsOrientedSurface K F ν' := by
  obtain ⟨N, hN, hNF⟩ := exists_contDiff_normal_of_charts h.isClosed h.isSurfaceAt
    h.isSurfaceWithEdgeAt h.continuousOn h.norm_eq_one h.inner_eq_zero
  rcases h.forall_det_nonneg_or_forall_det_nonpos with hpos | hneg
  · refine ⟨N, ⟨g, hg⟩, h.isSurfaceAt, h.isSurfaceWithEdgeAt, hN,
      fun p hp => by rw [hNF p hp, h.norm_eq_one p hp], fun γ w hγ hw => ⟨?_, fun i t hi => ?_⟩⟩
    · rw [hNF _ (hγ 0 le_rfl)]
      exact h.inner_eq_zero γ w hγ hw
    · rw [hNF _ (hγ 0 le_rfl)]
      rw [Subsingleton.elim i 0] at hi ⊢
      exact hpos γ w hγ hw t hi
  · refine ⟨fun p => -N p, ⟨g, hg⟩, h.isSurfaceAt, h.isSurfaceWithEdgeAt, hN.neg,
      fun p hp => by rw [norm_neg, hNF p hp, h.norm_eq_one p hp],
      fun γ w hγ hw => ⟨?_, fun i t hi => ?_⟩⟩
    · rw [inner_neg_left, hNF _ (hγ 0 le_rfl), h.inner_eq_zero γ w hγ hw, neg_zero]
    · rw [det_neg_middle, hNF _ (hγ 0 le_rfl)]
      rw [Subsingleton.elim i 0] at hi ⊢
      exact neg_nonneg.2 (hneg γ w hγ hw t hi)

/-- For some smooth vector field a Seifert surface of a knot is an oriented surface whose oriented
boundary is the knot and whose positive unit normal is the field. -/
theorem IsSeifertSurface.exists_isOrientedSurface (h : IsSeifertSurface K F)
    (hg : Surface.IsOfType F g 1 0) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsSeifertMatrix.IsOrientedSurface K F ν' :=
  let ⟨_, hν⟩ := h.exists_isOrientedSpan
  hν.exists_isOrientedSurface hg

end Knot
