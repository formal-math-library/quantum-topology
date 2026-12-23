import Canon.Lemmas.Geometry.Manifold.CurveOrientation.Basic
import Canon.Lemmas.Topology.ManifoldGraph.Local
import Canon.Lemmas.Topology.ManifoldGraph.Star

/-!
# A cross has no orientation

A subset of a manifold with an orientation is a smooth curve through each of its points, so that
two arcs of it meet at each point, and no other number of arcs. Hence the cross in the plane, the
union of the segment of the real axis from `-1` to `1` and of the segment of the imaginary axis
from `-i` to `i`, has no orientation: four arcs of it meet at the origin.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Manifold

/-- A star at a point of a subset with an orientation, in a Hausdorff manifold, has two arcs. -/
theorem CurveOrientation.eq_two_of_hasStarAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] {C : Set M} (o : CurveOrientation I C) {v : M} (hv : v ∈ C)
    {n : ℕ} (h : HasStarAt I C ∅ v n) : n = 2 :=
  h.unique (IsCurveAt.hasStarAt_two isClosed_empty (by rw [sdiff_empty]; exact o.isCurveAt hv))

namespace PlaneCross

open ManifoldGraph

/-- The ends of the four legs of the cross: `1`, `i`, `-1` and `-i`. -/
noncomputable def dir : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- The four legs of the cross lie on distinct rays from the origin. -/
theorem distinctRays_dir : DistinctRays dir := by
  intro i j s s' hs hs' he
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  fin_cases i <;> fin_cases j <;> simp [dir] at hre him ⊢ <;>
    first
    | exact hre
    | exact him
    | linarith

/-- The points of the star with the four legs of the cross are the points of the two axes of the
plane at distance at most `1` from the origin. -/
theorem support_starGraph_dir :
    (starGraph dir distinctRays_dir (by decide)).support =
      {z : ℂ | (z.im = 0 ∧ |z.re| ≤ 1) ∨ (z.re = 0 ∧ |z.im| ≤ 1)} := by
  ext x
  rw [mem_support_starGraph]
  constructor
  · rintro (rfl | ⟨i, t, ht, rfl⟩)
    · exact Or.inl ⟨rfl, by simp⟩
    · have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
      fin_cases i
      · exact Or.inl ⟨by simp [dir], by simpa [dir] using habs⟩
      · exact Or.inr ⟨by simp [dir], by simpa [dir] using habs⟩
      · exact Or.inl ⟨by simp [dir], by simpa [dir] using habs⟩
      · exact Or.inr ⟨by simp [dir], by simpa [dir] using habs⟩
  · rintro (⟨him, hre⟩ | ⟨hre, him⟩)
    · rcases le_total 0 x.re with h | h
      · exact Or.inr ⟨0, x.re, ⟨h, (abs_le.1 hre).2⟩, Complex.ext (by simp [dir])
          (by simp [dir, him])⟩
      · exact Or.inr ⟨2, -x.re, ⟨by linarith, by linarith [(abs_le.1 hre).1]⟩,
          Complex.ext (by simp [dir]) (by simp [dir, him])⟩
    · rcases le_total 0 x.im with h | h
      · exact Or.inr ⟨1, x.im, ⟨h, (abs_le.1 him).2⟩, Complex.ext (by simp [dir, hre])
          (by simp [dir])⟩
      · exact Or.inr ⟨3, -x.im, ⟨by linarith, by linarith [(abs_le.1 him).1]⟩,
          Complex.ext (by simp [dir, hre]) (by simp [dir])⟩

/-- The cross, the set of the points of the two axes of the plane at distance at most `1` from
the origin, has no orientation. -/
theorem isEmpty_cross : IsEmpty (CurveOrientation 𝓘(ℝ, ℂ)
    {z : ℂ | (z.im = 0 ∧ |z.re| ≤ 1) ∨ (z.re = 0 ∧ |z.im| ≤ 1)}) := by
  rw [← support_starGraph_dir]
  refine ⟨fun o => ?_⟩
  have hv : (0 : ℂ) ∈ (starGraph dir distinctRays_dir (by decide)).V := mem_insert _ _
  have h4 := (starGraph dir distinctRays_dir (by decide)).hasStarAt_valence hv
  rw [valence_starGraph_zero] at h4
  obtain ⟨γ, h1, h2, h3, h5⟩ := h4
  have h4' : HasStarAt 𝓘(ℝ, ℂ) (starGraph dir distinctRays_dir (by decide)).support ∅ 0 4 :=
    ⟨γ, h1, h2, h3, h5.trans (sdiff_subset_sdiff_right (empty_subset _))⟩
  have := o.eq_two_of_hasStarAt ((mem_support_starGraph _ _).2 (Or.inl rfl)) h4'
  omega

end PlaneCross

end Manifold
