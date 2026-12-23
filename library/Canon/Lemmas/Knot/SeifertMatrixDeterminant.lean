/-
The size of a Seifert matrix of a knot and the determinant of its skew part.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertUnimodular

/-!
# The skew part of a Seifert matrix

* `Knot.IsSeifertMatrix.exists_eq_two_mul_and_det_sub_transpose`: a Seifert matrix of a knot has
  an even number of rows and `det (S - Sᵀ) = 1`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- A Seifert matrix `S` of a knot has an even number `2 g` of rows, and `det (S - Sᵀ) = 1`. -/
theorem IsSeifertMatrix.exists_eq_two_mul_and_det_sub_transpose
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) : ∃ g : ℕ, r = 2 * g ∧ (S - S.transpose).det = 1 := by
  obtain ⟨F, ν, ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩, x₀, a, b, hsm, hb, hSev⟩ := hS
  have hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier :=
    fun p => ⟨fun hpl hp => (hedge p hp).not_isPlanarAt hp hpl,
      fun hp => (hint p ⟨p.2, hp⟩).isPlanarAt⟩
  have hC : IsClosed L.carrier :=
    (isCompact_iUnion fun i => L.isCompact_range_component i).isClosed
  exact ⟨g, det_seifertMatrix_sub_transpose hC (isCompact_iff_compactSpace.mpr hg.compactSpace)
    hint hedge hν hunit (fun γ w h1 h2 => (ho γ w h1 h2).1) hg hplanar a hsm b hb S hSev⟩

end Knot
