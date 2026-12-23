/-
Every oriented surface in Euclidean three-space bounded by a link carries a Seifert matrix.
-/
import Canon.Lemmas.Knot.SeifertMatrixOfCurves
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Surface.TypeCompact

/-!
# Seifert matrices of an oriented surface bounded by a link

A compact connected oriented surface in `ℝ³` whose oriented boundary is a link with at least one
component carries a Seifert matrix of the link.

The abelianised fundamental group of the surface has a basis of classes of smooth closed curves
(`Knot.IsSeifertMatrix.IsOrientedSurface.exists_basis_smooth_loops`), and the linking numbers of
these curves with their small push-offs along the normal field do not depend on the size of the
push-off (`Knot.exists_isSeifertMatrixOfCurves`).

## Main results

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_matrix`: a link that bounds an oriented surface
  has a Seifert matrix.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **An oriented surface bounded by a link carries a Seifert matrix.**  Let `F` be a compact
connected oriented surface in `ℝ³` whose oriented boundary is the link `L`, with at least one
component, and `ν` its positive unit normal field.  Then `L` has a Seifert matrix: the matrix
of the linking numbers of the curves of a basis of the first homology of `F`, made of smooth
closed curves, with their push-offs along `ν`. -/
theorem IsSeifertMatrix.IsOrientedSurface.exists_matrix {p : ℕ} (hp : 0 < p)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L A := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  obtain ⟨r, x₀, a, b, hsm, hrep⟩ := h.exists_basis_smooth_loops
  obtain ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hg.compactSpace
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves hF hint hedge hν hunit
    (fun γ w hγ hw => (ho γ w hγ hw).1)
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  exact ⟨r, S, F, ν, ⟨⟨g, hg⟩, hint, hedge, hν, hunit, ho⟩, x₀, a, b, hsm, hrep, hS⟩

end Knot
