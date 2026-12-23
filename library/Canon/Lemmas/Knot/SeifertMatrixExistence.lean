/-
Every knot of Euclidean three-space has a Seifert matrix.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.OrientedSpanSurface
import Canon.Lemmas.Knot.SpanExistence
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.Knot.SeifertMatrixOfCurves
import Canon.Lemmas.Knot.SeifertSmoothBasis

/-!
# Existence of Seifert matrices

Every knot of `ℝ³` has a Seifert matrix, and every Seifert surface of genus `g` of a knot carries
one of size `2 g`.

The proof assembles results of other files.  A knot has a two-sided spanning surface
(`Knot.exists_isOrientedSpan`), which is a surface of some genus `g` with one boundary circle
(`Knot.IsOrientedSpan.exists_isOfType`); a Seifert surface is two-sided
(`Knot.IsSeifertSurface.exists_isOrientedSpan`).  A two-sided spanning surface has a smooth vector
field as positive unit normal (`Knot.IsOrientedSpan.exists_isOrientedSurface`).  The abelianised
fundamental group of the surface has a basis of `2 g` classes of smooth closed curves
(`Knot.exists_basis_smooth_loops`), and the linking numbers of these curves with their small
push-offs do not depend on the size of the push-off
(`Knot.exists_eventually_curveLinkingNumber_add_smul_eq`).

## Main results

* `Knot.IsOrientedSpan.exists_isSeifertMatrixOn`, `Knot.IsSeifertSurface.exists_isSeifertMatrixOn`:
  a two-sided spanning surface of a knot, in particular a Seifert surface, of genus `g` carries a
  Seifert matrix of size `2 g`.
* `Knot.exists_isSeifertMatrix`: every knot of `ℝ³` has a Seifert matrix.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A two-sided spanning surface of a knot carries a Seifert matrix.**  Let `F` be a two-sided
spanning surface of a knot `K` of `ℝ³`, of genus `g`.  Then there are a smooth vector field `ν'`
for which `F` is an oriented surface with oriented boundary `K` and positive unit normal `ν'`,
and a matrix of size `2 g` of the Seifert form of `F` pushed off along `ν'`. -/
theorem IsOrientedSpan.exists_isSeifertMatrixOn
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsOrientedSpan K F ν) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) :
    ∃ (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      IsSeifertMatrix.IsOrientedSurface K F ν' ∧ IsSeifertMatrix.OnSurface F ν' S := by
  obtain ⟨μ, hμ⟩ := h.exists_isOrientedSurface hg
  have ho := fun γ w hγ hw => (hμ.2.2.2.2.2 γ w hγ hw).1
  obtain ⟨x₀, a, b, hsm, hrep⟩ := exists_basis_smooth_loops K.isClosed_carrier h.isCompact
    h.isSurfaceAt h.isSurfaceWithEdgeAt hμ.2.2.2.1 hμ.2.2.2.2.1 ho hg
    (fun p => h.isSeifertSurface.isPlanarAt_iff p)
  obtain ⟨S, hS⟩ := exists_isSeifertMatrixOfCurves h.isCompact h.isSurfaceAt
    h.isSurfaceWithEdgeAt hμ.2.2.2.1 hμ.2.2.2.2.1 ho
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) hsm
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2)
  exact ⟨μ, S, hμ, x₀, a, b, hsm, hrep, hS⟩

/-- **A Seifert surface carries a Seifert matrix.**  Let `F` be a Seifert surface of a knot `K`
of `ℝ³`, of genus `g`.  Then there are a smooth vector field `ν'` for which `F` is an oriented
surface with oriented boundary `K` and positive unit normal `ν'`, and a matrix of size `2 g` of
the Seifert form of `F` pushed off along `ν'`. -/
theorem IsSeifertSurface.exists_isSeifertMatrixOn
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsSeifertSurface K F) {g : ℕ}
    (hg : Surface.IsOfType F g 1 0) :
    ∃ (ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      IsSeifertMatrix.IsOrientedSurface K F ν' ∧ IsSeifertMatrix.OnSurface F ν' S := by
  obtain ⟨ν, hν⟩ := h.exists_isOrientedSpan
  exact hν.exists_isSeifertMatrixOn hg

/-- **Every knot of `ℝ³` has a Seifert matrix**, of size `2 g` for the genus `g` of one of its
Seifert surfaces. -/
theorem exists_isSeifertMatrix (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (g : ℕ) (S : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ), IsSeifertMatrix K S := by
  obtain ⟨F, ν, h⟩ := exists_isOrientedSpan K
  obtain ⟨g, hg, -⟩ := h.exists_isOfType
  obtain ⟨ν', S, h1, h2⟩ := h.exists_isSeifertMatrixOn hg
  exact ⟨g, S, F, ν', h1, h2⟩

end Knot
