/-
Lemmas only: degrees of triangles with a torsion corner of two families with one span.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopProduct.Proofs.TriangleDegree
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.TopDegree

/-!
# Degrees of triangles

The absolute degrees of the corners of a triangle, one of them between two families with one span,
differ by the index of the triangle and its multiplicity at the basepoint.

## Main results

* `FurtherProofs.FloerNaturality.degree_of_triangle_right`,
  `FurtherProofs.FloerNaturality.degree_of_triangle_left`.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FloerAnalysis.FlavourLevels (restrictCoeff ofBlock)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {δ : PointedDegree} (hδ : HasProductDegree δ)
  (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j}
  {y : D.Generator j l} {v : D.Generator i l} (ψ : D.TriClass x y v) {μ n : ℤ}
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
  (hn : IsTriangleMultiplicity (D.w m) ψ n)
include hδ hk hμ hn

/-- **Degrees of triangles** whose second corner belongs to two families with one span. -/
theorem degree_of_triangle_right
    (hspan : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)))
    (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l) :
    δ (D.pair i l hil) v =
      δ (D.pair i j hij) x + δ (D.pair j l hjl) y - (D.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ) := by
  have e : δ (D.pair i l hil) v - δ (D.pair i j hij) x =
      δ (D.pair j l hjl) y - (D.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ) :=
    (hδ (D.pair i j hij) (isDiagramFamily_curve D hij i) (isDiagramFamily_curve D hij j)
      (isDiagramFamily_curve D hij l) (D.transverse i j hij) (D.transverse j l hjl)
      (D.transverse i l hil) m x y v ψ μ n hk (D.no_triple_point i j l hij hjl hil) hspan
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hk m x).2 hx)
      ((isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hk m y).2 hy) hμ hn).2
  linarith

/-- **Degrees of triangles** whose first corner belongs to two families with one span. -/
theorem degree_of_triangle_left (hδ₀ : IsMoveDegree δ)
    (hspan : windingSpan (range (range ∘ D.curve i)) = windingSpan (range (range ∘ D.curve j)))
    (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l)
    (hv : v ∈ torsionGenerators D m i l) :
    δ (D.pair i l hil) v =
      δ (D.pair j l hjl) y + δ (D.pair i j hij) x - (D.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ) := by
  have ht := fun {a b : Fin N} (hab : a ≠ b) {z : D.Generator a b}
      (hz : z ∈ torsionGenerators D m a b) =>
    (isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m z).2 hz
  have hd : ∀ {a b : Fin N} (hab : a ≠ b) {z : D.Generator a b}, z ∈ torsionGenerators D m a b →
      δ (D.pair b a hab.symm) (swapGenerator z) = -δ (D.pair a b hab) z := fun {a b} hab {z} hz =>
    hδ₀.dual (D.pair a b hab) hk (swapGenerator z) (ht hab hz)
  have e := degree_of_triangle_right hδ hk m hil.symm hij hjl.symm (x := swapGenerator v) (y := x)
    (v := swapGenerator y) (rotateClass ψ) (isTriangleIndex_rotateClass (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.pair i l hil).crosses
      (D.pair j l hjl).crosses hμ) (isTriangleMultiplicity_rotateClass hn) hspan
    ((swapGenerator_mem_torsionGenerators_iff m hil).2 hv) hx
  rw [hd hjl hy, hd hil hv] at e
  linarith

end FurtherProofs.FloerNaturality
