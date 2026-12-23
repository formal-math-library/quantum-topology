/-
The Jones polynomial of the trivial links.
-/
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.TrivialLink

/-!
# The Jones polynomial of the trivial links

The trivial link with `k` components has a diagram without crossings, made of `k` simple closed
curves, and the Jones polynomial of such a diagram is `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`.
As the Jones polynomial of a diagram depends only on the isotopy class of the link, every
oriented diagram of the trivial link with `k` components has this Jones polynomial.

## Main results

* `LinkPoly.jones_of_isDiagramOf_unlink`, `LinkPoly.jones_of_isDiagramOf_trivialLink`: the Jones
  polynomial of an oriented diagram of the trivial link with `k` components, for the two standard
  parametrizations `Knot.unlink k` and `Knot.trivialLink k` of that link.
* `LinkPoly.exists_isDiagramOf_trivialLink_and_jones`: the trivial link has an oriented diagram,
  and all its oriented diagrams have the Jones polynomial
  `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`.
-/

open scoped Manifold

open LaurentPolynomial

namespace LinkPoly

open Diagram

/-- **The Jones polynomial of the trivial link with `k` components is
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`**, whatever oriented diagram of the link is used; here
the link is `Knot.unlink k`, the round circles in a row in the plane `z = 0`. -/
theorem jones_of_isDiagramOf_unlink {k : ℕ} {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o (Knot.unlink k)) : jones D o = (-T 1 - T (-1)) ^ (k - 1) := by
  obtain ⟨D₀, hD₀, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero k
  let P₀ : PD := ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩
  let o₀ : P₀.Orientation := ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    fun _ => true⟩
  have hP : P₀.IsDiagramOf o₀ (Knot.unlink k) :=
    ⟨D₀, PD.presents_of_numCrossings_eq_zero P₀ o₀ D₀ rfl rfl
      (D₀.crossingNumber_eq_zero_iff.1 hc), hD₀⟩
  rw [jones_eq_of_isDiagramOf h hP]
  exact jones_of_crossingless P₀ o₀ rfl

/-- **The Jones polynomial of the trivial link with `k` components is
`(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`**, whatever oriented diagram of the link is used; here
the link is `Knot.trivialLink k`, the circles bounding disjoint discs in a plane. -/
theorem jones_of_isDiagramOf_trivialLink {k : ℕ} {D : PD} {o : D.Orientation}
    (h : D.IsDiagramOf o (Knot.trivialLink k)) : jones D o = (-T 1 - T (-1)) ^ (k - 1) :=
  jones_of_isDiagramOf_unlink (h.of_isotopic (Knot.trivialLink_isotopic_unlink k))

/-- The trivial link with `k` components has an oriented diagram, and every oriented diagram of
it has the Jones polynomial `(-t ^ (1 / 2) - t ^ (-1 / 2)) ^ (k - 1)`. -/
theorem exists_isDiagramOf_trivialLink_and_jones (k : ℕ) :
    (∃ (P : PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k)) ∧
      ∀ (P : PD) (o : P.Orientation), P.IsDiagramOf o (Knot.trivialLink k) →
        jones P o = (-T 1 - T (-1)) ^ (k - 1) :=
  ⟨PD.exists_isDiagramOf_link _, fun _ _ h => jones_of_isDiagramOf_trivialLink h⟩

end LinkPoly
