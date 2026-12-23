/-
The term of degree one of a series of chord diagrams whose square, times a series that begins
`1 + z Θ`, is the wheels element.
-/
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Wheeling
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.DegreeSmall
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Kontsevich.Nu

/-!
# The term of degree one of a square root of the wheels element

Let `n` and `E` be series of chord diagrams on a circle that begin with the empty diagram, the
term of degree one of `E` being `z Θ` for the diagram `Θ` with one chord, and suppose that the
map `λ` to closed Jacobi diagrams sends `n * n * E` to the symmetrization `χ(Ω)` of the wheels
element. The wheels element has no term of degree one, the term of degree one of `n * n * E`
is `2 n₁ + z Θ`, the chord diagrams of degree one are the multiples of `Θ`, and `λ(Θ)`, the
circle with one chord, is not zero. Hence

* `Jacobi.apply_one_of_sq_mul_eq_wheels`: the term of degree one of `n` is `-(z / 2) Θ`.

For `E = exp (c Θ / 2)` this is the term of degree one of `exp (-c Θ / 4) ν^{1/2}`.
-/

open ChordDiagram

namespace Jacobi

open SmallDiagram

/-- If the map `λ` to closed Jacobi diagrams sends `n * n * E` to the symmetrization of the
wheels element, for series of chord diagrams `n` and `E` on a circle that begin with the empty
diagram, the term of degree one of `E` being `z` times the diagram `Θ` with one chord, then
the term of degree one of `n` is `-(z / 2) Θ`. -/
theorem apply_one_of_sq_mul_eq_wheels {K : Type*} [Field K] [CharZero K]
    (n E : ChordDiagram.Space.Completed K 1) (z : K)
    (h0 : (n 0 : ChordDiagram.Space K 1) = 1) (hE0 : (E 0 : ChordDiagram.Space K 1) = 1)
    (hE1 : (E 1 : ChordDiagram.Space K 1) =
      z • ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide)))
    (h : ofCompletedChordSpace K (n * n * E) = completedSymmetrization K (wheelsElement K)) :
    (n 1 : ChordDiagram.Space K 1) =
      -(z / 2) • ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide)) := by
  have e0 : Finset.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  have e1 : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := by decide
  have hnn0 : ((n * n) 0 : ChordDiagram.Space K 1) = 1 := by
    rw [Space.Completed.mul_apply, e0, Finset.sum_singleton]
    dsimp only
    rw [h0, mul_one]
  have hnn1 : ((n * n) 1 : ChordDiagram.Space K 1) = (n 1 : ChordDiagram.Space K 1) + n 1 := by
    rw [Space.Completed.mul_apply, e1, Finset.sum_pair (by decide)]
    dsimp only
    rw [h0, one_mul, mul_one]
  have hL : ((n * n * E) 1 : ChordDiagram.Space K 1) =
      z • ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide)) +
        ((n 1 : ChordDiagram.Space K 1) + n 1) := by
    rw [Space.Completed.mul_apply, e1, Finset.sum_pair (by decide)]
    dsimp only
    rw [hnn0, hnn1, hE0, hE1, one_mul, mul_one]
  have hR : GradedCompletion.component _ 1 (completedSymmetrization K (wheelsElement K)) = 0 := by
    rw [completedSymmetrization, GradedCompletion.component_mapL, component_one_wheelsElement,
      map_zero]
  have hspan : Space.degree K 1 1 ≤
      Submodule.span K {ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide))} := by
    unfold Space.degree
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [(OnCircles.order_eq_one_iff D).1 hD]
    exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hspan (n 1).2)
  have hC := congrArg (GradedCompletion.component _ 1) h
  rw [component_ofCompletedChordSpace, hR, hL, ← ha, ← add_smul, ← add_smul, map_smul,
    ofChordSpace_of_theta] at hC
  have hne : TangleSpace.of K (fun _ : Unit => SiteKind.circle) strut ≠ 0 :=
    TangleSpace.of_ne_zero_of_card_eq_zero K _ strut rfl
  have hza : z + (a + a) = 0 := (smul_eq_zero.1 hC).resolve_right hne
  rw [← ha]
  congr 1
  linear_combination hza / 2

end Jacobi
