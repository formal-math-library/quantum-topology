import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.ProductLaws

/-!
# Pairings of series of coloured open diagrams with exponentials of struts

The formal Gaussian integral glues a series of coloured open diagrams to itself through struts
weighted by a matrix. The same finite sums are taken here for an arbitrary matrix, which need not
be invertible. The series to which this is applied are products of copies of the wheels element,
each with its legs at one colour.

## Main definitions

* `Jacobi.pairingSeries A P`: the series of trivalent graphs obtained from `P` by gluing through
  the struts weighted by `A`.
* `Jacobi.wheelsColour k c`: the wheels element with its legs at the colour `c`.
* `Jacobi.wheelsPairing k t`: two wheels elements glued to each other through struts weighted
  by `t`.
-/

noncomputable section

namespace Jacobi

variable {k : Type*} [Field k] [CharZero k] {q : ℕ}

/-- The series of trivalent graphs of a series `P` of coloured open diagrams glued through struts
weighted by the matrix `A`: in degree `n` the part with `2 n` trivalent vertices of the pairings
of the terms of `P` of degree at most `4 n`. -/
def pairingSeries (A : Matrix (Colour q) (Colour q) k)
    (P : GradedCompletion (TangleSpace.degreePart k (colourKinds q))) : Space.Completed k :=
  ⟨PowerSeries.mk fun n => Space.vertexProj k Empty (2 * n)
      (∑ d ∈ Finset.range (4 * n + 1), strutPairing A (GradedCompletion.component _ d P)),
    fun n => by
      rw [PowerSeries.coeff_mk]
      exact Space.vertexProj_mem k (2 * n) _⟩

/-- The formal Gaussian integral is the pairing of the perturbation with the inverse matrix. -/
theorem gaussianIntegral_eq_pairingSeries (Λ : Matrix (Colour q) (Colour q) k)
    (G : GradedCompletion (TangleSpace.degreePart k (colourKinds q))) :
    gaussianIntegral Λ G = pairingSeries Λ⁻¹ (gaussianPerturbation Λ G) :=
  rfl

/-- The term of degree `n` of the pairing of a series. -/
theorem component_pairingSeries (A : Matrix (Colour q) (Colour q) k)
    (P : GradedCompletion (TangleSpace.degreePart k (colourKinds q))) (n : ℕ) :
    GradedCompletion.component (Space.degreePart k) n (pairingSeries A P) =
      Space.vertexProj k Empty (2 * n)
        (∑ d ∈ Finset.range (4 * n + 1), strutPairing A (GradedCompletion.component _ d P)) := by
  simp [pairingSeries, GradedCompletion.component_apply]

variable (k) in
/-- The wheels element with all its legs at the colour `c`. -/
def wheelsColour (c : Colour q) : GradedCompletion (TangleSpace.degreePart k (colourKinds q)) :=
  GradedCompletion.mk _ fun d =>
    ⟨TangleSpace.union k (colourKinds q) c (Or.inl rfl)
        (GradedCompletion.component _ d (wheelsElement k)) 1, by
      have h := TangleSpace.union_mem_degreePart (k := k) (κ := colourKinds q) (s := c)
        (Or.inl rfl) (GradedCompletion.component_mem d (wheelsElement k))
        (SetLike.GradedOne.one_mem (A := TangleSpace.degreePart k (colourKinds q)))
      rwa [add_zero] at h⟩

/-- The term of degree `d` of the wheels element at a colour. -/
theorem component_wheelsColour (c : Colour q) (d : ℕ) :
    GradedCompletion.component (TangleSpace.degreePart k (colourKinds q)) d (wheelsColour k c) =
      TangleSpace.union k (colourKinds q) c (Or.inl rfl)
        (GradedCompletion.component _ d (wheelsElement k)) 1 := by
  rw [wheelsColour, GradedCompletion.component_mk]

variable (k) in
/-- The series of two wheels elements of different colours glued to each other through struts
weighted by `t`. -/
def wheelsPairing (t : k) : Space.Completed k :=
  pairingSeries !![0, t; t, 0] (wheelsColour k (0 : Colour 2) * wheelsColour k (1 : Colour 2))

end Jacobi

end
