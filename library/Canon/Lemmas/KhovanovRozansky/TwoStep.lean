import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.MatrixFactorization.KoszulForm

/-!
# The factorizations of the resolutions of a crossing are of Koszul type

The factorization of the oriented resolution of a crossing is the Koszul factorization of the
pairs `(π₁₄, x₁ - x₄)` and `(π₂₃, x₂ - x₃)`, that of the resolution with a wide edge is the
Koszul factorization of the pairs `(u₁, x₁ + x₂ - x₃ - x₄)` and `(u₂, x₁ x₂ - x₃ x₄)`, and the
factorization of an arc is the Koszul factorization of the pair `(π_{ij}, x_i - x_j)`, all in
their standard bases.
-/

open MatrixFactorization GradedFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The factorization of the oriented resolution of a crossing is of Koszul type of rank `2 + 2`,
for the pairs `(π₁₄, x₁ - x₄)` and `(π₂₃, x₂ - x₃)`. -/
theorem isTwoStep_resolutionZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    IsTwoStep (resolutionZero n i₁ i₂ i₃ i₄)
      (arcPoly n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₄))
      (MvPolynomial.X i₁ - MvPolynomial.X i₄)
      (arcPoly n (MvPolynomial.X i₂ : MvPolynomial ι ℚ) (MvPolynomial.X i₃))
      (MvPolynomial.X i₂ - MvPolynomial.X i₃) id :=
  isTwoStep_ofMatrix _ _ _ _ _ _ _ _ _ _ _ _
    (by unfold resolutionZeroMatrices; rw [neg_sub]) rfl

/-- The factorization of the resolution of a crossing with a wide edge is of Koszul type of rank
`2 + 2`, for the pairs `(u₁, x₁ + x₂ - x₃ - x₄)` and `(u₂, x₁ x₂ - x₃ x₄)`. -/
theorem isTwoStep_resolutionOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    IsTwoStep (resolutionOne n i₁ i₂ i₃ i₄)
      (wideEdgeU₁ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄))
      (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
      (wideEdgeU₂ n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄))
      (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄) id :=
  (isTwoStep_ofMatrix _ _ _ _ _ _ _ _ _ _ _ _
    (by
      unfold resolutionOneMatrices
      have e : (MvPolynomial.X i₃ + MvPolynomial.X i₄ - MvPolynomial.X i₁ - MvPolynomial.X i₂ :
          MvPolynomial ι ℚ)
          = -(MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄) := by
        ring
      rw [e]) rfl).gradingShift (-1)

/-- The factorization of an arc is of Koszul type of rank `1 + 1`, for the pair
`(π_{ij}, x_i - x_j)`. -/
theorem isOneStep_arcFactorization (n : ℕ) (i j : ι) :
    IsOneStep (arcFactorizationB n i j)
      (arcPoly n (MvPolynomial.X i : MvPolynomial ι ℚ) (MvPolynomial.X j))
      (MvPolynomial.X i - MvPolynomial.X j) id :=
  (isOneStep_koszul _ _ _ _ _).ofEq _

end KhovanovRozansky
