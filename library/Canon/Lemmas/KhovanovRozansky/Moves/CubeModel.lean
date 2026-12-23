import Canon.Lemmas.KhovanovRozansky.Moves.QuotientCube
import Canon.Lemmas.Soergel.Model

/-!
# Models of complexes of graded bimodules by cubes of quotients

The terms of the Rouquier complex of a braid word are tensor products of the bimodules
`R ⊗_{R^s} R` and `R`; such a tensor product is the quotient of a polynomial ring, in one
variable for every strand at every level of the word, by the relations of the letters, and the
left and right actions of `R` are the multiplications by the variables of the top and of the
bottom level.  These quotients are those of the cube of resolutions of the braid diagram in the
`sl(n)` homology of Khovanov and Rozansky.

* `KhovanovRozansky.QuotientCube.unit`: the cube with one vertex and the zero ideal.
* `KhovanovRozansky.CubeModel`: a comparison map from a complex of graded bimodules to the
  quotients of a cube, compatible with the actions, the differentials and the gradings.
-/

open MvPolynomial MatrixFactorization Soergel

namespace KhovanovRozansky

variable {m : ℕ} {ι T : Type}

/-- The cube with one vertex and the zero ideal. -/
noncomputable def QuotientCube.unit (ι : Type) : QuotientCube ι Unit where
  I _ := ⊥
  deg _ := 0
  shift _ := 0
  coef _ _ := 0
  coef_mem _ _ p _ := by
    rw [zero_mul]
    exact zero_mem _
  coef_eq_zero _ _ _ := rfl

/-- A model of a complex of graded bimodules by a cube of quotients: a linear map `Θ` to the
product of the quotients that takes the left multiplication by the `p`-th variable to the
multiplication by `x_{top p}`, the right multiplication to that by `x_{bot p}`, the differential
to the differential of the cube, and an element of bidegree `(a, b)` to a family of classes of
homogeneous polynomials, of degree `a + a₀` counted with the degree of the generator of the
vertex, at the vertices of cohomological degree `b + b₀`. -/
structure CubeModel [Fintype T] (Y : BimoduleComplex ℚ m) (C : QuotientCube ι T)
    (top bot : Fin m → ι) (a₀ b₀ : ℤ) where
  /-- the comparison map -/
  Θ : Y.carrier →ₗ[ℚ] (∀ t, MvPolynomial ι ℚ ⧸ C.I t)
  Θ_xl : ∀ p u t, Θ (Y.xl p u) t = (X (top p) : MvPolynomial ι ℚ) • Θ u t
  Θ_xr : ∀ p u t, Θ (Y.xr p u) t = (X (bot p) : MvPolynomial ι ℚ) • Θ u t
  Θ_d : ∀ u t', Θ (Y.d u) t' = ∑ t, C.D t t' (Θ u t)
  Θ_piece : ∀ a b u, u ∈ Y.piece a b → ∀ t, (C.deg t ≠ b + b₀ → Θ u t = 0) ∧
    ∃ q, HasDegree q (a + a₀ - C.shift t) ∧ Θ u t = Ideal.Quotient.mk (C.I t) q

end KhovanovRozansky
