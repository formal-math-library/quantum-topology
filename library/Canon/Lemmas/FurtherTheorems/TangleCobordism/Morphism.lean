import Canon.FurtherTheorems.TangleMovieMap

/-!
# Morphisms of the complexes of marked tangle diagrams, on chains

A morphism of the category `K_w` between the complexes of two marked tangle diagrams with the same
end points is the class of a map of their chains, linear over the polynomials in the end points.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsMorphism`: a map of chains that represents a morphism.
* `FurtherTheorems.TangleCobordism.IsNullMorphism`: one that represents zero.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D₀ D₁ D₂ : MarkedCode ε}

/-- The map of chains is linear over the end points. -/
def IsEndLinear (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) : Prop :=
  ∀ i v, f ((MvPolynomial.X (D₀.marking.boundaryMark D₀.orientation i) :
      MvPolynomial D₀.Mark ℚ) • v) =
    (MvPolynomial.X (D₁.marking.boundaryMark D₁.orientation i) : MvPolynomial D₁.Mark ℚ) • f v

/-- A map that is linear over the end points is linear over all polynomials in them. -/
theorem IsEndLinear.map_rename_smul {f : D₀.Chain n →ₗ[ℚ] D₁.Chain n} (hf : IsEndLinear f)
    (p : MvPolynomial (Fin a ⊕ Fin b) ℚ) : ∀ v,
    f ((MvPolynomial.rename (D₀.marking.boundaryMark D₀.orientation) p :
      MvPolynomial D₀.Mark ℚ) • v) =
    (MvPolynomial.rename (D₁.marking.boundaryMark D₁.orientation) p : MvPolynomial D₁.Mark ℚ) •
      f v := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro v
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq =>
    intro v
    rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    intro v
    rw [map_mul, map_mul, mul_smul, mul_smul, hp, MvPolynomial.rename_X, MvPolynomial.rename_X, hf]

/-- The map is, over the end points, a morphism of complexes of factorizations up to homotopy, of
parity `p` and internal degree `q`. -/
structure IsMorphism (p : ZMod 2) (q : ℤ) (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) : Prop where
  linear : IsEndLinear f
  homogeneous : IsHomogeneous n p 0 q f
  factor : ∀ v, D₁.factorDifferential n (f v) = paritySign p • f (D₀.factorDifferential n v)
  edge : ∃ K : D₀.Chain n →ₗ[ℚ] D₁.Chain n, IsEndLinear K ∧
    IsHomogeneous n (p + 1) 1 (q - (n + 1)) K ∧ ∀ v,
      D₁.edgeDifferential n (f v) - f (D₀.edgeDifferential n v) =
        D₁.factorDifferential n (K v) + paritySign p • K (D₀.factorDifferential n v)

/-- The map, of parity `p` and internal degree `q`, is zero in the homotopy category of complexes
over the homotopy category of factorizations. -/
def IsNullMorphism (p : ZMod 2) (q : ℤ) (f : D₀.Chain n →ₗ[ℚ] D₁.Chain n) : Prop :=
  ∃ η K : D₀.Chain n →ₗ[ℚ] D₁.Chain n, IsEndLinear η ∧ IsHomogeneous n p (-1) q η ∧
    (∀ v, D₁.factorDifferential n (η v) = paritySign p • η (D₀.factorDifferential n v)) ∧
    IsEndLinear K ∧ IsHomogeneous n (p + 1) 0 (q - (n + 1)) K ∧
    ∀ v, f v = D₁.edgeDifferential n (η v) + η (D₀.edgeDifferential n v) +
      (D₁.factorDifferential n (K v) + paritySign p • K (D₀.factorDifferential n v))

end FurtherTheorems.TangleCobordism
