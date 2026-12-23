import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCayley
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleIsomorphism

/-!
# The operators of a triple, degree by degree

The algebra is graded by heights modulo `N = height θ + 1`. A root `β` of `Δ₁` has a degree, the
sum of its coefficients on the first set of labels. In that degree the step of the triple sends a
vector of `β` to its image under the isomorphism and kills the other weight spaces, and the back
step of the opposite degree is its transpose. The operator of positive degree is the sum of the
powers of the step, that of negative degree minus the sum of the positive powers of the back step
and that of degree zero is one minus the operator of the Cartan part.

## Main definitions

* `LieAlgebra.BelavinDrinfeld.heightPart`: the grading.
* `LieAlgebra.BelavinDrinfeld.tripleStep`, `tripleBackStep`: the two steps.
* `LieAlgebra.BelavinDrinfeld.tripleOperator`: the family of operators.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

section Grading

variable [IsKilling ℂ g]

/-- One more than the height of a root. -/
def extendedPeriod (b : (rootSystem H).Base) (θ : H.root) : ℕ := (b.height θ).toNat + 1

/-- The part of the grading by heights modulo `N`: the root spaces of the roots of height `n`
modulo `N`, and the Cartan subalgebra when `N` divides `n`. -/
def heightPart (b : (rootSystem H).Base) (N : ℕ) (n : ℤ) : Submodule ℂ g :=
  (⨆ _ : (N : ℤ) ∣ n, H.toSubmodule) ⊔
    ⨆ β : {β : H.root // (N : ℤ) ∣ b.height β - n}, (rootSpace H β.1.1).toSubmodule

end Grading

variable [IsSimple ℂ g] {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤
    b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))

open Classical in
/-- The roots of `Δ₁` of a degree. -/
def sourceRootsOfDegree (n : ℤ) : Finset H.root :=
  Finset.univ.filter fun β ↦ ∃ c : T.source → ℕ,
    (rootSystem H).root β = ∑ γ, c γ • extendedSimpleRoot b θ hθ γ ∧ n = ∑ γ, (c γ : ℤ)

variable (e : Dual ℂ H → g)
  (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)

/-- The step of a triple in a degree: a vector of a root of `Δ₁` goes to its image. -/
def tripleStep (n : ℤ) : Module.End ℂ g :=
  ∑ β ∈ sourceRootsOfDegree T n, (B (e (-(rootSystem H).root β))).smulRight
    (iterateOn ϑ 1 (e ((rootSystem H).root β)))

/-- The transpose of the step in the opposite degree. -/
def tripleBackStep (n : ℤ) : Module.End ℂ g :=
  ∑ β ∈ sourceRootsOfDegree T (-n),
    (B (iterateOn ϑ 1 (e ((rootSystem H).root β)))).smulRight (e (-(rootSystem H).root β))

/-- The operators of a triple and a Cartan part. -/
def tripleOperator (r₀ : H ⊗[ℂ] H) (n : ℤ) : Module.End ℂ g :=
  if 0 < n then ∑ k ∈ Finset.range (finrank ℂ g + 1), tripleStep T e ϑ n ^ k
  else if n < 0 then -∑ k ∈ Finset.range (finrank ℂ g), tripleBackStep T e ϑ n ^ (k + 1)
  else 1 - B.tensorOperator (TensorProduct.comm ℂ g g
    (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀))

end LieAlgebra.BelavinDrinfeld

end
