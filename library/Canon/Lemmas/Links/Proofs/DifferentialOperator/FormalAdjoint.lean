/-
The formal adjoint of a differential operator of first order in local coordinates.
-/
import Canon.Lemmas.Analysis.DiracSystem.FormalAdjoint
import Canon.Published.DifferentialOperator.FormalAdjoint

/-!
# The formal adjoint of a first-order operator in local coordinates

The formal adjoint `Published.DifferentialOperator.formalAdjoint` of a differential operator of
first order is again of first order, and `DiracSystem.formalAdjointZero` is its coefficient of order
zero.

## Main results

* `Published.Links.FormalAdjoint.formalAdjoint_eq`: the formal adjoint of `∑ i, a i ∂_{v i} + b` is
  `-∑ i, (a i)† ∂_{v i} + c`, where `c` is `DiracSystem.formalAdjointZero`.
* `Published.Links.FormalAdjoint.formalAdjointZero_apply`: this coefficient is determined by the
  values of the formal adjoint at constant functions.
* `Published.Links.FormalAdjoint.formalAdjointZero_apply_eq`: so it is for functions `ρ`, `a i` and
  `b` that need not be differentiable.
-/

namespace Published.Links.FormalAdjoint

open ContinuousLinearMap (adjoint)
open Published.DifferentialOperator (formalAdjoint)

variable {E F₁ F₂ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [CompleteSpace F₂]
  {ρ : E → ℝ} {a : ι → E → F₁ →L[ℝ] F₂} {x : E}

/-- **The coefficient of order zero of the formal adjoint.** For functions with values in real
Hilbert spaces, the formal adjoint `Published.DifferentialOperator.formalAdjoint` of the operator
`∑ i, a i ∂_{v i} + b` with respect to a density `ρ` without zeros takes `w` to
`-∑ i, (a i)† (∂_{v i} w) + c w`, where `c` is `DiracSystem.formalAdjointZero`. -/
theorem formalAdjoint_eq (v : ι → E) (b : E → F₁ →L[ℝ] F₂) {w : E → F₂} (hρ : ρ x ≠ 0)
    (hρ' : DifferentiableAt ℝ ρ x) (ha : ∀ i, DifferentiableAt ℝ (a i) x)
    (hw : DifferentiableAt ℝ w x) :
    formalAdjoint ρ (fun j : Option ι => j.elim [] fun i => [v i]) (fun j => j.elim b a) w x =
      -∑ i, adjoint (a i x) (fderiv ℝ w x (v i)) +
        DiracSystem.formalAdjointZero v ρ a b x (w x) := by
  let J₀ : (F₁ →L[ℝ] F₂) ≃ₗᵢ[ℝ] (F₂ →L[ℝ] F₁) := adjoint
  let J : (F₁ →L[ℝ] F₂) →L[ℝ] (F₂ →L[ℝ] F₁) := J₀.toContinuousLinearEquiv
  have h (i : ι) : fderiv ℝ (fun y => ρ y • adjoint (a i y) (w y)) x (v i) =
      adjoint (fderiv ℝ (fun y => ρ y • a i y) x (v i)) (w x) +
        ρ x • adjoint (a i x) (fderiv ℝ w x (v i)) := by
    have hd : HasFDerivAt (fun y => J (ρ y • a i y)) (J ∘L fderiv ℝ (fun y => ρ y • a i y) x) x :=
      J.hasFDerivAt.comp x (hρ'.fun_smul (ha i)).hasFDerivAt
    have h1 : fderiv ℝ (fun y => adjoint (ρ y • a i y) (w y)) x (v i) =
        adjoint (ρ x • a i x) (fderiv ℝ w x (v i)) +
          adjoint (fderiv ℝ (fun y => ρ y • a i y) x (v i)) (w x) :=
      congrArg (· (v i)) (hd.clm_apply hw.hasFDerivAt).fderiv
    simpa [add_comm] using h1
  have h0 : iteratedFDeriv ℝ 0 (fun y => ρ y • adjoint (b y) (w y)) x [].get =
      ρ x • adjoint (b x) (w x) := iteratedFDeriv_zero_apply _
  have h1 (i : ι) : iteratedFDeriv ℝ 1 (fun y => ρ y • adjoint (a i y) (w y)) x [v i].get =
      fderiv ℝ (fun y => ρ y • adjoint (a i y) (w y)) x (v i) := iteratedFDeriv_one_apply _
  rw [formalAdjoint, Fintype.sum_option]
  refine (congrArg ((ρ x)⁻¹ • ·) (congrArg₂ (· + ·) (congrArg _ h0)
    (Finset.sum_congr rfl fun i _ => congrArg _ ((h1 i).trans (h i))))).trans ?_
  simp only [Option.elim, List.length_nil, List.length_cons, zero_add, pow_zero, pow_one, one_smul,
    neg_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, smul_add, smul_neg,
    ← Finset.smul_sum, inv_smul_smul₀ hρ, DiracSystem.formalAdjointZero, map_sub, map_smulₛₗ,
    map_sum, sub_apply, smul_apply, sum_apply, conj_trivial]
  abel

/-- For differentiable coefficients, `DiracSystem.formalAdjointZero` takes a vector `y` to the value
of the formal adjoint `Published.DifferentialOperator.formalAdjoint` at the constant function `y`.
-/
theorem formalAdjointZero_apply (v : ι → E) (b : E → F₁ →L[ℝ] F₂) (hρ : ρ x ≠ 0)
    (hρ' : DifferentiableAt ℝ ρ x) (ha : ∀ i, DifferentiableAt ℝ (a i) x) (y : F₂) :
    DiracSystem.formalAdjointZero v ρ a b x y =
      formalAdjoint ρ (fun j : Option ι => j.elim [] fun i => [v i]) (fun j => j.elim b a)
        (fun _ => y) x := by
  rw [formalAdjoint_eq v b hρ hρ' ha (differentiableAt_const y)]
  simp

/-- For all data, differentiable or not, `DiracSystem.formalAdjointZero` is given by the formal
adjoint `Published.DifferentialOperator.formalAdjoint` with respect to the density `1`: its value at
a vector `y` is that of the formal adjoint of `∑ i, a' i ∂_{v i} + b` at the constant function `y`,
where `a' i` is the linear function with the derivative of `ρ (a i)` at `x`, divided by `ρ x`. -/
theorem formalAdjointZero_apply_eq (v : ι → E) (b : E → F₁ →L[ℝ] F₂) (y : F₂) :
    DiracSystem.formalAdjointZero v ρ a b x y =
      formalAdjoint (fun _ => 1) (fun j : Option ι => j.elim [] fun i => [v i])
        (fun j => j.elim b fun i z => (ρ x)⁻¹ • fderiv ℝ (fun z => ρ z • a i z) x z)
        (fun _ => y) x := by
  have h (i : ι) : HasFDerivAt (fun z => (ρ x)⁻¹ • fderiv ℝ (fun z => ρ z • a i z) x z)
      ((ρ x)⁻¹ • fderiv ℝ (fun z => ρ z • a i z) x) x :=
    ((ρ x)⁻¹ • fderiv ℝ (fun z => ρ z • a i z) x).hasFDerivAt
  rw [formalAdjoint_eq v b one_ne_zero (differentiableAt_const _) (fun i => (h i).differentiableAt)
    (differentiableAt_const y)]
  simp [DiracSystem.formalAdjointZero, (h _).fderiv, Finset.smul_sum]

end Published.Links.FormalAdjoint
