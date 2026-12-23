/-
The operators `∂̄ + ∂̄*` on the smooth pairs over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.FunctionPart
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOperators

/-!
# The operators `∂̄ + ∂̄*` on smooth pairs

A one-form of length one on a closed three-orbifold gives a complex structure `J` of the pairs of a
section and a one-form.  The operator `∂̄ + ∂̄*` of the cylinder is the derivative in time and an
operator on pairs, which differs from the complex linear part of the extended Hessian by its complex
antilinear part, with a sign on one half of the pairs.

## Main definitions

* `FurtherProofs.Orbifold.dolbeaultPart`: the operator for an operator `D`.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.dolbeaultHessian`: the operator for the
  extended Hessian of a connection.

## Main results

* `FurtherProofs.Orbifold.dolbeaultPart_apply`: another form.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.dolbeaultHessian_comm`: it is complex
  linear.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.isBoundedTerm_dolbeaultHessian`: **it
  differs from the extended Hessian by a term of order zero**.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Module

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsBoundedTerm)

section Abstract

variable {S : Type*}

section Linear

variable [AddCommGroup S] [Module ℝ S] {J : End ℝ S} (p D : End ℝ S)

/-- The operator `(D - J D J) / 2 + k (D + J D J) / 2` with `k = p + J p J`. -/
def dolbeaultPart (J p D : End ℝ S) : End ℝ S :=
  complexHomotopy J D 1 + (p + J ∘ₗ p ∘ₗ J) ∘ₗ (D - complexHomotopy J D 1)

variable (hJ : ∀ u, J (J u) = -u)
include hJ

/-- The operator `h D - J h D J` with `h = (1 + p + J p J) / 2`. -/
theorem dolbeaultPart_apply (u : S) : dolbeaultPart J p D u =
    (2 : ℝ)⁻¹ • (D u + p (D u) + J (p (J (D u)))) -
      J ((2 : ℝ)⁻¹ • (D (J u) + p (D (J u)) + J (p (J (D (J u)))))) := by
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_add, map_smul, hJ, map_neg]
  module

/-- The operator is complex linear. -/
theorem dolbeaultPart_comm (u : S) :
    dolbeaultPart J p D (J u) = J (dolbeaultPart J p D u) := by
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_add, map_smul, hJ, map_neg]
  module

end Linear

variable [NormedAddCommGroup S] [InnerProductSpace ℝ S] {J p D : End ℝ S}

/-- The adjoint operator. -/
theorem inner_dolbeaultPart (hJ : ∀ u v, ⟪J u, v⟫ = -⟪u, J v⟫) (hp : p.IsSymmetric)
    (hD : D.IsSymmetric) (u v : S) : ⟪dolbeaultPart J p D u, v⟫ =
      ⟪u, complexHomotopy J D 1 v + (D - complexHomotopy J D 1) (p v + J (p (J v)))⟫ := by
  have hD' (u v : S) : ⟪D u, v⟫ = ⟪u, D v⟫ := hD u v
  have hp' (u v : S) : ⟪p u, v⟫ = ⟪u, p v⟫ := hp u v
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_add, map_smul, inner_add_left,
    inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, hJ, hD',
    hp']
  simp
  ring

/-- The operator and its adjoint differ from `D₀` by terms of order zero. -/
theorem isBoundedTerm_dolbeaultPart {T D₀ P : End ℝ S} {hT : SpectralFlow.SolvableOperator T}
    (hJ : IsBoundedTerm hT J) (hp : IsBoundedTerm hT p) (hD : IsBoundedTerm hT (D - D₀))
    (hP : D₀ = P) (hD₀ : IsBoundedTerm hT (P + J ∘ₗ P ∘ₗ J)) :
    IsBoundedTerm hT (dolbeaultPart J p D - D₀) ∧
      IsBoundedTerm hT (complexHomotopy J D 1 +
        (D - complexHomotopy J D 1) ∘ₗ (p + J ∘ₗ p ∘ₗ J) - D₀) := by
  subst hP
  have h1 : IsBoundedTerm hT (D - complexHomotopy J D 1) := by
    have h2 := ((hD.add (hJ.comp (hD.comp hJ))).add hD₀).smul (1 / 2)
    refine (congrArg (IsBoundedTerm hT) (LinearMap.ext fun u => ?_)).mp h2
    simp only [complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sub]
    module
  have h2 : IsBoundedTerm hT (complexHomotopy J D 1 - D₀) := by
    simpa using hD.sub h1
  have h3 := hp.add (hJ.comp (hp.comp hJ))
  exact ⟨by simpa [dolbeaultPart, add_sub_right_comm] using h2.add (h3.comp h1),
    by simpa [add_sub_right_comm] using h2.add (h1.comp h3)⟩

end Abstract

/-- Operators with the same symbol differ by a field. -/
private theorem HasSymbol.isFieldTerm_sub {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X]
    [CompactSpace X] {n : ℕ} {T : MetricFrame (𝓡 3) X n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {σ : Fin n → V →L[ℝ] V}
    {D D' : End ℝ (SmoothSection F)} (hD : HasSymbol F σ D) (hD' : HasSymbol F σ D') :
    IsFieldTerm (D - D') := by
  obtain ⟨-, Z, hZ, h1⟩ := hD
  obtain ⟨-, Z', hZ', h2⟩ := hD'
  refine ⟨_, hZ.add (hZ'.const_smul (-1)), fun u x => ?_⟩
  have h3 : (D - D') u x = D u x - D' u x := rfl
  rw [h3, h1, h2, add_sub_add_left_eq_sub]
  simp [sub_eq_add_neg]

namespace SliceDatum.UnitForm.IsSmooth

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} (hv : v.IsSmooth)
  {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : N.bundle.forms.IsSmooth A)

/-- The operator on smooth pairs which is `∂̄ + ∂̄*` of the cylinder with the derivative in time. -/
def dolbeaultHessian : End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  dolbeaultPart hv.isComplexField.sections.toLinearMap N.bundle.functionPart (N.bundle.hessian hA)

theorem dolbeaultHessian_comm (u : SmoothSection N.bundle.imaginaryPairs) :
    hv.dolbeaultHessian hA (hv.isComplexField.sections u) =
      hv.isComplexField.sections (hv.dolbeaultHessian hA u) :=
  dolbeaultPart_comm _ _ hv.sections_sections u

/-- **The term of order zero** of the operator, and its adjoint. -/
theorem isBoundedTerm_dolbeaultHessian :
    IsBoundedTerm N.solvableOperator
        (hv.dolbeaultHessian hA - N.bundle.hessian N.bundle.isConnection_zero.1) ∧
      ∃ R, IsBoundedTerm N.solvableOperator R ∧ ∀ u w : SmoothSection N.bundle.imaginaryPairs,
        ⟪(hv.dolbeaultHessian hA - N.bundle.hessian N.bundle.isConnection_zero.1) u, w⟫ =
          ⟪u, R w⟫ := by
  obtain ⟨a, b, h0⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  have h := InstantonKnot.isDirac_neg h0
  have h1 := isBoundedTerm_dolbeaultPart (hv.isBoundedTerm h).1
    (N.bundle.isFieldTerm_functionPart.isBoundedTerm h)
    ((HasSymbol.isFieldTerm_sub (QuaternionBundle.hasSymbol_hessian hA)
      (QuaternionBundle.hasSymbol_hessian N.bundle.isConnection_zero.1)).isBoundedTerm h)
    (QuaternionBundle.hessian_eq_operator _) (hv.isBoundedTerm h).2
  have hJ (u w : SmoothSection N.bundle.imaginaryPairs) :
      ⟪hv.isComplexField.sections u, w⟫ = -⟪u, hv.isComplexField.sections w⟫ := by
    rw [← hv.isComplexField.sections.inner_map_map, hv.sections_sections, inner_neg_left]
  refine ⟨h1.1, _, h1.2, fun u w => ?_⟩
  exact (inner_sub_left _ _ _).trans ((congrArg₂ (· - ·) (inner_dolbeaultPart hJ
    N.bundle.isSymmetric_functionPart (QuaternionBundle.isSymmetric_hessian hA) u w)
      (QuaternionBundle.isSymmetric_hessian N.bundle.isConnection_zero.1 u w)).trans
        (inner_sub_right _ _ _).symm)

end SliceDatum.UnitForm.IsSmooth

end FurtherProofs.Orbifold
