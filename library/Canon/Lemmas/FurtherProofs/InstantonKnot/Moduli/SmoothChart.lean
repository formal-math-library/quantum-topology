/-
Smooth parametrisations of spaces of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Test

/-!
# Smooth parametrisations of spaces of solutions

A smooth family of solutions parametrises the solutions up to gauge equivalence.  Its derivatives
are sums of tangent vectors and of covariant derivatives.  So a form which vanishes on covariant
derivatives has the same integral over the space of solutions and over the parameters.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.IsSmoothChart V γ`: smooth parametrisations.
* `FurtherProofs.InstantonKnot.Problem.IsPositiveChart sgn V γ`: those which fit to the signs.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsPositiveChart.density_mul_value`: the values of forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ}

/-- The form `Ω` at the connection `A` vanishes if one of the directions is a covariant
derivative. -/
def VanishesOnGauge (F : QuaternionBundle T) (A : M → FormSpace)
    (Ω : (Λ × (M → FormSpace)) [⋀^Fin k]→ₗ[ℝ] ℝ) : Prop :=
  ∀ (y : Fin k → Λ × (M → FormSpace)) (i : Fin k) (ξ : M → ℍ[ℝ]), F.IsSmooth ξ →
    (∀ x, (ξ x).re = 0) → y i = (0, F.covForm A ξ) → Ω y = 0

namespace Problem

variable {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))}

/-- The derivative of a family of solutions. -/
def derivative (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) (s : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × (M → FormSpace) :=
  (fderiv ℝ (fun u => (γ u).parameter) s).toLinearMap.prod
    (InstantonKnot.variation (fun u => (γ u).field) s)

/-- The derivatives in `s` of the coordinates at the solution `γ s`. -/
def transition (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) (s : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  fderiv ℝ (fun u => coordinates k (γ s) (γ u)) s

variable [BoundarylessManifold I M] [T2Space M] [P.IsInvariant K]

/-- **Smooth parametrisations** of the solutions in `K` up to gauge equivalence.  The derivatives
are tangent vectors up to covariant derivatives. -/
structure IsSmoothChart (V : Set (EuclideanSpace ℝ (Fin k)))
    (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) : Prop extends
    IsOrbitChart F.boundedGaugeGroup edist (coordinates k) V γ where
  isSmoothFamily : F.forms.IsSmoothFamily V fun s => (γ s).field
  contDiffOn_parameter : ContDiffOn ℝ ∞ (fun s => (γ s).parameter) V
  exists_gaugePart : ∀ s ∈ V, ∀ v, ∃ ξ : M → ℍ[ℝ], F.IsSmooth ξ ∧ (∀ x, (ξ x).re = 0) ∧
    derivative γ s v = ∑ i, transition γ s v i •
      direction (P.frameAt ((γ s).parameter, (γ s).field) k i) + (0, F.covForm (γ s).field ξ)

/-- A smooth parametrisation whose orientation is given by the signs `sgn`. -/
structure IsPositiveChart (sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ)
    (V : Set (EuclideanSpace ℝ (Fin k))) (γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K) :
    Prop extends IsSmoothChart V γ where
  sgn_mul_abs_det : ∀ s ∈ V,
    sgn ((γ s).parameter, (γ s).field) (P.framedLinearization ((γ s).parameter, (γ s).field) k) *
      |(transition γ s).det| = (transition γ s).det

variable {V : Set (EuclideanSpace ℝ (Fin k))} {γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K}

/-- Forms on the derivatives of a smooth parametrisation. -/
theorem IsSmoothChart.apply_derivative (h : IsSmoothChart V γ) {s : EuclideanSpace ℝ (Fin k)}
    (hs : s ∈ V) {Ω : (Λ × (M → FormSpace)) [⋀^Fin k]→ₗ[ℝ] ℝ}
    (hΩ : VanishesOnGauge F (γ s).field Ω) :
    (Ω fun i => derivative γ s (EuclideanSpace.single i 1)) = (transition γ s).det *
      Ω fun i => direction (P.frameAt ((γ s).parameter, (γ s).field) k i) := by
  classical
  set b := fun i => direction (P.frameAt ((γ s).parameter, (γ s).field) k i)
  set L := transition γ s
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let B : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] Λ × (M → FormSpace) := e.toBasis.constr ℝ b
  have hB (v : EuclideanSpace ℝ (Fin k)) : B v = ∑ i, v i • b i := by
    rw [Module.Basis.constr_apply_fintype]
    rfl
  -- the gauge parts do not matter
  have h1 : (Ω fun i => derivative γ s (EuclideanSpace.single i 1)) =
      Ω fun i => B (L (EuclideanSpace.single i 1)) := by
    suffices h2 : ∀ J : Finset (Fin k), (Ω fun i => derivative γ s (EuclideanSpace.single i 1)) =
        Ω fun i => if i ∈ J then B (L (EuclideanSpace.single i 1)) else
          derivative γ s (EuclideanSpace.single i 1) by simpa using h2 Finset.univ
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      obtain ⟨ξ, hξ, hξ0, h3⟩ := h.exists_gaugePart s hs (EuclideanSpace.single j 1)
      rw [← hB] at h3
      set y := fun i => if i ∈ J then B (L (EuclideanSpace.single i 1)) else
          derivative γ s (EuclideanSpace.single i 1)
      have h4 : y = Function.update y j (B (L (EuclideanSpace.single j 1)) +
          (0, F.covForm (γ s).field ξ)) := by
        rw [← h3, eq_comm, Function.update_eq_self_iff]
        simp [y, hj]
      rw [ih, h4, Ω.map_update_add, hΩ _ j ξ hξ hξ0 (Function.update_self ..), add_zero]
      congr 1
      funext i
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi, y]
  -- linear algebra
  have h2 := congrArg (fun f : EuclideanSpace ℝ (Fin k) [⋀^Fin k]→ₗ[ℝ] ℝ => f (L ∘ e))
    ((Ω.compLinearMap B).eq_smul_basis_det e.toBasis)
  rw [h1]
  refine Eq.trans (congrArg Ω (funext fun i => ?_)) (h2.trans ?_)
  · simp [e]
  · have h3 : e.toBasis.det (L ∘ e) = L.det := by
      have h4 := e.toBasis.det_comp L.toLinearMap e.toBasis
      rw [e.toBasis.det_self, mul_one, e.coe_toBasis] at h4
      exact h4
    rw [AlternatingMap.smul_apply, smul_eq_mul, mul_comm, h3]
    refine congrArg (L.det * ·) (congrArg Ω (funext fun i => ?_))
    exact e.toBasis.constr_basis ℝ b i

/-- **The values of forms in a parametrisation.** -/
theorem IsPositiveChart.density_mul_value
    {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
    (h : IsPositiveChart sgn V γ) {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    {Ω : PairForm Λ M FormSpace k}
    (hΩ : VanishesOnGauge F (γ s).field (Ω ((γ s).parameter, (γ s).field))) :
    orbitDensity (coordinates k) γ s * P.value sgn Ω ((γ s).parameter, (γ s).field) =
      Ω ((γ s).parameter, (γ s).field) fun i => derivative γ s (EuclideanSpace.single i 1) := by
  rw [h.apply_derivative hs hΩ, value, ← mul_assoc, mul_comm (orbitDensity _ _ _)]
  exact congrArg (· * _) (h.sgn_mul_abs_det s hs)

end Problem

end FurtherProofs.InstantonKnot
