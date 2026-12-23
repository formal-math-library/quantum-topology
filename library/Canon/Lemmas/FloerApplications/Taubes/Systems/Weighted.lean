/-
Unknowns and equations that are given by functions, for functions with exponential weights.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SurfaceScale
import Canon.Lemmas.FloerApplications.Taubes.Systems.Basic

/-!
# Unknowns and equations with exponential weights

An operator on functions that decay at the positive ends of a punctured surface, and may grow slowly
at the negative ones, acts on square integrable functions after the product with an exponential.
Unknowns and equations for square integrable functions become such for the functions themselves.

## Main definitions

* `FarFloer.Taubes.ValueBorder.weighted hX G b`, `FarFloer.Taubes.ValueBorder.weightedCylinder r b`:
  unknowns and equations for functions on a surface and on the cylinder.
* `FarFloer.Taubes.weightedSystem hX hG T A b`: the equation for square integrable functions.
* `FarFloer.Taubes.integralForms hX`: the integrals of products with smooth functions.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set
open SingularInstanton (Border)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

namespace ValueBorder

/-- The functions are smooth, with compact support on the cylinder. -/
def IsTest (b : ValueBorder (ℝ × ℝ)) : Prop :=
  ∀ f ∈ range b.unknown ∪ range b.equation, ContDiff ℝ ∞ f ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧
    ∃ R : ℝ, ∀ s t, R ≤ |s| → f (s, t) = 0

/-- The functions as unknowns and equations for functions on the cylinder whose products with
`exp (r s)` are square integrable. -/
def weightedCylinder (r : ℝ) (b : ValueBorder (ℝ × ℝ)) : Border CylinderField CylinderField :=
  ⟨b.m, b.n, fun i s t => Real.exp (-(r * s)) * b.unknown i (s, t), fun f i =>
    ∫ p, ⟪onCylinder (b.equation i) p, onCylinder (fun q => Real.exp (r * q.1) * f q.1 q.2) p⟫
      ∂circleMetric.cylinder.volume, 0⟩

end ValueBorder

variable {M : Type u} {v : Parametrisation M} [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {X : v.Domain → ℂ} {G : v.Domain → ℝ} {r : ℝ}

section

variable [T1Space v.Domain] (hX : IsSurfaceField v σ l X)

/-- The functions as unknowns and equations for functions on the surface whose products with
`exp (-G)` are square integrable. -/
def ValueBorder.weighted (G : v.Domain → ℝ) (b : ValueBorder v.Domain) :
    Border (v.Domain → ℂ) (v.Domain → ℂ) :=
  ⟨b.m, b.n, fun i z => Real.exp (G z) * b.unknown i z, fun f i =>
    ∫ z : surface v, ⟪b.equation i z, Real.exp (-G z) * f z⟫ ∂(surfaceMetric hX).volume, 0⟩

/-- The integrals of the product with a smooth function of compact support. -/
def integralForms : Set ((v.Domain → ℂ) → ℝ) :=
  {q | ∃ w ∈ surfaceTests v,
    q = fun f => ∫ z : surface v, ⟪w z, f z⟫ ∂(surfaceMetric hX).volume}

end

/-- The equation with the potential `T` for the products of functions with `exp (-G)`. -/
def weightedSystem [CompactSpace v.Domain] [T2Space v.Domain] (hX : IsSurfaceField v σ l X)
    (hG : IsHeight v σ (fun _ => -r) G) (T : v.Domain → ℂ →L[ℝ] ℂ)
    (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder v.Domain) : SurfaceSystem v :=
  ⟨fun z => -((weightedPotential hX hG T).1 z).comp (.fst ℝ ℂ (ℂ × ℂ)),
    fun p t => A p t - r • .id ℝ ℂ, b⟩

section Term

variable {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

namespace IsSurfacePotential

variable (hT : IsSurfacePotential v σ l T A)
include hT

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Potentials are bounded terms. -/
theorem isBoundedTerm [CompactSpace v.Domain] [T1Space v.Domain] :
    IsBoundedTerm v fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  refine ⟨(hT.contMDiffOn.continuousOn.clm_comp continuousOn_const).neg, C, fun z _ => ?_⟩
  rw [norm_neg]
  exact ((T z).opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (ContinuousLinearMap.norm_fst_le ℝ ℂ (ℂ × ℂ))).trans (hC z))

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- Potentials have limits at the punctures. -/
theorem hasEndLoops : HasEndLoops σ l A fun z => -(T z).comp (.fst ℝ ℂ (ℂ × ℂ)) :=
  fun p hp ε hε => by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 (hT.tendsto p hp)).eventually_le_const hε]
      with z hz q
    have h1 : endTurn v p (σ p) (l p) z * (-(T z).comp (.fst ℝ ℂ (ℂ × ℂ))) q +
        A p (endCoordinate v p (σ p) z).im q.1 = -((endTurn v p (σ p) (l p) z • T z -
          A p (endCoordinate v p (σ p) z).im) q.1) := by
      simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', sub_apply,
        smul_apply, smul_eq_mul]
      ring
    rw [h1, norm_neg]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hz
      (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (norm_fst_le q) hε.le)

end IsSurfacePotential

variable [CompactSpace v.Domain] [T2Space v.Domain] (hX : IsSurfaceField v σ l X)
  (hG : IsHeight v σ (fun _ => -r) G) (hT : IsSurfacePotential v σ l T A)
include hT

/-- The term of a weighted system is bounded. -/
theorem isBoundedTerm_weightedSystem (A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (b : ValueBorder v.Domain) :
    IsBoundedTerm v (weightedSystem hX hG T A' b).term := by
  have h := (hT.add_height hX hG).isBoundedTerm
  rwa [weightedSystem, weightedPotential_eq hX hG hT]

/-- The term of a weighted system has the limits of the system. -/
theorem hasEndLoops_weightedSystem (b : ValueBorder v.Domain) :
    HasEndLoops σ l (weightedSystem hX hG T A b).limit (weightedSystem hX hG T A b).term := by
  have h := (hT.add_height hX hG).hasEndLoops
  have h1 : (fun p t => A p t + -r • .id ℝ ℂ) = fun p t => A p t - r • .id ℝ ℂ :=
    funext₂ fun p t => ContinuousLinearMap.ext fun z => by simp [sub_eq_add_neg]
  rw [h1] at h
  rwa [weightedSystem, weightedPotential_eq hX hG hT]

end Term

end FarFloer.Taubes
