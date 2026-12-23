/-
The cylinder over the circle of length one and the ends of punctured surfaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSpaces
import Canon.Lemmas.Manifold.CircleLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds

/-!
# Cylinders over the circle

The ends of a punctured surface are cylinders over the circle of length one.  On such a cylinder we
have the operators `∂/∂s + i ∂/∂t + b s`, where `b s` acts on the functions on the circle.

## Main definitions

* `FarFloer.Taubes.circleMetric`: the circle of length one.
* `FarFloer.Taubes.cylinderLine b`: the operator `∂/∂s + i ∂/∂t + b s`.
* `FarFloer.Taubes.circularEnd s hs hj`: an end of a surface.
-/

universe u

open Bundle EmbeddedContact Manifold MeasureTheory Set UniformSpace
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

/-- The rotation field of the circle is smooth. -/
private theorem contMDiff_circleRotationField : ContMDiff (𝓡 1) (𝓡 1).tangent ∞
    fun z : Circle => (⟨z, circleRotationField z⟩ : TangentBundle (𝓡 1) Circle) := by
  let μ (q : Circle × ℝ) : Circle := q.1 * Circle.exp q.2
  have hμ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ μ :=
    contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)
  have h2 : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞ fun z : Circle =>
      (equivTangentBundleProd (𝓡 1) Circle 𝓘(ℝ, ℝ) ℝ).symm (⟨z, 0⟩, ⟨0, (1 : ℝ)⟩) :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_zeroSection ℝ (fun z : Circle => TangentSpace (𝓡 1) z)).prodMk contMDiff_const)
  refine ((hμ.contMDiff_tangentMap (m := ∞) (by simp)).comp h2).congr fun z => ?_
  have h3 : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) μ (z, 0) :=
    hμ.mdifferentiableAt (by simp)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (z, t)) 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod (.id ℝ ℝ)) :=
    (hasMFDerivAt_const z (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have h5 := (h3.hasMFDerivAt.comp (0 : ℝ) h4).mfderiv
  refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) =>
    (⟨z, L 1⟩ : TangentBundle (𝓡 1) Circle)) h5).trans ?_
  exact tangentBundle_mk_eq (𝓡 1) (by simp [μ]) rfl

/-- The unit vector field on the circle of length one. -/
theorem isLocalFrameOn_circle : IsLocalFrameOn (𝓡 1) (EuclideanSpace ℝ (Fin 1)) ∞
    (fun (_ : Fin 1) z => (2 * Real.pi) • circleRotationField z) univ := by
  have h0 (z : Circle) : (2 * Real.pi) • circleRotationField z ≠ 0 := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact smul_ne_zero Real.two_pi_pos.ne' fun h =>
      circleExpVelocity_ne_zero s ((circleRotationField_circleExp s).symm.trans h)
  refine ⟨fun {z} _ => .of_subsingleton 0 (h0 z), fun {z} _ => ?_, fun i =>
    (contMDiff_circleRotationField.const_smul_section (a := 2 * Real.pi)).contMDiffOn⟩
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
  rw [range_const, (finrank_eq_one_iff_of_nonzero _ (h0 z)).1 h1]

/-- The circle of length one. -/
def circleMetric : MetricFrame (𝓡 1) Circle 1 := .ofFrame isLocalFrameOn_circle

/-- The functions on the circle. -/
abbrev circleBundle : MetricBundle circleMetric ℂ := .trivial circleMetric ℂ

/-- The operators of order zero on functions on the circle. -/
abbrev CircleTerm : Type :=
  Completion (SmoothSection circleBundle) →L[ℝ] Completion (SmoothSection circleBundle)

private theorem units_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self s

/-- The end of the cylinder with the times of the sign `s`. -/
def circleEnd (s : ℤˣ) : circleMetric.cylinder.End (𝓡 1) :=
  circleMetric.cylinderEnd (s : ℤ) (units_mul_self s)

/-- The Borel sets of the circle. -/
abbrev circleBorel : MeasurableSpace Circle := borel Circle

attribute [local instance] circleBorel

theorem borelSpace_circle : BorelSpace Circle := ⟨rfl⟩

attribute [local instance] borelSpace_circle

/-- The functions on the cylinder of class `L²_1`. -/
abbrev CylinderSobolev : Type := (MetricBundle.trivial circleMetric.cylinder ℂ).jets

/-- The square integrable functions on the cylinder. -/
abbrev CylinderSquare : Type := Lp ℂ 2 circleMetric.cylinder.volume

/-- The operator `∂/∂s + i ∂/∂t + b s` over the cylinder. -/
def cylinderLine (b : ℝ →ᵇ CircleTerm) : CylinderSobolev →L[ℝ] CylinderSquare :=
  circleBundle.lineOperator (Ψ := circleEnd 1) (.trivial circleMetric.cylinder ℂ)
    ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ) b

variable {M : Type u} {v : Parametrisation M} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

/-- An end of a surface that is a cylinder over the circle of length one. -/
def circularEnd {T : MetricFrame 𝓘(ℝ, ℂ) (surface v) 2} (s : ℤˣ)
    {j : OpenPartialHomeomorph (ℝ × Circle) (surface v)}
    (hs : ∀ p : ℝ × Circle, p ∈ j.source ↔ 0 < ((s : ℤ) : ℝ) * p.1)
    (hj : circleMetric.cylinder.IsIdentification T j) : T.End (𝓡 1) where
  Slice := Circle
  frame := circleMetric
  sign := (s : ℤ)
  sign_mul_self := units_mul_self s
  map := j
  mem_source_map := hs
  isIdentification := hj

end FarFloer.Taubes
