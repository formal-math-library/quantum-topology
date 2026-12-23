/-
The difference of the densities of the charge of two connections over an orbifold is a divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Integral

/-!
# Transgression of the charge over orbifolds

The densities of the charge of two connections over an orbifold differ by the divergence of a vector
field.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.transgression`: the vector field.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.divergence_transgression`: its divergence.
* `FurtherProofs.Orbifold.QuaternionBundle.integral_mul_chargeDensity_sub`: the difference of the
  densities with a cut-off.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

variable (F A B) in
/-- The vector field whose divergence is the difference of the densities of the charge. -/
def transgression (x : X) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (PropertyP.wedgeField (fun i => B x i - A x i)
    fun i j => (2⁻¹ : ℝ) • (F.curvature A i j x + F.curvature B i j x) -
      (6⁻¹ : ℝ) • ⁅B x i - A x i, B x j - A x j⁆)

variable [I.Boundaryless] (hA : F.IsConnection A) (hB : F.IsConnection B)
include hA hB

/-- The transgression field on the manifold over the orbifold. -/
theorem transgression_comp_proj :
    F.transgression A B ∘ proj = F.onCover.transgression (A ∘ proj) (B ∘ proj) := by
  funext y
  rw [InstantonKnot.QuaternionBundle.transgression, Function.comp_apply, transgression]
  simp only [curvature_proj (hA.1.isDiffAt (proj y)), curvature_proj (hB.1.isDiffAt (proj y)),
    Function.comp_apply]

/-- The transgression field is smooth. -/
theorem isSmooth_transgression :
    (MetricBundle.trivial T ℝ).forms.IsSmooth (F.transgression A B) := by
  rw [MetricBundle.IsSmooth, transgression_comp_proj hA hB]
  exact InstantonKnot.QuaternionBundle.isSmooth_transgression (isConnection_comp_proj_iff.2 hA)
    (isConnection_comp_proj_iff.2 hB)

/-- **Transgression**: the difference of the densities of the charge is a divergence. -/
theorem divergence_transgression (x : X) :
    (MetricBundle.trivial T ℝ).divergence (F.transgression A B) x =
      F.chargeDensity B x - F.chargeDensity A x := by
  have h := InstantonKnot.QuaternionBundle.divergence_transgression
    (isConnection_comp_proj_iff.2 hA) (isConnection_comp_proj_iff.2 hB) (lift x)
  rw [← transgression_comp_proj hA hB] at h
  exact h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [T2Space X]

/-- **Green's formula** for the difference of the densities of the charge. -/
theorem integral_mul_chargeDensity_sub {φ : X → ℝ} (hφ : IsSmoothFunction I φ)
    (hc : HasCompactSupport φ) :
    ∫ x, φ x * (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
      -∫ x, ∑ i, T.frameDeriv i φ x * F.transgression A B x i ∂T.volume := by
  have h := (MetricBundle.trivial T ℝ).integral_inner_divergence (f := φ)
    (MetricBundle.isSmooth_trivial.2 hφ) (isSmooth_transgression hA hB) (.inl hc)
  have h1 : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b => mul_comm b a
  have h2 : ∀ x i, (MetricBundle.trivial T ℝ).gradient φ x i = T.frameDeriv i φ x :=
    fun x i => MetricBundle.deriv_trivial i φ x
  simpa only [divergence_transgression hA hB, PiLp.inner_apply, h1, h2] using h

end FurtherProofs.Orbifold.QuaternionBundle
