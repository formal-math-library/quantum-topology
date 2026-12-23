/-
Gauge transformations of a bundle of quaternion algebras over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Gauge transformations over orbifolds

A connection over an orbifold is given by its difference from the reference connection, a one-form
with values in the imaginary part of a bundle of quaternion algebras.  The gauge transformations of
determinant one are the smooth sections of norm one.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeGroup`: the gauge transformations.
* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform u A`: the transform of `A` by `u`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGaugeEquivalent A B`: gauge equivalence.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_mul`: the transforms by a product.
* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_comp_proj`: the transform on the
  manifold over the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B C : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : X → ℍ[ℝ]} {x : X}

variable (F) in
/-- The gauge transformations of determinant one: the smooth sections of norm one. -/
def gaugeGroup : Submonoid (X → ℍ[ℝ]) where
  carrier := {u | F.IsSmooth u ∧ ∀ x, ‖u x‖ = 1}
  one_mem' := ⟨isSmooth_one, fun _ => norm_one⟩
  mul_mem' {u v} hu hv := ⟨isSmooth_mul hu.1 hv.1, fun x => by simp [hu.2 x, hv.2 x]⟩

/-- The gauge transformations on the manifold over the orbifold. -/
theorem comp_proj_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) : u ∘ proj ∈ F.onCover.gaugeGroup :=
  ⟨hu.1, fun y => hu.2 (proj y)⟩

variable (F) in
/-- The transform `u⁻¹ A u + u⁻¹ ∇u` of the connection `A` by the section `u`. -/
def gaugeTransform (u : X → ℍ[ℝ]) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => (u x)⁻¹ * A x i * u x + (u x)⁻¹ * F.deriv i u x

theorem gaugeTransform_apply (u : X → ℍ[ℝ]) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X)
    (i : Fin n) : F.gaugeTransform u A x i = (u x)⁻¹ * A x i * u x + (u x)⁻¹ * F.deriv i u x := rfl

theorem ne_zero_of_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) (x : X) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hu.2 x])

theorem gaugeTransform_one (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.gaugeTransform 1 A = A := by
  funext x
  ext i : 1
  have h : F.deriv i (1 : X → ℍ[ℝ]) x = 0 := deriv_one
  simp [gaugeTransform_apply, h]

/-- **The transform by a product**, at a point. -/
theorem gaugeTransform_mul_apply (hu : F.IsDiffAt u x) (hv : F.IsDiffAt v x) (h0 : u x ≠ 0)
    (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (u * v) A x = F.gaugeTransform v (F.gaugeTransform u A) x := by
  ext i : 1
  have h : F.deriv i (u * v) x = F.deriv i u x * v x + u x * F.deriv i v x := deriv_mul hu hv
  simp only [gaugeTransform_apply, Pi.mul_apply, h, mul_inv_rev, mul_add, add_mul, mul_assoc,
    inv_mul_cancel_left₀ h0]
  abel

/-- **The transform by a product.** -/
theorem gaugeTransform_mul (hu : u ∈ F.gaugeGroup) (hv : v ∈ F.gaugeGroup)
    (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (u * v) A = F.gaugeTransform v (F.gaugeTransform u A) :=
  funext fun x => gaugeTransform_mul_apply (hu.1.isDiffAt x) (hv.1.isDiffAt x)
    (ne_zero_of_mem_gaugeGroup hu x) A

variable (F) in
/-- The connection `B` is a transform of `A` by a gauge transformation of determinant one. -/
def IsGaugeEquivalent (A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ u ∈ F.gaugeGroup, F.gaugeTransform u A = B

theorem IsGaugeEquivalent.refl (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.IsGaugeEquivalent A A :=
  ⟨1, one_mem _, gaugeTransform_one A⟩

theorem IsGaugeEquivalent.trans (h : F.IsGaugeEquivalent A B) (h' : F.IsGaugeEquivalent B C) :
    F.IsGaugeEquivalent A C := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨u * v, mul_mem hu hv, gaugeTransform_mul hu hv A⟩

variable [I.Boundaryless]

theorem inv_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) : (fun x => (u x)⁻¹) ∈ F.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => isSmoothAt_inv (hu.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup hu x), fun x => by simp [hu.2 x]⟩

theorem IsGaugeEquivalent.symm (h : F.IsGaugeEquivalent A B) : F.IsGaugeEquivalent B A := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨_, inv_mem_gaugeGroup hu, ?_⟩
  rw [← gaugeTransform_mul hu (inv_mem_gaugeGroup hu)]
  have h : (u * fun x => (u x)⁻¹) = 1 :=
    funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x)
  rw [h, gaugeTransform_one]

/-- **The transform on the manifold over the orbifold**, at a point. -/
theorem gaugeTransform_proj {y : Cover I X} (hu : F.IsDiffAt u (proj y))
    (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform u A (proj y) = F.onCover.gaugeTransform (u ∘ proj) (A ∘ proj) y := by
  ext i : 1
  exact congrArg (fun p => (u (proj y))⁻¹ * A (proj y) i * u (proj y) + (u (proj y))⁻¹ * p)
    (hu.deriv_proj i).symm

/-- **The transform on the manifold over the orbifold.** -/
theorem gaugeTransform_comp_proj (hu : F.IsSmooth u) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform u A ∘ proj = F.onCover.gaugeTransform (u ∘ proj) (A ∘ proj) :=
  funext fun y => gaugeTransform_proj (hu.isDiffAt (proj y)) A

end FurtherProofs.Orbifold.QuaternionBundle
