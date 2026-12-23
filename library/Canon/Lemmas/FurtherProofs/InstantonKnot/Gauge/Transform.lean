/-
Gauge transformations of a bundle of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Local
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Gauge transformations

A connection is given by its difference from the reference connection, a one-form with values in
the imaginary part of a bundle of quaternion algebras.  The gauge transformations of determinant
one are the smooth sections of norm one.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeGroup`: the gauge transformations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeTransform u A`: the transform of `A` by `u`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsGaugeEquivalent A B`: gauge equivalence.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeTransform_mul`: the transforms by a product.
* `FurtherProofs.InstantonKnot.QuaternionBundle.localForm_gaugeTransform`: the transform in a
  gauge.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} {x : M} {k : T.Index} {i : Fin n}

variable (F) in
/-- The gauge transformations of determinant one: the smooth sections of norm one. -/
def gaugeGroup : Submonoid (M → ℍ[ℝ]) where
  carrier := {u | F.IsSmooth u ∧ ∀ x, ‖u x‖ = 1}
  one_mem' := ⟨isSmooth_one, fun _ => norm_one⟩
  mul_mem' {u v} hu hv := ⟨isSmooth_mul hu.1 hv.1, fun x => by simp [hu.2 x, hv.2 x]⟩

variable (F) in
/-- The transform `u⁻¹ A u + u⁻¹ ∇u` of the connection `A` by the section `u`. -/
def gaugeTransform (u : M → ℍ[ℝ]) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) :
    PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => (u x)⁻¹ * A x i * u x + (u x)⁻¹ * F.deriv i u x

theorem gaugeTransform_apply (u : M → ℍ[ℝ]) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M)
    (i : Fin n) : F.gaugeTransform u A x i = (u x)⁻¹ * A x i * u x + (u x)⁻¹ * F.deriv i u x := rfl

theorem ne_zero_of_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) (x : M) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hu.2 x])

theorem inv_mem_gaugeGroup (hu : u ∈ F.gaugeGroup) : (fun x => (u x)⁻¹) ∈ F.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => isSmoothAt_inv (hu.1.isSmoothAt x)
    (ne_zero_of_mem_gaugeGroup hu x), fun x => by simp [hu.2 x]⟩

theorem gaugeTransform_one (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.gaugeTransform 1 A = A := by
  funext x
  ext i : 1
  have h : F.deriv i (1 : M → ℍ[ℝ]) x = 0 := deriv_one
  simp [gaugeTransform_apply, h]

/-- **The transform by a product**, at a point. -/
theorem gaugeTransform_mul_apply (hu : F.IsDiffAt u x) (hv : F.IsDiffAt v x) (h0 : u x ≠ 0)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (u * v) A x = F.gaugeTransform v (F.gaugeTransform u A) x := by
  ext i : 1
  have h : F.deriv i (u * v) x = F.deriv i u x * v x + u x * F.deriv i v x := deriv_mul hu hv
  simp only [gaugeTransform_apply, Pi.mul_apply, h, mul_inv_rev, mul_add, add_mul, mul_assoc,
    inv_mul_cancel_left₀ h0]
  abel

/-- **The transform by a product.** -/
theorem gaugeTransform_mul (hu : u ∈ F.gaugeGroup) (hv : v ∈ F.gaugeGroup)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform (u * v) A = F.gaugeTransform v (F.gaugeTransform u A) :=
  funext fun x => gaugeTransform_mul_apply (hu.1.isDiffAt x) (hv.1.isDiffAt x)
    (ne_zero_of_mem_gaugeGroup hu x) A

variable (F) in
/-- The connection `B` is a transform of `A` by a gauge transformation of determinant one. -/
def IsGaugeEquivalent (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ u ∈ F.gaugeGroup, F.gaugeTransform u A = B

theorem IsGaugeEquivalent.refl (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.IsGaugeEquivalent A A :=
  ⟨1, one_mem _, gaugeTransform_one A⟩

theorem IsGaugeEquivalent.symm (h : F.IsGaugeEquivalent A B) : F.IsGaugeEquivalent B A := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨_, inv_mem_gaugeGroup hu, ?_⟩
  rw [← gaugeTransform_mul hu (inv_mem_gaugeGroup hu)]
  have h : (u * fun x => (u x)⁻¹) = 1 :=
    funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x)
  rw [h, gaugeTransform_one]

theorem IsGaugeEquivalent.trans (h : F.IsGaugeEquivalent A B) (h' : F.IsGaugeEquivalent B C) :
    F.IsGaugeEquivalent A C := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨u * v, mul_mem hu hv, gaugeTransform_mul hu hv A⟩

/-- **The transform in a gauge.** -/
theorem localForm_gaugeTransform {x : T.piece k} (hu : F.IsDiffAt u x)
    (h0 : u x ≠ 0) (i : Fin n) : F.localForm k (F.gaugeTransform u A) i x =
      PropertyP.gaugeTransform (T.gaugeFrame k) (fun y => F.read k u y) (F.localForm k A) i x := by
  have hr : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k u) x := (MetricBundle.isDiffAt_iff x.2).1 hu
  have h1 : F.read k u x ≠ 0 := (map_ne_zero_iff _ (F.turn k _).injective).2 h0
  rw [PropertyP.gaugeTransform, T.frameDeriv_gaugeFrame k hr]
  simp only [localForm, gaugeTransform_apply, map_add, F.turn_mul, F.turn_inv,
    MetricBundle.turn_deriv x.2 hu, F.form_apply, Ring.lie_def, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : F.turn k x (u x) = F.read k u x := rfl
  rw [h2, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  simp only [mul_add, add_mul, mul_sub, mul_assoc, inv_mul_cancel_left₀ h1]
  abel

end FurtherProofs.InstantonKnot.QuaternionBundle
