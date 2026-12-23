/-
Connections of a bundle of quaternion algebras over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Connections over orbifolds

A connection over an orbifold is given by its difference from the reference connection, a smooth
one-form with values in the imaginary part of a bundle of quaternion algebras.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection`: the connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isConnection_comp_proj_iff`: connections on the
  manifold over the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsConnection.gaugeTransform`: transforms of connections
  are connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : X → ℍ[ℝ]} {x : X}

variable (F) in
/-- The one-form `A` is the difference of a connection from the reference connection. -/
def IsConnection (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  F.forms.IsSmooth A ∧ ∀ x i, (A x i).re = 0

theorem isConnection_zero : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩

/-- **Connections on the manifold over the orbifold.** -/
theorem isConnection_comp_proj_iff : F.onCover.IsConnection (A ∘ proj) ↔ F.IsConnection A :=
  and_congr_right fun _ => ((isOpenQuotientMap_proj I X).surjective.forall
    (p := fun x => ∀ i, (A x i).re = 0)).symm

namespace IsConnection

variable (hA : F.IsConnection A)
include hA

/-- Products of one-forms with functions. -/
theorem smul {φ : X → ℝ} (hφ : IsSmoothFunction I φ) : F.IsConnection fun x => φ x • A x :=
  ⟨hA.1.smul hφ, fun x i => by simp [hA.2 x i]⟩

theorem const_smul (c : ℝ) : F.IsConnection (c • A) := hA.smul contMDiff_const

theorem neg : F.IsConnection (-A) := ⟨hA.1.neg, fun x i => by simp [hA.2 x i]⟩

theorem add (hB : F.IsConnection B) : F.IsConnection (A + B) :=
  ⟨hA.1.add hB.1, fun x i => by simp [hA.2 x i, hB.2 x i]⟩

theorem sub (hB : F.IsConnection B) : F.IsConnection (A - B) :=
  ⟨hA.1.sub hB.1, fun x i => by simp [hA.2 x i, hB.2 x i]⟩

variable [I.Boundaryless]

/-- The transform of a connection by a gauge transformation near a point. -/
theorem isSmoothAt_gaugeTransform (hu : ∀ᶠ y in 𝓝 x, F.IsSmoothAt u y ∧ ‖u y‖ = 1) :
    F.forms.IsSmoothAt (F.gaugeTransform u A) x ∧ ∀ i, (F.gaugeTransform u A x i).re = 0 := by
  have h0 := eventually_lift (I := I) hu
  have h1 := (isConnection_comp_proj_iff.2 hA).isSmoothAt_gaugeTransform (x := lift x)
    (u := u ∘ proj) (h0.mono fun y hy => ⟨MetricBundle.isSmoothAt_proj.1 hy.1, hy.2⟩)
  have h2 : F.gaugeTransform u A ∘ proj =ᶠ[𝓝 (lift x)]
      F.onCover.gaugeTransform (u ∘ proj) (A ∘ proj) :=
    h0.mono fun y hy => gaugeTransform_proj hy.1.isDiffAt A
  refine ⟨InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq h1.1 h2, fun i => ?_⟩
  have h3 := h1.2 i
  rwa [← h2.self_of_nhds, Function.comp_apply, proj_lift] at h3

/-- **The transform of a connection by a gauge transformation is a connection.** -/
theorem gaugeTransform (hu : u ∈ F.gaugeGroup) : F.IsConnection (F.gaugeTransform u A) := by
  rw [← isConnection_comp_proj_iff, gaugeTransform_comp_proj hu.1]
  exact (isConnection_comp_proj_iff.2 hA).gaugeTransform (comp_proj_mem_gaugeGroup hu)

end IsConnection

end FurtherProofs.Orbifold.QuaternionBundle
