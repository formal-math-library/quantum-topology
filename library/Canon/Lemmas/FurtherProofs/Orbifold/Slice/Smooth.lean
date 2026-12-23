/-
Sections whose covariant derivatives are smooth functions of them are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Smooth
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Transform
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge

/-!
# Smoothness of weak gauge transformations

A section of local class `L²_1` whose covariant derivative is the value of a smooth field of linear
maps on it is almost everywhere equal to a smooth section, because each of its derivatives is as
regular as the section.  So weak gauge transformations between smooth connections are smooth.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.exists_isSmooth_of_field`: smoothness of
  sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.exists_mem_gaugeGroup`: smoothness of gauge
  transformations.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (mapForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [I.Boundaryless] [T2Space M] {n : ℕ} {T : MetricFrame I M n}

omit [T2Space M] in
/-- **Smoothness.**  A section of local class `L²_1` whose covariant derivative is the value of a
smooth field of linear maps on it is almost everywhere equal to a smooth section. -/
theorem MetricBundle.IsLocalJet.exists_isSmooth_of_field {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {L : M → V →ₗ[ℝ] PiLp 2 fun _ : Fin n => V}
    (hL : ∀ w, F.cover.IsSmooth w → F.forms.cover.IsSmooth fun y => L (proj y) (w y)) {f : M → V}
    (h : F.IsLocalJet f fun x => L x (f x)) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w ∧ ∀ x, F.gradient w x = L x (w x) := by
  obtain ⟨w, hw, hfw, hd⟩ := InstantonKnot.MetricBundle.IsLocalJet.exists_isSmooth_of_field
    (L := fun y => L (proj y)) hL h.comp_proj
  have h1 : (w ∘ lift) ∘ proj = w := funext fun y => (eq_lift_of_ae_eq hw hfw y).symm
  refine ⟨w ∘ lift, (congrArg F.cover.IsSmooth h1).mpr hw, T.ae_volume_iff.2
    (hfw.mono fun y hy => hy.trans (congrFun h1 y).symm), fun x => ?_⟩
  have h2 := hd (lift x)
  rw [proj_lift] at h2
  exact (congrArg (fun u => F.cover.gradient u (lift x)) h1).trans h2

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

omit [T2Space M] in
/-- **Weak gauge transformations between smooth connections are smooth.** -/
theorem IsWeakGauge.exists_mem_gaugeGroup (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    (hu : F.IsWeakGauge A B u) :
    ∃ v ∈ F.gaugeGroup, u =ᵐ[T.volume] v ∧ F.gaugeTransform v A = B := by
  set L : M → ℍ[ℝ] →ₗ[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun x =>
    (mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]).flip (B x) -
      (mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip).flip (A x)
  obtain ⟨v, hv, huv, hd⟩ := MetricBundle.IsLocalJet.exists_isSmooth_of_field (L := L)
    (fun w hw => by
      have h1 := InstantonKnot.IsParallelPairing.isSmooth F.isParallelPairing_mul.forms hw hB
      have h2 := InstantonKnot.IsParallelPairing.isSmooth F.isParallelPairing_mul.flip.forms hw hA
      exact h1.sub h2) hu.isLocalJet
  have h1 (x : M) : ‖v x‖ = 1 := congrFun ((hv.continuous_norm.ae_eq_iff_eq T.volume
    continuous_const).1 (huv.mono fun y hy => (congrArg norm hy.symm).trans (hu.norm_eq_one y))) x
  refine ⟨v, ⟨hv, h1⟩, huv, funext fun x => PiLp.ext fun i => ?_⟩
  have h2 : F.deriv i v x = v x * B x i - A x i * v x := congrArg (fun p => p i) (hd x)
  have h3 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [h1 x])
  rw [gaugeTransform_apply, h2, mul_sub, inv_mul_cancel_left₀ h3, mul_assoc]
  abel

end QuaternionBundle

end FurtherProofs.Orbifold
