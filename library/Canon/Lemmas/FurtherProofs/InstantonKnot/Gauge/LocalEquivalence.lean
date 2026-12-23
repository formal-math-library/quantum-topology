/-
Gauge equivalence on a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform

/-!
# Gauge equivalence on a set

Two connections may be gauge equivalent on a part of the manifold only, by a section which does not
extend to a section of norm one on the whole manifold.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsGaugeEquivalentOn F s A B`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsGaugeEquivalentOn.symm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsGaugeEquivalentOn.trans`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {s t : Set M}
  {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

variable (F) in
/-- On the set `s` the connection `B` is the transform of `A` by a smooth section of norm one. -/
def IsGaugeEquivalentOn (s : Set M) (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ u : M → ℍ[ℝ], (∀ x ∈ s, F.IsSmoothAt u x ∧ ‖u x‖ = 1) ∧ ∀ x ∈ s, F.gaugeTransform u A x = B x

theorem IsGaugeEquivalent.isGaugeEquivalentOn (h : F.IsGaugeEquivalent A B) (s : Set M) :
    F.IsGaugeEquivalentOn s A B := by
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨u, fun x _ => ⟨hu.1.isSmoothAt x, hu.2 x⟩, fun _ _ => rfl⟩

/-- The transform of a connection at a point depends on the connection at this point only. -/
theorem gaugeTransform_apply_congr {x : M} (u : M → ℍ[ℝ]) (h : A x = B x) :
    F.gaugeTransform u A x = F.gaugeTransform u B x := by
  simp only [gaugeTransform, h]

namespace IsGaugeEquivalentOn

theorem mono (h : F.IsGaugeEquivalentOn t A B) (hs : s ⊆ t) : F.IsGaugeEquivalentOn s A B := by
  obtain ⟨u, hu, hAB⟩ := h
  exact ⟨u, fun x hx => hu x (hs hx), fun x hx => hAB x (hs hx)⟩

/-- Gauge equivalence on a set is transitive. -/
theorem trans (h : F.IsGaugeEquivalentOn s A B) (h' : F.IsGaugeEquivalentOn s B C) :
    F.IsGaugeEquivalentOn s A C := by
  obtain ⟨u, hu, hAB⟩ := h
  obtain ⟨v, hv, hBC⟩ := h'
  refine ⟨u * v, fun x hx => ⟨isSmoothAt_mul (hu x hx).1 (hv x hx).1, ?_⟩, fun x hx => ?_⟩
  · rw [Pi.mul_apply, norm_mul, (hu x hx).2, (hv x hx).2, one_mul]
  · rw [gaugeTransform_mul_apply (hu x hx).1.isDiffAt (hv x hx).1.isDiffAt
      (norm_ne_zero_iff.1 (by simp [(hu x hx).2])), ← hBC x hx]
    exact gaugeTransform_apply_congr v (hAB x hx)

/-- Gauge equivalence on a set is symmetric. -/
theorem symm (h : F.IsGaugeEquivalentOn s A B) : F.IsGaugeEquivalentOn s B A := by
  obtain ⟨u, hu, hAB⟩ := h
  have h0 {x : M} (hx : x ∈ s) : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hu x hx).2])
  refine ⟨fun x => (u x)⁻¹, fun x hx => ⟨isSmoothAt_inv (hu x hx).1 (h0 hx), ?_⟩, fun x hx => ?_⟩
  · rw [norm_inv, (hu x hx).2, inv_one]
  · have h1 : (u * fun x => (u x)⁻¹) =ᶠ[𝓝 x] 1 := by
      filter_upwards [(hu x hx).1.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 (h0 hx))]
        with y hy
      exact mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)
    rw [← gaugeTransform_apply_congr _ (hAB x hx), ← gaugeTransform_mul_apply (hu x hx).1.isDiffAt
      (isSmoothAt_inv (hu x hx).1 (h0 hx)).isDiffAt (h0 hx)]
    refine Eq.trans ?_ (congrFun (gaugeTransform_one (F := F) A) x)
    ext i : 1
    rw [gaugeTransform_apply, gaugeTransform_apply, h1.self_of_nhds,
      MetricBundle.deriv_congr_of_eventuallyEq h1]

end IsGaugeEquivalentOn

end FurtherProofs.InstantonKnot.QuaternionBundle
