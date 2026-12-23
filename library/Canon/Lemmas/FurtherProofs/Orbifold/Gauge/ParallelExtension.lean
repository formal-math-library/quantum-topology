/-
Parallel sections over orbifolds off a slight set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# Parallel sections off a slight set

Parallel sections with imaginary values over a connected open set of an orbifold off a slight set,
such as a link or a curve in dimension three, extend over it.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_covForm_eq_zero_of_isSlight`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

/-- **Parallel sections off a slight set** extend over the set, with constant norm. -/
theorem exists_covForm_eq_zero_of_isSlight {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.IsConnection a) {D U : Set X} (hD : IsSlight I (proj ⁻¹' D : Set (Cover I X))ᶜ)
    (hU : IsOpen U) (hUc : IsPreconnected U) {f : X → ℍ[ℝ]}
    (hf : ∀ x ∈ U ∩ D, F.IsSmoothAt f x ∧ (f x).re = 0 ∧ F.covForm a f x = 0) {x : X}
    (hx : x ∈ U ∩ D) (h0 : f x ≠ 0) : ∃ φ : X → ℍ[ℝ], ∀ y ∈ U,
      F.IsSmoothAt φ y ∧ ‖φ y‖ = 1 ∧ (φ y).re = 0 ∧ F.covForm a φ y = 0 := by
  set G := F.recentre ha.1
  obtain ⟨φ, hφ, hφf⟩ := MetricBundle.exists_isSmoothAt_of_isSlight (F := G.toMetricBundle) hD hU
    (b := 0) (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) (f := f) fun x hx =>
      ⟨(hf x hx).1, (congrFun (gradient_recentre ha.1 f) x).trans (hf x hx).2.2⟩
  have hφ' {y : X} (hy : y ∈ U) (i : Fin n) : G.deriv i φ y = 0 :=
    congrArg (fun v : PiLp 2 fun _ : Fin n => ℍ[ℝ] => v i) (hφ y hy).2
  have hn {y : X} (hy : y ∈ U) : ‖φ y‖ = ‖f x‖ := by
    rw [← hφf hx]
    exact MetricBundle.norm_eq_of_deriv_eq_zero (F := G.toMetricBundle) hU hUc
      (fun y hy => (hφ y hy).1.isDiffAt) (fun y hy => hφ' hy) hy hx.1
  have hre {y : X} (hy : y ∈ U) : (φ y).re = 0 := by
    have h1 := MetricBundle.norm_eq_of_deriv_eq_zero (F := MetricBundle.trivial _ ℝ) hU hUc
      (f := fun y => innerₗ ℍ[ℝ] 1 (φ y))
        (fun y hy => (G.isParallel_re.isSmoothAt (hφ y hy).1).isDiffAt) (fun y hy i =>
          (G.isParallel_re.deriv (hφ y hy).1.isDiffAt i).trans (by rw [hφ' hy, map_zero])) hy hx.1
    have h2 (q : ℍ[ℝ]) : innerₗ ℍ[ℝ] 1 q = q.re := by simp [Quaternion.inner_def]
    rw [h2, h2, hφf hx, (hf x hx).2.1, norm_zero, norm_eq_zero] at h1
    exact h1
  have h1 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨fun y => ‖f x‖⁻¹ • φ y, fun y hy =>
    ⟨.smul (φ := fun _ => ‖f x‖⁻¹) contMDiffAt_const (hφ y hy).1, ?_, ?_, ?_⟩⟩
  · rw [norm_smul, hn hy, norm_inv, norm_norm, inv_mul_cancel₀ h1]
  · rw [Quaternion.re_smul, hre hy, smul_zero]
  · rw [← gradient_recentre ha.1, MetricBundle.gradient_const_smul (hφ y hy).1.isDiffAt,
      (hφ y hy).2, Pi.zero_apply, smul_zero]

end FurtherProofs.Orbifold.QuaternionBundle
