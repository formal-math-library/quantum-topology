/-
Parallel functions on a part of the three-sphere as parallel sections over a manifold above it.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Developing
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Intertwiner
import Canon.Lemmas.FurtherProofs.SingularForms.Sections

/-!
# Parallel sections over the complement of a link

A function on an open part of the sphere of unit quaternions which is parallel for the commutators
with a connection form gives a parallel section over a manifold above it.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.deriv_comp_eq_zero_of_fderiv`,
  `FurtherProofs.InstantonKnot.IsReading.deriv_comp_eq_zero`
-/

open scoped ContDiff Quaternion Topology
open SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V W : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N} {ψ : ℍ[ℝ] → ℍ[ℝ]}

/-- A function which is parallel at a point of the sphere is a parallel section there. -/
theorem IsReading.deriv_comp_eq_zero_of_fderiv (h : IsReading V G A₀ R F p) (hy : p y ∈ V)
    (h2 : ContDiffAt ℝ ∞ ψ (p y)) (hψ : ∀ a, fderiv ℝ ψ (p y) (p y * imUnit a) =
      ψ (p y) * A₀ a (p y) - A₀ a (p y) * ψ (p y)) :
    F.IsSmoothAt (ψ ∘ p) y ∧ ∀ i, F.deriv i (ψ ∘ p) y = 0 := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h3 : F.read k (ψ ∘ p) =ᶠ[𝓝 y] ψ ∘ p := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h4 : F.IsSmoothAt (ψ ∘ p) y := (MetricBundle.isSmoothAt_iff hk).2
    ((h2.comp_contMDiffAt h.contMDiff.contMDiffAt).congr_of_eventuallyEq h3)
  refine ⟨h4, fun i => ?_⟩
  have h5 := MetricBundle.turn_deriv hk h4.isDiffAt i
  rw [(h1 y hk).2.2.1, F.form_apply, (h1 y hk).2.2.2, h3.eq_of_nhds] at h5
  have h6 : Manifold.frameDeriv T.frame i (F.read k (ψ ∘ p)) y =
      Manifold.frameDeriv T.frame i (ψ ∘ p) y :=
    congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (T.frame i y)) h3.mfderiv_eq
  have h7 : Manifold.frameDeriv T.frame i (ψ ∘ p) y =
      ∑ a, R (p y) i a • (ψ (p y) * A₀ a (p y) - A₀ a (p y) * ψ (p y)) := by
    rw [Manifold.frameDeriv, mfderiv_comp y (h2.differentiableAt (by simp)).mdifferentiableAt
      (h.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      h.mfderiv_frame i hy, mfderiv_eq_fderiv]
    refine (map_sum (fderiv ℝ ψ (p y)) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_smul, hψ]
  rw [h5, h6, h7, Function.comp_apply, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ => by
    rw [smul_sub, smul_mul_assoc, mul_smul_comm]
    abel

/-- **Parallel functions** on a part of the sphere are parallel sections. -/
theorem IsReading.deriv_comp_eq_zero (h : IsReading V G A₀ R F p)
    (hψ : IsIntertwiner (radialForm A₀) (radialForm A₀) W ψ) (hW : IsOpen W) (hy : p y ∈ V)
    (hyW : p y ∈ W) : F.IsSmoothAt (ψ ∘ p) y ∧ ∀ i, F.deriv i (ψ ∘ p) y = 0 :=
  h.deriv_comp_eq_zero_of_fderiv hy (hψ.contDiffOn.contDiffAt (hW.mem_nhds hyW)) fun a => by
    rw [hψ.fderiv_eq _ _ hyW, radialForm_frame A₀ a (h.norm_eq_one y)]

end FurtherProofs.InstantonKnot
