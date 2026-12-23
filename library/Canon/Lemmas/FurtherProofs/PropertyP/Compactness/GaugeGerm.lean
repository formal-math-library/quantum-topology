/-
Gauge transformations which are defined near a point of a framed manifold.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Defect

/-!
# Gauge transformations near a point

A smooth function to the unit quaternions which is defined near a point agrees near this point with
one that is defined on the whole manifold.  So the transform of a connection by such a function has
the properties which it has for gauge transformations on the whole manifold.

## Main results

* `FurtherProofs.PropertyP.exists_unit_eventuallyEq`: the function on the whole manifold.
* `FurtherProofs.PropertyP.contMDiffAt_gaugeTransform`: the transform is smooth.
* `FurtherProofs.PropertyP.curvature_gaugeTransform_of_eventually`: its curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Near a unit vector, the identity of a vector space agrees with a smooth map to the unit
sphere. -/
theorem exists_contDiff_norm_eq_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {c : F} (hc : ‖c‖ = 1) :
    ∃ φ : F → F, ContDiff ℝ ∞ φ ∧ (∀ z, ‖φ z‖ = 1) ∧ ∀ᶠ z in 𝓝 c, ‖z‖ = 1 → φ z = z := by
  let b : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set ψ : F → F := fun z => c + b z • (z - c) with hψ
  have h1 : ∀ z, ψ z ≠ 0 := fun z h0 => by
    have h2 : ‖b z • (z - c)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      rcases le_or_gt (1 / 2) ‖z - c‖ with h | h
      · rw [b.zero_of_le_dist (by rwa [dist_eq_norm]), zero_mul]
        norm_num
      · exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h.le
    rw [← neg_eq_of_add_eq_zero_right h0, norm_neg, hc] at h2
    norm_num at h2
  have h2 : ContDiff ℝ ∞ ψ := contDiff_const.add (b.contDiff.smul (contDiff_id.sub contDiff_const))
  refine ⟨fun z => ‖ψ z‖⁻¹ • ψ z, ?_, fun z => ?_, ?_⟩
  · exact ((h2.norm ℝ h1).inv fun z => norm_ne_zero_iff.2 (h1 z)).smul h2
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h1 z))]
  · filter_upwards [b.eventuallyEq_one] with z hz hz1
    have h3 : ψ z = z := by rw [hψ]; simp [hz]
    rw [h3, hz1, inv_one, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {x : M} {u : M → ℍ[ℝ]}

/-- **Functions to the unit quaternions near a point** agree near it with functions on the whole
manifold. -/
theorem exists_unit_eventuallyEq
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧ ‖u y‖ = 1) :
    ∃ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ (∀ y, ‖v y‖ = 1) ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨g, hg, hgu⟩ := exists_contMDiff_eventuallyEq (hu.mono fun y hy => hy.1)
  obtain ⟨φ, hφ, hφ1, hφe⟩ := exists_contDiff_norm_eq_one hu.self_of_nhds.2
  refine ⟨φ ∘ g, hφ.contMDiff.comp hg, fun y => hφ1 _, ?_⟩
  have h1 : Tendsto g (𝓝 x) (𝓝 (u x)) := hgu.self_of_nhds ▸ hg.continuous.continuousAt
  filter_upwards [h1.eventually hφe, hgu, hu] with y h2 h3 h4
  rw [Function.comp_apply, h2 (by rw [h3, h4.2]), h3]

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A B : ι → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- The transform of a form near a point depends only on the function near this point. -/
theorem gaugeTransform_eventuallyEq {v : M → ℍ[ℝ]} (h : u =ᶠ[𝓝 x] v) (i : ι) :
    gaugeTransform e u A i =ᶠ[𝓝 x] gaugeTransform e v A i := by
  filter_upwards [h.eventuallyEq_nhds] with y hy
  simp only [gaugeTransform, frameDeriv, hy.mfderiv_eq, hy.eq_of_nhds]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The curvature at a point depends only on the form near this point. -/
theorem curvature_eq_of_eventuallyEq [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)
    (h : ∀ i, A i =ᶠ[𝓝 x] B i) (i j : ι) : curvature he A i j x = curvature he B i j x := by
  have h1 (i j : ι) : frameDeriv e i (A j) x = frameDeriv e i (B j) x := by
    simp only [frameDeriv, (h j).mfderiv_eq]
    rfl
  simp only [curvature, extDeriv, h1, (h _).eq_of_nhds]

/-- **The transform of a smooth form** by a function that is smooth near a point is smooth there. -/
theorem contMDiffAt_gaugeTransform (he : IsLocalFrameOn I E ∞ e univ) {i : ι}
    (hA : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i) x)
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧ ‖u y‖ = 1) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (gaugeTransform e u A i) x := by
  obtain ⟨v, hv, hv1, hvu⟩ := exists_unit_eventuallyEq hu
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (gaugeTransform_eventuallyEq hvu.symm i)
  have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (v y)⁻¹) x :=
    contMDiffAt_inv (hv x) (norm_ne_zero_iff.1 (by simp [hv1]))
  exact (contMDiffAt_mul (contMDiffAt_mul h1 hA) (hv x)).add (contMDiffAt_mul h1
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hv x))

/-- **The curvature of the transform** by a function that is smooth near a point. -/
theorem curvature_gaugeTransform_of_eventually [Fintype ι] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hu : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y ∧ ‖u y‖ = 1) (i j : ι) :
    curvature he (gaugeTransform e u A) i j x = (u x)⁻¹ * curvature he A i j x * u x := by
  obtain ⟨v, hv, hv1, hvu⟩ := exists_unit_eventuallyEq hu
  rw [← curvature_eq_of_eventuallyEq he (gaugeTransform_eventuallyEq hvu) i j,
    curvature_gaugeTransform he hv (fun y => norm_ne_zero_iff.1 (by simp [hv1])) hA, hvu.eq_of_nhds]

end FurtherProofs.PropertyP
