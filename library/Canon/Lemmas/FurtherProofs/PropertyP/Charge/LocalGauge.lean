/-
Gauge transformations on open parts of a framed manifold and the curvature.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Gauge transformations on open sets

Curvature and densities at a point depend on the connection near the point only, and a gauge
transformation given near a point is there equal to one on the whole manifold.

## Main results

* `FurtherProofs.PropertyP.exists_contMDiff_eventuallyEq`: the extension of a gauge
  transformation.
* `FurtherProofs.PropertyP.density_gaugeTransform_of_contMDiffOn`: densities and gauge
  transformations on open sets.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M} {u v : M → ℍ[ℝ]} {O : Set M}

/-- A function to the unit quaternions on an open set is near every point equal to one on the
manifold. -/
theorem exists_contMDiff_eventuallyEq [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (hO : IsOpen O) (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (h1 : ∀ y ∈ O, ‖u y‖ = 1) (hx : x ∈ O) :
    ∃ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧ (∀ y, ‖v y‖ = 1) ∧ v =ᶠ[𝓝 x] u := by
  have hux : ContinuousAt u x := hu.continuousOn.continuousAt (hO.mem_nhds hx)
  have hS : O ∩ {y | ‖u y - u x‖ < 1} ∈ 𝓝 x := inter_mem (hO.mem_nhds hx) <|
    (hux.sub continuousAt_const).norm.eventually_lt_const (by simp)
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hS
  set w : M → ℍ[ℝ] := fun y => u x + f y • (u y - u x)
  have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w :=
    contMDiff_const.add (contMDiff_of_tsupport fun y hy => by
      have hy' := hf (tsupport_smul_subset_left _ _ hy)
      exact f.contMDiff.contMDiffAt.smul
        ((hu.contMDiffAt (hO.mem_nhds hy'.1)).sub contMDiffAt_const))
  have hw0 : ∀ y, w y ≠ 0 := fun y hy => by
    have h2 : f y * ‖u y - u x‖ = 1 := by
      rw [← Real.norm_of_nonneg f.nonneg, ← norm_smul, ← norm_neg (f y • _), ← h1 x hx]
      exact (congrArg norm (eq_neg_of_add_eq_zero_left hy)).symm
    have h3 := (hf (subset_tsupport _ (left_ne_zero_of_mul (h2.trans_ne one_ne_zero)))).2
    exact (h2.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) f.le_one)).not_gt h3
  refine ⟨fun y => ‖w y‖⁻¹ • w y, fun y => ?_, fun y => ?_, ?_⟩
  · have h4 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) (w y) :=
      ((contDiffAt_norm ℝ (hw0 y)).inv (norm_ne_zero_iff.2 (hw0 y))).smul contDiffAt_id
    exact h4.comp_contMDiffAt (hw y)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 y))]
  · filter_upwards [f.eventuallyEq_one, hO.mem_nhds hx] with y hy hyO
    have h5 : w y = u y := by simp [w, hy]
    simp [h5, h1 y hyO]

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A B : ι → M → ℍ[ℝ]}

/-- The transform at a point depends on the function near the point. -/
theorem gaugeTransform_congr (h : v =ᶠ[𝓝 x] u) (i : ι) :
    gaugeTransform e v A i x = gaugeTransform e u A i x := by
  simp only [gaugeTransform, frameDeriv, h.eq_of_nhds, h.mfderiv_eq]
  rfl

/-- The transform by a function on an open set has imaginary values there. -/
theorem re_gaugeTransform_of_contMDiffOn [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (hO : IsOpen O) (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (h1 : ∀ y ∈ O, ‖u y‖ = 1) (hx : x ∈ O)
    (i : ι) (hA : (A i x).re = 0) : (gaugeTransform e u A i x).re = 0 := by
  obtain ⟨v, hv, hv1, hvu⟩ := exists_contMDiff_eventuallyEq hO hu h1 hx
  have h0 : v x ≠ 0 := norm_ne_zero_iff.1 (hv1 x ▸ one_ne_zero)
  rw [← gaugeTransform_congr hvu, gaugeTransform, Quaternion.re_add,
    re_inv_mul_frameDeriv (hv.mdifferentiable (by simp)) hv1, add_zero, mul_assoc, re_mul_comm,
    mul_assoc, mul_inv_cancel₀ h0, mul_one, hA]

variable [IsManifold I ∞ M] [Fintype ι] (he : IsLocalFrameOn I E ∞ e univ)

/-- The curvature at a point depends on the connection near the point. -/
theorem curvature_congr (h : ∀ i, A i =ᶠ[𝓝 x] B i) (i j : ι) :
    curvature he A i j x = curvature he B i j x := by
  have hd : ∀ k l, frameDeriv e k (A l) x = frameDeriv e k (B l) x := fun k l => by
    simp only [frameDeriv, (h l).mfderiv_eq]
    rfl
  simp only [curvature, extDeriv, hd, fun k => (h k).eq_of_nhds]

variable [FiniteDimensional ℝ E] [T2Space M]

omit [Fintype ι] in
include he in
/-- The transform by a function on an open set, multiplied by a function with support there. -/
theorem contMDiff_smul_gaugeTransform (hO : IsOpen O) (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O)
    (h1 : ∀ x ∈ O, ‖u x‖ = 1) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχO : tsupport χ ⊆ O)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => χ x • gaugeTransform e u A i x := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hxO := hχO (tsupport_smul_subset_left _ _ hx)
  obtain ⟨v, hv, hv1, hvu⟩ := exists_contMDiff_eventuallyEq hO hu h1 hxO
  have hinv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (v y)⁻¹ := fun y => by
    have h2 : ContDiffAt ℝ ∞ Inv.inv (v y) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞)
        (Units.mk0 (v y) (norm_ne_zero_iff.1 (hv1 y ▸ one_ne_zero)))
    exact h2.comp_contMDiffAt (hv y)
  have hm : ∀ {f g : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => f y * g y := fun hf hg =>
    contDiff_mul.comp_contMDiff (hf.prodMk_space hg)
  have h : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (gaugeTransform e v A i) :=
    (hm (hm hinv (hA i)) hv).add
      (hm hinv (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hv))
  refine ((hχ.smul h) x).congr_of_eventuallyEq ?_
  filter_upwards [hvu.eventuallyEq_nhds] with y hy
  exact congrArg (χ y • ·) (gaugeTransform_congr hy i).symm

/-- **The curvature of a gauge transform** on an open set. -/
theorem curvature_gaugeTransform_of_contMDiffOn [BoundarylessManifold I M] (hO : IsOpen O)
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (h1 : ∀ y ∈ O, ‖u y‖ = 1) (hx : x ∈ O)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : ι) :
    curvature he (gaugeTransform e u A) i j x = (u x)⁻¹ * curvature he A i j x * u x := by
  obtain ⟨v, hv, hv1, hvu⟩ := exists_contMDiff_eventuallyEq hO hu h1 hx
  rw [← hvu.eq_of_nhds, ← curvature_gaugeTransform he hv
    (fun y => norm_ne_zero_iff.1 (hv1 y ▸ one_ne_zero)) hA]
  refine curvature_congr he (fun k => ?_) i j
  filter_upwards [hvu.eventuallyEq_nhds] with y hy using (gaugeTransform_congr hy k).symm

variable {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {A B : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The densities at a point depend on the connection near the point. -/
theorem density_congr (h : ∀ i, A i =ᶠ[𝓝 x] B i) :
    energyDensity he A x = energyDensity he B x ∧ chargeDensity he A x = chargeDensity he B x := by
  simp only [energyDensity, chargeDensity, curvature_congr he h, and_self]

/-- **Gauge transformations on an open set preserve the densities** there. -/
theorem density_gaugeTransform_of_contMDiffOn [BoundarylessManifold I M] (hO : IsOpen O)
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O) (h1 : ∀ y ∈ O, ‖u y‖ = 1) (hx : x ∈ O)
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    energyDensity he (gaugeTransform e u A) x = energyDensity he A x ∧
      chargeDensity he (gaugeTransform e u A) x = chargeDensity he A x := by
  simp only [energyDensity, chargeDensity, inner_conj (h1 x hx), norm_mul,
    curvature_gaugeTransform_of_contMDiffOn he hO hu h1 hx hA, norm_inv, h1 x hx, inv_one, one_mul,
    mul_one, and_self]

end FurtherProofs.PropertyP
