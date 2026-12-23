/-
The pull-back of a form to a covering along the translations and rotations of a point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.FlatEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Height
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Orbit

/-!
# The form of a moved base point

A connection is pulled back along the map which moves the base point by the time and the angle of a
point.  It comes from a surface, so it has no charge.

## Main definition

* `FurtherProofs.PropertyP.IsPlaneMotion.baseForm`: the pull-back.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.chargeDensity_baseForm`: it has no charge.
* `FurtherProofs.PropertyP.IsPlaneMotion.curvature_baseForm_eq_zero`: it is flat where the
  connection is.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]}

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ) (he : IsLocalFrameOn I E ∞ e univ) (A) (x₀ : M)

/-- The pull-back of the form `A` to the covering along the motions of the point `x₀`. -/
def baseForm (i : Fin 4) (p : h.rootData.Cover) : ℍ[ℝ] :=
  formPullback he (fun z => μ z x₀) A (h.height p) (placeRate e ρ i (h.rootData.proj p))

variable {A}
include h

theorem contDiff_orbitForm (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ContDiff ℝ ∞ (formPullback he (fun z => μ z x₀) A) :=
  contDiffOn_univ.1 (contDiffOn_formPullback isOpen_univ (h.contMDiff_orbit x₀).contMDiffOn hA)

omit [BoundarylessManifold I M] in
theorem periodic_orbitForm :
    Function.Periodic (formPullback he (fun z => μ z x₀) A) (2 * Complex.I) := fun z => by
  refine ContinuousLinearMap.ext fun c => ?_
  rw [h.formPullback_orbit he x₀, h.formPullback_orbit he x₀, h.add, h.two_rounds]

private theorem contMDiff_orbitValue (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i : Fin 4) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y : ℂ × M =>
      formPullback he (fun z => μ z x₀) A y.1 (placeRate e ρ i y.2) := fun y =>
  ((h.contDiff_orbitForm he x₀ hA).contMDiff.comp contMDiff_fst y).clm_apply
    ((h.contMDiff_placeRate he i).comp contMDiff_snd y)

omit [BoundarylessManifold I M] in
private theorem periodic_orbitValue (i : Fin 4) (x : M) :
    Function.Periodic (fun z => (fun y : ℂ × M =>
      formPullback he (fun z => μ z x₀) A y.1 (placeRate e ρ i y.2)) (z, x)) (2 * Complex.I) :=
  fun z => congrArg (fun L : ℂ →L[ℝ] ℍ[ℝ] => L _) (h.periodic_orbitForm he x₀ z)

theorem contMDiff_baseForm (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (h.baseForm A he x₀ i) :=
  h.contMDiff_comp_height (h.contMDiff_orbitValue he x₀ hA i) (h.periodic_orbitValue he x₀ i)

/-- **The curvature** of the pull-back. -/
theorem curvature_baseForm (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (i j : Fin 4)
    (p : h.rootData.Cover) :
    curvature (h.rootData.isLocalFrameOn_liftFrame he) (h.baseForm A he x₀) i j p =
      formCurvature (formPullback he (fun z => μ z x₀) A) (h.height p)
        (placeRate e ρ i (h.rootData.proj p)) (placeRate e ρ j (h.rootData.proj p)) := by
  have hβ := h.contDiff_orbitForm he x₀ hA
  have hZ : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℂ) (placeRate e ρ i) (h.rootData.proj p) := fun i =>
    (h.contMDiff_placeRate he i).mdifferentiable (by simp) _
  have h1 : ∀ i j, frameDeriv (h.rootData.liftFrame e) i (h.baseForm A he x₀ j) p =
      fderiv ℝ (formPullback he (fun z => μ z x₀) A) (h.height p)
          (placeRate e ρ i (h.rootData.proj p)) (placeRate e ρ j (h.rootData.proj p)) +
        formPullback he (fun z => μ z x₀) A (h.height p)
          (frameDeriv e i (placeRate e ρ j) (h.rootData.proj p)) := fun i j => by
    refine (h.frameDeriv_comp_height (h.contMDiff_orbitValue he x₀ hA j)
      (h.periodic_orbitValue he x₀ j) p i).trans (congrArg₂ (· + ·) ?_ ?_)
    · have h2 := ((hβ.differentiable (by simp) (h.height p)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (placeRate e ρ j (h.rootData.proj p)) (h.height p))).fderiv
      rw [h2]
      simp
    · exact frameDeriv_clm_apply e i (formPullback he (fun z => μ z x₀) A (h.height p)) (hZ j)
  have h2 : ∀ k, structureFunction (h.rootData.isLocalFrameOn_liftFrame he) i j k p =
      structureFunction he i j k (h.rootData.proj p) :=
    structureFunction_eq_of_mfderiv he _ (RootData.contMDiff_proj p)
      (.of_forall fun p k => RootData.mfderiv_proj_liftFrame k p) i j
  have h3 := congrArg (formPullback he (fun z => μ z x₀) A (h.height p))
    (h.frameDeriv_placeRate_sub he i j (h.rootData.proj p))
  rw [map_sub, map_sum] at h3
  simp only [map_smul] at h3
  simp only [curvature, extDeriv, h1, h2, formCurvature]
  refine congrArg₂ (· + ·) ?_ rfl
  refine (congrArg (_ - ·) h3.symm).trans ?_
  abel

/-- The pull-back has no charge. -/
theorem chargeDensity_baseForm (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (p : h.rootData.Cover) :
    chargeDensity (h.rootData.isLocalFrameOn_liftFrame he) (h.baseForm A he x₀) p = 0 := by
  obtain ⟨c, hc, hc0⟩ : ∃ c : Fin 4 → ℝ, c ≠ 0 ∧
      ∑ i, c i • placeRate e ρ i (h.rootData.proj p) = 0 := by
    have h1 := LinearMap.ker_ne_bot_of_finrank_lt (K := ℝ) (f := Fintype.linearCombination ℝ
      fun i => placeRate e ρ i (h.rootData.proj p)) (by simp [Complex.finrank_real_complex])
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
    exact ⟨c, hc0, (Fintype.linearCombination_apply ℝ _ c).symm.trans hc⟩
  refine neg_eq_zero.2 (sum_inner_eq_zero_of_sum_smul_eq_zero
    (F := fun i j => curvature _ (h.baseForm A he x₀) i j p)
    (fun i j => curvature_neg _ _ i j p) hc fun j => ?_)
  set β := formPullback he (fun z => μ z x₀) A
  have hL : IsLinearMap ℝ fun v => formCurvature β (h.height p) v
      (placeRate e ρ j (h.rootData.proj p)) := by
    constructor
    · intro v w
      simp only [formCurvature, map_add, _root_.add_apply, Ring.lie_def, add_mul, mul_add]
      abel
    · intro c v
      simp only [formCurvature, map_smul, _root_.smul_apply, Ring.lie_def, smul_mul_assoc,
        mul_smul_comm, smul_add, smul_sub]
  have h1 := congrArg hL.mk' hc0
  rw [map_sum, map_zero] at h1
  simp only [map_smul] at h1
  simp only [h.curvature_baseForm he x₀ hA]
  exact h1

/-- The pull-back is flat where `A` is. -/
theorem curvature_baseForm_eq_zero (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    {p : h.rootData.Cover} (hp : ∀ i j, curvature he A i j (μ (h.height p) x₀) = 0) (i j : Fin 4) :
    curvature (h.rootData.isLocalFrameOn_liftFrame he) (h.baseForm A he x₀) i j p = 0 := by
  rw [h.curvature_baseForm he x₀ hA, curvature_formPullback isOpen_univ
    (h.contMDiff_orbit x₀).contMDiffOn hA (mem_univ _)]
  simp [hp]

end IsPlaneMotion

end FurtherProofs.PropertyP
