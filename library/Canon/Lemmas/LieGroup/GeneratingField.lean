/-
The generating vector fields of an action are the velocities of its one-parameter groups.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.LieGroup.ExponentialMap

/-!
# The generating vector fields of a group action

A vector `ξ` of the Lie algebra of a Lie group `G` is the velocity of the one-parameter group
`t ↦ exp (t ξ)`.  For a smooth action of `G` on `M` the curve `exp (t ξ) • x` leaves `x` with the
velocity `ξ_M(x)`, the value of the generating vector field.

## Main results

* `LieGroup.exists_oneParameterGroup`: the one-parameter groups.
* `LieGroup.generatingVectorField_eq_iff_exists_oneParameterGroup`: the generating vector field.
-/

open Set
open scoped Manifold ContDiff

universe u v w

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [T2Space G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Every vector `ξ` of the Lie algebra is the velocity of a one-parameter group. -/
theorem exists_oneParameterGroup (ξ : E) : ∃ c : ℝ → G, (∀ s t, c (s + t) = c s * c t) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ : ℝ →L[ℝ] E) := by
  obtain ⟨e, -, he0, he⟩ := exists_exponentialMap I G
  refine ⟨fun t => e (t • ξ), fun s t => ?_, ?_⟩
  · have h1 (r : ℝ) : HasRightLogDerivAt I (fun s : ℝ => e (s • ξ) * e (t • ξ)) ξ r :=
      (he ξ r).mul_const _
    have h2 (r : ℝ) : HasRightLogDerivAt I (fun s : ℝ => e ((s * 1 + t) • ξ)) ((1 : ℝ) • ξ) r :=
      (he ξ (r * 1 + t)).comp_mul_add
    rw [one_smul] at h2
    have h := eqOn_of_hasRightLogDerivAt (a := -(|s| + 1)) (b := |s| + 1) (t₀ := 0)
      ⟨by linarith [abs_nonneg s], by linarith [abs_nonneg s]⟩ (fun r _ => h2 r) (fun r _ => h1 r)
      (by simp [he0]) (show s ∈ Ioo (-(|s| + 1)) (|s| + 1) from
        ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩)
    simpa using h
  · refine (he ξ 0).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    change (1 : ℝ) • @id E (rightTranslate I (e ((0 : ℝ) • ξ)) ξ) = (1 : ℝ) • ξ
    rw [zero_smul, he0, rightTranslate, show (fun k : G => k * 1) = id from funext mul_one,
      mfderiv_id]
    rfl

variable {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]
  [ContMDiffSMul I J ∞ G M]

/-- **The generating vector field is the velocity of `exp (t ξ) • x`.**  For a smooth action of `G`
on `M` the vector `ξ_M(x)` is the velocity at `t = 0` of `c t • x`, where `c` is a one-parameter
group with velocity `ξ`. -/
theorem generatingVectorField_eq_iff_exists_oneParameterGroup (ξ : E) (x : M) (v : F) :
    generatingVectorField I J (G := G) ξ x = v ↔ ∃ c : ℝ → G, (∀ s t, c (s + t) = c s * c t) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ : ℝ →L[ℝ] E) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t => c t • x) 0
        (ContinuousLinearMap.toSpanSingleton ℝ v : ℝ →L[ℝ] F) := by
  have key {c : ℝ → G} (h : ∀ s t, c (s + t) = c s * c t)
      (hc : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 (ContinuousLinearMap.toSpanSingleton ℝ ξ : ℝ →L[ℝ] E)) :
      HasMFDerivAt 𝓘(ℝ, ℝ) J (fun t => c t • x) 0 (ContinuousLinearMap.toSpanSingleton ℝ
        (@id F (generatingVectorField I J (G := G) ξ x)) : ℝ →L[ℝ] F) := by
    have h0 : c 0 = 1 := by simpa using h 0 0
    have ho : ContMDiff I J ∞ fun g : G => g • x := contMDiff_id.smul contMDiff_const
    refine ((ho.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hc).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    change @id (E →L[ℝ] F) (mfderiv I J (fun g : G => g • x) (c 0)) ((1 : ℝ) • ξ) =
      (1 : ℝ) • @id (E →L[ℝ] F) (mfderiv I J (fun g : G => g • x) 1) ξ
    rw [h0, one_smul, one_smul]
  constructor
  · rintro rfl
    obtain ⟨c, h, hc⟩ := exists_oneParameterGroup (I := I) (G := G) ξ
    exact ⟨c, h, hc, key h hc⟩
  · rintro ⟨c, h, hc, hv⟩
    have h1 := congrArg (fun L : ℝ →L[ℝ] F => L 1) (hasMFDerivAt_unique (key h hc) hv)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
    exact h1

end LieGroup
