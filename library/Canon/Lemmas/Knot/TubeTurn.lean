/-
Tubes with the base point of their parametrization moved along the boundary torus.
-/
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.Knot.TubeOfFamily
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# Turned tubes

The solid torus of a tube can be parametrized from any point of its boundary, with the meridian and
the parallel in the directions of any pair of closed curves that are a meridian and a longitude.

## Main results

* `Knot.Tube.exists_turn`: the tube `(t, w) ↦ T i (t + θ, e^{iφ} w)`.
* `Knot.Tube.exists_turn_twist`: a tube with the same exterior whose meridian runs once round the
  knot, in either direction, and whose parallel runs once along it in the corresponding direction
  and any number of times round it.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The linear part of a turn of the solid torus. -/
def turnLinear (φ : ℝ) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (rotation (Circle.exp φ)).toContinuousLinearEquiv

/-- A turn of the solid torus. -/
theorem turnLinear_apply (φ : ℝ) (p : ℝ × ℂ) :
    turnLinear φ p = (p.1, Complex.exp (φ * Complex.I) * p.2) := by
  refine Prod.ext rfl ?_
  change rotation (Circle.exp φ) p.2 = _
  rw [rotation_apply, Circle.coe_exp]

/-- A turn of the solid torus keeps the standard orientation. -/
theorem preservesAt_turn (θ φ : ℝ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (fun q => turnLinear φ q + (θ, 0)) p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [fderiv_add_const, (turnLinear φ).fderiv]
  change 0 < LinearMap.det ((turnLinear φ : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ)
  rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp only [Matrix.of_apply, ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_coe,
    turnLinear_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- **The turned tube** `(t, w) ↦ T i (t + θ, e^{iφ} w)`. -/
theorem exists_turn (T : Tube L) {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (θ φ : ℝ) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L'), T'.PreservesOrientation o ∧
      T'.exterior = T.exterior ∧
      ∀ i t w, T' i (t, w) = T i (t + θ, Complex.exp (φ * Complex.I) * w) := by
  set σ : ℝ × ℂ → ℝ × ℂ := fun q => turnLinear φ q + (θ, 0) with hσ
  have hσa : ∀ t w, σ (t, w) = (t + θ, Complex.exp (φ * Complex.I) * w) := fun t w => by
    simp [hσ, turnLinear_apply]
  have hσs : ContDiff ℝ ∞ σ := (turnLinear φ).contDiff.add contDiff_const
  have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ σ) := fun i =>
    (T.contMDiff_self i).comp hσs.contMDiff
  have hd : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ σ) p) := fun i p => by
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
      (hσs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hσ, fderiv_add_const,
      (turnLinear φ).fderiv]
    exact (T.mfderiv_self_injective i _).comp (turnLinear φ).injective
  obtain ⟨L', T', hT'⟩ := exists_of_family (fun i => T i ∘ σ)
    (fun i => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hG i)
    (fun i t w => by
      simp only [comp_apply, hσa]
      rw [add_right_comm, T.periodic])
    (fun i p => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hd i p)
    fun i j a b w w' h => by
      simp only [comp_apply, hσa] at h
      obtain ⟨hij, hw, k, hk⟩ := T.injective h
      exact ⟨hij, mul_left_cancel₀ (Complex.exp_ne_zero _) hw, k, by linarith⟩
  refine ⟨L', T', fun i p => ?_, ?_, fun i t w => ?_⟩
  · rw [hT']
    exact (hT i _).comp (preservesAt_turn θ φ p) ((T.contMDiff_self i).mdifferentiableAt (by simp))
      (hσs.contMDiff.mdifferentiableAt (by simp))
  · refine congrArg compl (iUnion_congr fun i => ?_)
    rw [hT', image_comp]
    congr 1
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨t', w'⟩, ⟨-, hw'⟩, h⟩
      rw [hσa] at h
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨mem_univ _, ?_⟩
      rw [mem_ball_zero_iff] at hw' ⊢
      simpa [Complex.norm_exp_ofReal_mul_I] using hw'
    · rintro ⟨-, hw⟩
      refine ⟨(t - θ, Complex.exp (-(φ * Complex.I)) * w), ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hw
      · rw [hσa, sub_add_cancel, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          one_mul]
  · rw [hT', comp_apply, hσa]

/-- **Tubes for the pairs of a meridian and a longitude.**  For `ε = ± 1` and an integer `k` there
is a tube with the same exterior whose meridian is the curve `s ↦ T i (θ, e^{i(φ + εs)})` and whose
reversed parallel is the curve `s ↦ T i (θ - εs, e^{i(φ + ks)})`. -/
theorem exists_turn_twist (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (θ φ : ℝ) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k : ℤ) :
    ∃ (L' : Link (𝓡 3) M n) (T' : Tube L'), T'.PreservesOrientation o ∧
      T'.exterior = T.exterior ∧
      (∀ i (s : ℝ), T' i (0, Complex.exp (s * Complex.I)) =
        T i (θ, Complex.exp ((φ + ε * s : ℝ) * Complex.I))) ∧
      ∀ i (s : ℝ), T' i (-s, 1) = T i (θ - ε * s, Complex.exp ((φ + k * s : ℝ) * Complex.I)) := by
  obtain ⟨L₁, T₁, h₁, hx, hT₁⟩ := T.exists_turn hT θ φ
  rcases hε with rfl | rfl
  · refine ⟨L₁, T₁.twist fun _ => -k, fun i => twist_preserves _ (h₁ i),
      (T₁.exterior_twist _).trans hx, fun i s => ?_, fun i s => ?_⟩
    · rw [twist_apply, hT₁, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      · ring
      · congr 1
        push_cast
        ring
    · rw [twist_apply, hT₁, mul_one, ← Complex.exp_add]
      congr 2
      · push_cast
        ring
      · congr 1
        push_cast
        ring
  · have h₂ : (T₁.twist fun _ => k).PreservesOrientation o := fun i => twist_preserves _ (h₁ i)
    have hr : (T₁.twist fun _ => k).rev.exterior = (T₁.twist fun _ => k).exterior := by
      refine congrArg compl (iUnion_congr fun i => Subset.antisymm ?_ ?_)
      · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(-t, _), ⟨mem_univ _, by simpa using hw⟩, rfl⟩
      · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨(-t, (starRingEnd ℂ) w), ⟨mem_univ _, by simpa using hw⟩, by simp⟩
    refine ⟨_, (T₁.twist fun _ => k).rev, h₂.rev, hr.trans ((T₁.exterior_twist _).trans hx),
      fun i s => ?_, fun i s => ?_⟩
    · rw [rev_apply, twist_apply, hT₁, ← Complex.exp_conj, ← mul_assoc, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 2
      · ring
      · congr 1
        simp
        ring
    · rw [rev_apply, twist_apply, hT₁, map_one, mul_one, ← Complex.exp_add]
      congr 2
      · push_cast
        ring
      · congr 1
        push_cast
        ring

end Knot.Tube

end
