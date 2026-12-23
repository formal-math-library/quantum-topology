/-
Germs of diffeomorphisms of space that keep the first axis.
-/
import Canon.Lemmas.Manifold.GermKeeping
import Canon.Lemmas.Manifold.SupportedFamilyEquiv

/-!
# Germs that keep the first axis of space

A germ of a diffeomorphism of space that keeps the first axis, its direction and the orientation of
space is the end of an isotopy with small support that keeps the axis.

## Main results

* `FurtherNotions.KnotFloer.exists_isSupportedFamily_keeping_axis`.
-/

open Set Function Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KnotFloer

/-- Space as the product of the first axis and the plane of the other two. -/
private def axisEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 0, y 1, y 2)
      invFun := fun p => !₂[p.1, p.2.1, p.2.2]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

private theorem axisEquiv_apply (y : EuclideanSpace ℝ (Fin 3)) :
    axisEquiv y = (y 0, y 1, y 2) := rfl

/-- **Germs that keep the first axis**, its direction and the orientation of space are the ends of
isotopies that keep the axis and have their support near the way of the point. -/
theorem exists_isSupportedFamily_keeping_axis
    {B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 3)}
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hz : z 1 = 0 ∧ z 2 = 0)
    (hB : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ B y)
    (hBA : ∀ᶠ y in 𝓝 z, y 1 = 0 ∧ y 2 = 0 → B y 1 = 0 ∧ B y 2 = 0)
    (hP : 0 < fderiv ℝ B z (EuclideanSpace.single 0 1) 0) (hd : 0 < (fderiv ℝ B z).det)
    (hO : IsOpen O) (hzO : segment ℝ z (B z) ⊆ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧
      (∀ t y, Θ t y 1 = 0 ∧ Θ t y 2 = 0 ↔ y 1 = 0 ∧ y 2 = 0) ∧ Θ 1 =ᶠ[𝓝 z] B := by
  let e := axisEquiv
  have he : ∀ y : EuclideanSpace ℝ (Fin 3), (e y).2 = 0 ↔ y 1 = 0 ∧ y 2 = 0 := fun y => by
    rw [axisEquiv_apply, Prod.mk_eq_zero]
  have hes : Tendsto e.symm (𝓝 (e z)) (𝓝 z) :=
    e.symm.continuous.tendsto' _ _ (e.symm_apply_apply z)
  have hBd : HasFDerivAt B (fderiv ℝ B z) (e.symm (e z)) := by
    rw [e.symm_apply_apply]
    exact (hB.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hD : fderiv ℝ (fun p => e (B (e.symm p))) (e z) =
      (e : _ →L[ℝ] _) ∘L fderiv ℝ B z ∘L (e.symm : _ →L[ℝ] _) :=
    (e.hasFDerivAt.comp _ (hBd.comp _ e.symm.hasFDerivAt)).fderiv
  have h1 : LinearMap.det ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) ∘L
      fderiv ℝ (fun p => e (B (e.symm p))) (e z) ∘L ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ) :
        ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = fderiv ℝ B z (EuclideanSpace.single 0 1) 0 := by
    have h2 : e.symm (1, 0) = EuclideanSpace.single 0 1 := by
      rw [e.symm_apply_eq, axisEquiv_apply]
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [LinearMap.det_ring, hD]
    simp [h2, e, axisEquiv_apply]
  have h2 : (fderiv ℝ B z).det = LinearMap.det (fderiv ℝ (fun p => e (B (e.symm p))) (e z) :
      ℝ × (ℝ × ℝ) →ₗ[ℝ] ℝ × (ℝ × ℝ)) := by
    rw [hD]
    exact (LinearMap.det_conj (fderiv ℝ B z : _ →ₗ[ℝ] _) e.toLinearEquiv).symm
  have hBA' : ∀ᶠ p in 𝓝 (e z), p.2 = 0 → (e (B (e.symm p))).2 = 0 := by
    filter_upwards [hes.eventually hBA] with p hp h
    exact (he _).2 (hp ((he _).1 (by rwa [e.apply_symm_apply])))
  have hDA := snd_fderiv_inl_eq_zero ((he z).2 hz)
    (e.hasFDerivAt.comp _ (hBd.comp _ e.symm.hasFDerivAt)).differentiableAt hBA'
  have hF := LinearMap.det_eq_mul_det_of_snd_inl hDA
  obtain ⟨Θ, hΘ, hΘA, hΘB⟩ := exists_isSupportedFamily_keeping_fst
    (B := fun p => e (B (e.symm p))) (z := e z) (O := e.symm ⁻¹' O) ((he z).2 hz) (by
      filter_upwards [hes.eventually hB] with p hp
      exact e.contDiff.contDiffAt.comp p (hp.comp p e.symm.contDiff.contDiffAt)) hBA' (h1 ▸ hP)
    (pos_of_mul_pos_right (hF ▸ h2 ▸ hd) (h1 ▸ hP).le)
    (hO.preimage e.symm.continuous) (by
      rintro p ⟨a, b, ha, hb, hab, rfl⟩
      exact hzO ⟨a, b, ha, hb, hab, by simp⟩)
  refine ⟨fun t y => e.symm (Θ t (e y)), (hΘ.comp_equiv e).mono fun y hy => by simpa using hy,
    fun t y => ?_, ?_⟩
  · rw [← he, e.apply_symm_apply, hΘA, he]
  · filter_upwards [e.continuous.continuousAt.eventually hΘB] with y hy
    simp [hy]

end FurtherNotions.KnotFloer

end
