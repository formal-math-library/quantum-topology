import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.BallMotion
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Positive

/-!
# Coordinates of space

The space `ℂ × ℝ` of markings and Euclidean three-space, in which balls are moved, are identified
by a linear isometry for which the height is the last coordinate.

## Main definitions and results

* `HandleCalculus.Gamma4.spaceCoord`, `HandleCalculus.Gamma4.pullCoord`,
  `HandleCalculus.Gamma4.pushCoord`;
* `HandleCalculus.Gamma4.IsBallMotion.markingEquiv`.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundSphere roundBall)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates `x ↦ (x₀ + i x₁, x₂)`. -/
def spaceCoord : E3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, x 2)
      invFun := fun p => !₂[p.1.re, p.1.im, p.2]
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      map_add' := fun x y => by simp [Prod.ext_iff, Complex.ext_iff]
      map_smul' := fun c x => by simp [Prod.ext_iff, Complex.ext_iff] }

/-- The height is the last coordinate. -/
@[simp] theorem spaceCoord_apply (x : E3) : spaceCoord x = (⟨x 0, x 1⟩, x 2) := rfl

/-- The square norm in the coordinates. -/
theorem sqNorm_spaceCoord (x : E3) : sqNorm (spaceCoord x) = ‖x‖ ^ 2 := by
  rw [sqNorm, spaceCoord_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_mk]
  ring

/-- The coordinates of the closed unit ball. -/
theorem image_spaceCoord_closedBall : spaceCoord '' closedBall 0 1 = unitBall := by
  refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun p hp =>
    ⟨spaceCoord.symm p, ?_, spaceCoord.apply_symm_apply p⟩
  · show sqNorm (spaceCoord x) ≤ 1
    rw [sqNorm_spaceCoord, sq_le_one_iff₀ (norm_nonneg x)]
    exact mem_closedBall_zero_iff.1 hx
  · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← sqNorm_spaceCoord,
      spaceCoord.apply_symm_apply]
    exact hp

/-- A diffeomorphism of space read in Euclidean space. -/
def pullCoord (k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
  spaceCoord.toDiffeomorph.trans (k.trans spaceCoord.symm.toDiffeomorph)

/-- A diffeomorphism of Euclidean space read in `ℂ × ℝ`. -/
def pushCoord (K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) :=
  spaceCoord.symm.toDiffeomorph.trans (K.trans spaceCoord.toDiffeomorph)

/-- The values of a pulled diffeomorphism. -/
theorem pullCoord_apply (k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (x : E3) :
    pullCoord k x = spaceCoord.symm (k (spaceCoord x)) := rfl

/-- The values of a pushed diffeomorphism. -/
theorem pushCoord_apply (K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) (p : ℂ × ℝ) :
    pushCoord K p = spaceCoord (K (spaceCoord.symm p)) := rfl

/-- A pulled diffeomorphism keeps the ball if the given one does. -/
theorem image_pullCoord {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hk : k '' unitBall = unitBall) :
    pullCoord k '' closedBall 0 1 = closedBall 0 1 := by
  show (fun x => spaceCoord.symm (k (spaceCoord x))) '' _ = _
  rw [← image_image (fun p => spaceCoord.symm (k p)) spaceCoord, image_spaceCoord_closedBall,
    ← image_image spaceCoord.symm k, hk, ← image_spaceCoord_closedBall, image_image]
  simp only [ContinuousLinearEquiv.symm_apply_apply, image_id']

/-- A pushed diffeomorphism keeps the ball if the given one does. -/
theorem image_pushCoord {K : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} (hK : K '' closedBall 0 1 = closedBall 0 1) :
    pushCoord K '' unitBall = unitBall := by
  show (fun p => spaceCoord (K (spaceCoord.symm p))) '' _ = _
  rw [← image_spaceCoord_closedBall, image_image]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [← image_image spaceCoord K, hK]

/-- A pulled path is smooth with smooth inverses. -/
theorem IsDiffeoPath.contDiff_pullCoord {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ) :
    ContDiff ℝ ∞ (fun q : ℝ × E3 => pullCoord (Φ q.1) q.2) ∧
      ContDiff ℝ ∞ fun q : ℝ × E3 => (pullCoord (Φ q.1)).symm q.2 :=
  ⟨spaceCoord.symm.contDiff.comp
      (hΦ.contDiff.comp (contDiff_fst.prodMk (spaceCoord.contDiff.comp contDiff_snd))),
    spaceCoord.symm.contDiff.comp
      (hΦ.contDiff_symm.comp (contDiff_fst.prodMk (spaceCoord.contDiff.comp contDiff_snd)))⟩

/-- A pushed path is a path. -/
theorem isDiffeoPath_pushCoord {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3}
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × E3 => Φ q.1 q.2)
    (hΦ' : ContDiff ℝ ∞ fun q : ℝ × E3 => (Φ q.1).symm q.2) :
    IsDiffeoPath fun t => pushCoord (Φ t) :=
  ⟨spaceCoord.contDiff.comp
      (hΦ.comp (contDiff_fst.prodMk (spaceCoord.symm.contDiff.comp contDiff_snd))),
    spaceCoord.contDiff.comp
      (hΦ'.comp (contDiff_fst.prodMk (spaceCoord.symm.contDiff.comp contDiff_snd)))⟩

/-- A positive diffeomorphism pulls to one with positive determinant. -/
theorem IsPositive.det_pullCoord {k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hk : IsPositive k) (x : E3) :
    0 < (fderiv ℝ (pullCoord k) x).det := by
  have h : HasFDerivAt (pullCoord k) ((spaceCoord.symm : ℂ × ℝ →L[ℝ] E3).comp
      ((fderiv ℝ k (spaceCoord x)).comp (spaceCoord : E3 →L[ℝ] ℂ × ℝ))) x :=
    spaceCoord.symm.hasFDerivAt.comp x
      (((k.contDiff.differentiable (by simp) _).hasFDerivAt).comp x spaceCoord.hasFDerivAt)
  rw [h.fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp]
  exact (LinearMap.det_conj (fderiv ℝ k (spaceCoord x) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ)
    spaceCoord.toLinearEquiv.symm).symm ▸ hk (spaceCoord x)

/-- A diffeomorphism which is the identity off a subset of the ball keeps the ball. -/
theorem image_closedBall_of_eq_off (J : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) {C : Set E3}
    (hC : C ⊆ closedBall 0 1) (hJ : ∀ x ∉ C, J x = x) :
    J '' closedBall 0 1 = closedBall 0 1 := by
  refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
    ⟨J.symm x, ?_, J.apply_symm_apply x⟩
  · by_contra hout
    refine hout ?_
    have e : J x = x := J.injective (hJ _ fun h => hout (hC h))
    rw [mem_preimage, e]
    exact hx
  · by_contra hout
    have := hJ _ fun h => hout (hC h)
    rw [J.apply_symm_apply] at this
    exact hout (this ▸ hx)

/-- A motion of the ball is equivalent to the identity as a marking. -/
theorem IsBallMotion.markingEquiv {h : E3 → E3} (hh : IsBallMotion h)
    {φ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} (hφ : ⇑φ = h) :
    MarkingEquiv (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (pushCoord φ) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, -, hΦD⟩ := hh
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hΦ hΦ'
  refine ⟨fun t => pushCoord (Φ t), isDiffeoPath_pushCoord hΦ.contDiff hΦ'.contDiff,
    fun t => (image_pushCoord (hΦD t)).trans (image_id _).symm, fun p _ => ?_, fun p _ => ?_⟩
  · show spaceCoord (Φ 0 (spaceCoord.symm p)) = p
    rw [hΦ0, spaceCoord.apply_symm_apply]
  · show spaceCoord (Φ 1 (spaceCoord.symm p)) = spaceCoord (φ (spaceCoord.symm p))
    rw [hΦ1, hφ]

end HandleCalculus.Gamma4

end
