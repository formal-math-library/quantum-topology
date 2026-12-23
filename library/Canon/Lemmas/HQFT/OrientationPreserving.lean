/-
Orientation-preserving maps: the identity, composites and inverses.
-/
import Canon.AlgebraicTopology.HQFT.XManifold

/-!
# Orientation-preserving maps

A map between manifolds with orientations by chart signs preserves the orientations
(`HQFT.ManifoldOrientation.IsPreserving`) when the determinant of its differential in the
preferred charts has, at every point, the sign of the product of the chart signs at the point
and at its image.

* `HQFT.ManifoldOrientation.isPreserving_id`: the identity preserves every orientation.
* `HQFT.ManifoldOrientation.IsPreserving.comp`: a composite of differentiable
  orientation-preserving maps preserves the orientations.
* `HQFT.ManifoldOrientation.IsPreserving.symm`: the inverse of an orientation-preserving
  diffeomorphism preserves the orientations.
-/

open scoped Manifold ContDiff

noncomputable section

namespace HQFT.ManifoldOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]

/-- The square of a chart sign, as a real number, is `1`. -/
theorem coe_sign_mul_self (u : ℤˣ) : (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- The identity preserves every orientation. -/
theorem isPreserving_id (o : ManifoldOrientation I M) : o.IsPreserving o id := by
  intro m
  change 0 < (((o.sign m * o.sign m : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show E →L[ℝ] E from mfderiv I I id m).toLinearMap
  rw [mfderiv_id, Units.val_mul, Int.cast_mul, coe_sign_mul_self, one_mul]
  change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
  rw [LinearMap.det_id]
  exact one_pos

/-- A composite of differentiable orientation-preserving maps preserves the orientations. -/
theorem IsPreserving.comp {o : ManifoldOrientation I M} {o' : ManifoldOrientation I N}
    {o'' : ManifoldOrientation I P} {f : M → N} {g : N → P} (hg : o'.IsPreserving o'' g)
    (hf : o.IsPreserving o' f) (hgd : ∀ n, MDifferentiableAt I I g n)
    (hfd : ∀ m, MDifferentiableAt I I f m) : o.IsPreserving o'' (g ∘ f) := by
  intro m
  have h1 := hf m
  have h2 := hg (f m)
  change 0 < (((o.sign m * o''.sign (g (f m)) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show E →L[ℝ] E from mfderiv I I (g ∘ f) m).toLinearMap
  rw [mfderiv_comp m (hgd (f m)) (hfd m)]
  change 0 < (((o.sign m * o''.sign (g (f m)) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det ((show E →L[ℝ] E from mfderiv I I g (f m)).toLinearMap ∘ₗ
      (show E →L[ℝ] E from mfderiv I I f m).toLinearMap)
  rw [LinearMap.det_comp]
  have h3 := mul_pos h1 h2
  have h4 := coe_sign_mul_self (o'.sign (f m))
  rw [Units.val_mul, Int.cast_mul] at h3 ⊢
  rw [Units.val_mul, Int.cast_mul] at h3
  nlinarith [h3, h4]

/-- The inverse of an orientation-preserving diffeomorphism preserves the orientations. -/
theorem IsPreserving.symm {o : ManifoldOrientation I M} {o' : ManifoldOrientation I N}
    {k : WithTop ℕ∞} (hk : k ≠ 0) (ψ : M ≃ₘ^k⟮I, I⟯ N) (h : o.IsPreserving o' ψ) :
    o'.IsPreserving o ψ.symm := by
  intro n
  have h1 := h (ψ.symm n)
  rw [ψ.apply_symm_apply] at h1
  have hc : ψ.symm ∘ ψ = id := funext ψ.symm_apply_apply
  have h2 := mfderiv_comp (ψ.symm n) (ψ.symm.mdifferentiable hk (ψ (ψ.symm n)))
    (ψ.mdifferentiable hk (ψ.symm n))
  rw [hc, mfderiv_id, ψ.apply_symm_apply] at h2
  have h3 : LinearMap.det (show E →L[ℝ] E from mfderiv I I ψ.symm n).toLinearMap *
      LinearMap.det (show E →L[ℝ] E from mfderiv I I ψ (ψ.symm n)).toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have h4 : (show E →L[ℝ] E from mfderiv I I ψ.symm n).toLinearMap ∘ₗ
        (show E →L[ℝ] E from mfderiv I I ψ (ψ.symm n)).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap h2.symm
    rw [h4, LinearMap.det_id]
  change 0 < (((o'.sign n * o.sign (ψ.symm n) : ℤˣ) : ℤ) : ℝ) *
    LinearMap.det (show E →L[ℝ] E from mfderiv I I ψ.symm n).toLinearMap
  rw [mul_comm (o'.sign n)]
  set s : ℝ := (((o.sign (ψ.symm n) * o'.sign n : ℤˣ) : ℤ) : ℝ) with hs
  have hss : s * s = 1 := coe_sign_mul_self _
  nlinarith [h1, h3, hss, mul_pos h1 h1]

end HQFT.ManifoldOrientation
