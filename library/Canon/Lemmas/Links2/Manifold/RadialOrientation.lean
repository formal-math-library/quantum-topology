/-
The radial map preserves orientation in every dimension.
-/
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# The radial map preserves orientation

The map `(s, z) ↦ (1 + s) z` from `(-1, ∞) × Sⁿ` to `ℝⁿ⁺¹` preserves orientation, the radial
direction coming first.  For `n > 0` this is `Manifold.preservesAt_radial`; here the case `n = 0`,
where the sphere consists of the point `1` with the sign `+` and the point `-1` with the sign `-`,
is added.

## Main results

* `Published2.RadialOrientation.preservesAt_radial`: the statement for all `n`.
-/

open Module
open scoped Manifold

namespace Published2.RadialOrientation

/-- The radial map of the sphere `S⁰` preserves orientation. -/
private theorem preservesAt_radial_zero
    {p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1} :
    (Manifold.lineOrientation.prod (Manifold.sphereOrientation 0)).PreservesAt
      (Manifold.Orientation.euclidean (0 + 1)) Manifold.radial p := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  let c : Basis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0)) := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
  have hfp : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 0)) = 1 + 0 := by
    rw [finrank_prod, finrank_self, hfr]
  let b : Basis (Fin 1) ℝ (ℝ × EuclideanSpace ℝ (Fin 0)) :=
    ((Basis.singleton (Fin 1) ℝ).prod c).reindex finSumFinEquiv
  have hprod := _root_.Orientation.prod_reindex_orientation (finrank_self ℝ) hfr
    (Basis.singleton (Fin 1) ℝ) c hfp.symm
  have hb0 : b 0 = ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 0))) := by
    have h : finSumFinEquiv.symm (0 : Fin 1) = (Sum.inl 0 : Fin 1 ⊕ Fin 0) := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp only [b, Basis.reindex_apply, h, Basis.prod_apply]
    simp
  have hdet : (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.det
      (fun i => mfderiv (𝓘(ℝ, ℝ).prod (𝓡 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)))
        Manifold.radial p (b i)) = (p.2 : EuclideanSpace ℝ (Fin (0 + 1))) 0 := by
    have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)))
        Manifold.radial p (b 0) = (p.2 : EuclideanSpace ℝ (Fin (0 + 1))) := by
      rw [hb0]
      refine (Manifold.mfderiv_radial p 1 0).trans ?_
      rw [map_zero, smul_zero, add_zero, one_smul]
    have h2 (v : Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 1))) :
        (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.det v = v 0 0 := by
      rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
      simp
    exact (h2 _).trans (congrArg (fun v : EuclideanSpace ℝ (Fin (0 + 1)) => v 0) h1)
  have hE : (Manifold.Orientation.euclidean (0 + 1)).toFun (Manifold.radial p) =
      ((EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 0 + 1)).symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  have hsign := Manifold.basis_orientation_eq_sphereOrientation_iff 0 p.2
    (c.reindex (finCongr hfr.symm))
  have hsign' : (c.reindex (finCongr hfr.symm)).orientation =
      (Manifold.sphereOrientation 0).toFun p.2 ↔ 0 < (p.2 : EuclideanSpace ℝ (Fin (0 + 1))) 0 := by
    refine hsign.trans ?_
    rw [Basis.det_apply, Matrix.det_fin_one, Basis.toMatrix_apply]
    simp
  rcases (c.reindex (finCongr hfr.symm)).orientation_eq_or_eq_neg
    ((Manifold.sphereOrientation 0).toFun p.2) with h | h
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 0 + 1) hfp
      finrank_euclideanSpace_fin b (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis ?_ hE ?_
    · exact (congrArg (fun o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) => _root_.Orientation.prod
          (((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) o)
        h).trans hprod
    · exact (hsign'.1 h.symm).trans_eq hdet.symm
  · have hx : (p.2 : EuclideanSpace ℝ (Fin (0 + 1))) 0 < 0 := by
      have h1 : ¬ 0 < (p.2 : EuclideanSpace ℝ (Fin (0 + 1))) 0 := fun h2 =>
        Module.Ray.ne_neg_self _ ((hsign'.2 h2).trans h)
      refine lt_of_le_of_ne (not_lt.1 h1) fun h2 => ?_
      have h3 := norm_eq_of_mem_sphere p.2
      rw [EuclideanSpace.norm_eq] at h3
      simp [h2] at h3
    refine Manifold.Orientation.preservesAt_neg_neg_iff.1
      (Manifold.Orientation.preservesAt_neg_of_basis_det_neg (n := 0 + 1) hfp
        finrank_euclideanSpace_fin b (EuclideanSpace.basisFun (Fin (0 + 1)) ℝ).toBasis ?_ hE
        (hdet.trans_lt hx))
    have h1 := congrArg (fun o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 0))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) => -_root_.Orientation.prod
          (((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) o) h
    refine Eq.trans h1 ?_
    show -_root_.Orientation.prod _ (-_) = _
    rw [_root_.Orientation.prod_neg_right, hprod]
    exact neg_neg (b.reindex (finCongr hfp.symm)).orientation

/-- The radial map `(s, z) ↦ (1 + s) z` preserves orientation, the radial direction coming
first. -/
theorem preservesAt_radial {n : ℕ}
    {p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hp : -1 < p.1) :
    (Manifold.lineOrientation.prod (Manifold.sphereOrientation n)).PreservesAt
      (Manifold.Orientation.euclidean (n + 1)) Manifold.radial p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact preservesAt_radial_zero
  · exact Manifold.preservesAt_radial hn hp

end Published2.RadialOrientation
