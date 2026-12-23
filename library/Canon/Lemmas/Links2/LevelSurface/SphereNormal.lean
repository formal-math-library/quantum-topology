/-
The standard orientation of the unit sphere and vectors that point out of the ball.
-/
import Canon.Lemmas.Links2.LevelSurface.HypersurfaceBasis
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Sphere

/-!
# The unit sphere and its outward vectors

The unit sphere of `ℝⁿ⁺¹` is a level set of the function `‖y‖²`, which increases along the vectors
`ν` at `x` with `⟪x, ν⟫ > 0`.  Put in front of a positive basis of the tangent space of the sphere
such a vector gives a positive basis of `ℝⁿ⁺¹`.

## Main statements

* `Published2.mvfderiv_norm_sq_apply`: the differential of `‖y‖²`.
* `Published2.orientation_eq_sphereOrientation_iff`: the rule for the orientations.
* `Published2.exists_basis_sphere`: bases with the position vector in front.
-/

open Function Module
open scoped Manifold

namespace Published2

/-- The differential of the squared norm of Euclidean space. -/
theorem mvfderiv_norm_sq_apply {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    mvfderiv (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) x v = 2 * inner ℝ x v := by
  have h : mvfderiv (𝓡 n) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) x v =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) x v := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    rfl
  rw [h, fderiv_norm_sq_apply]
  simp

/-- A basis of the tangent space of the unit sphere at `x` is positive exactly when, with any vector
in front that has a positive inner product with `x`, it is a positive basis of the Euclidean
space. -/
theorem orientation_eq_sphereOrientation_iff {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x))
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1)))) (hc0 : 0 < inner ℝ x.1 (c (Fin.cast hd 0)))
    (hc : ∀ i, c (Fin.cast hd i.succ) = mvfderiv (𝓡 n)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (b i)) :
    b.orientation = (Manifold.sphereOrientation n).toFun x ↔
      c.orientation = (Manifold.Orientation.euclidean (n + 1)).toFun x.1 := by
  have hx : inner ℝ x.1 x.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  let w (i) : EuclideanSpace ℝ (Fin (n + 1)) := mvfderiv (𝓡 n)
    (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanSpace ℝ (Fin (n + 1))) x (b i)
  have hw (i) : inner ℝ x.1 (w i) = (0 : ℝ) := by
    have h1 : w i ∈ (ℝ ∙ x.1)ᗮ := range_mvfderiv_subtypeVal (n := n) x ▸ ⟨b i, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1
  have hli : LinearIndependent ℝ w := b.linearIndependent.map' _
    (LinearMap.ker_eq_bot.2 (injective_mvfderiv_subtypeVal_sphere x))
  have hle : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker (innerₛₗ ℝ x.1) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hw)
  obtain ⟨c', hc0', hc'⟩ := exists_basis_cons hd hli (ν := x.1) fun hm =>
    one_ne_zero (hx.symm.trans (hle hm))
  have h1 : c.orientation = c'.orientation :=
    orientation_cons_eq hd (fun i => (hc i).trans (hc' i).symm) (innerₛₗ ℝ x.1)
      (fun i => (congrArg _ (hc' i)).trans (hw i)) hc0
      ((one_pos.trans_eq hx.symm).trans_eq (congrArg (inner ℝ x.1) hc0').symm)
  have h2 : (Manifold.Orientation.euclidean (n + 1)).toFun x.1 =
      ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation :=
    (Basis.orientation_reindex _ _).symm
  have h3 : ⇑c' ∘ finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm =
      Fin.cons x.1 fun j : Fin n => w (finCongr finrank_euclideanSpace_fin.symm j) := by
    funext j
    refine Fin.cases hc0' (fun j => ?_) j
    exact hc' (finCongr finrank_euclideanSpace_fin.symm j)
  rw [Manifold.basis_orientation_eq_sphereOrientation_iff, h1, h2, eq_comm,
    Basis.orientation_eq_iff_det_pos, Basis.det_reindex, h3]

/-- The position vector of a point of the unit sphere, followed by a basis of the tangent space
there, is a basis of the Euclidean space. -/
theorem exists_basis_sphere {n : ℕ} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace (𝓡 n) x)) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) ℝ
      (EuclideanSpace ℝ (Fin (n + 1))), c (Fin.cast hd 0) = x.1 ∧
        (∀ i, c (Fin.cast hd i.succ) = mvfderiv (𝓡 n)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
            EuclideanSpace ℝ (Fin (n + 1))) x (b i)) ∧
        (b.orientation = (Manifold.sphereOrientation n).toFun x ↔
          c.orientation = (Manifold.Orientation.euclidean (n + 1)).toFun x.1) := by
  have hx : inner ℝ x.1 x.1 = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hle : Submodule.span ℝ (Set.range fun i => mvfderiv (𝓡 n)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
        EuclideanSpace ℝ (Fin (n + 1))) x (b i)) ≤ LinearMap.ker (innerₛₗ ℝ x.1) := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
      (range_mvfderiv_subtypeVal (n := n) x ▸ ⟨b i, rfl⟩ : _ ∈ (ℝ ∙ x.1)ᗮ)
  obtain ⟨c, hc0, hc⟩ := exists_basis_cons hd (b.linearIndependent.map' _
    (LinearMap.ker_eq_bot.2 (injective_mvfderiv_subtypeVal_sphere x))) (ν := x.1) fun hm =>
      one_ne_zero (hx.symm.trans (hle hm))
  exact ⟨c, hc0, hc, orientation_eq_sphereOrientation_iff x hd b c
    ((one_pos.trans_eq hx.symm).trans_eq (congrArg (inner ℝ x.1) hc0).symm) hc⟩

end Published2
