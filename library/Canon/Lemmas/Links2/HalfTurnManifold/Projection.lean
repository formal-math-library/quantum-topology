import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Warped
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.HalfTurnManifold

/-!
# The universal covering projection of the half-turn manifold

## Main results

All in the namespace `Published2.HalfTurnManifold`.

* `isLocalDiffeomorph_proj`: the projection is a local diffeomorphism.
* `exists_isometry`: two points of a fibre are exchanged by an isometry of `ℝ³`.
* `existsUnique_metric`: the Euclidean metric of `ℝ³` descends.
* `existsUnique_orientation`: the orientation of `ℝ³` descends.
-/

open Bundle Manifold
open scoped Manifold ContDiff

namespace Published2.HalfTurnManifold

/-- The half-turn manifold is a manifold of every class of differentiability. -/
instance (n : WithTop ℕ∞) : IsManifold (𝓡 3) n Space :=
  MulAction.isManifold_orbitRelQuotient (contMDiff_smul n)

/-- The universal covering projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) n proj :=
  fun x => (FlatTorus.isLocalDiffeomorph_proj n x).comp (𝓡 3) Space
    (MulAction.isLocalDiffeomorph_quotientMk (contMDiff_smul n) (FlatTorus.proj x))

/-- Every point of the half-turn manifold is the image of a point of `ℝ³`. -/
theorem proj_surjective : Function.Surjective proj :=
  Quotient.mk_surjective.comp FlatTorus.proj_surjective

/-- Two points of `ℝ³` with the same image are exchanged by an isometry of `ℝ³` that commutes with
the projection and whose linear part has positive determinant. -/
theorem exists_isometry {x y : EuclideanSpace ℝ (Fin 3)} (h : proj x = proj y) :
    ∃ A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3), A x = y ∧
      (∀ z, proj (A z) = proj z) ∧ 0 < LinearMap.det
        (A.linearIsometryEquiv.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) := by
  obtain ⟨g, hg⟩ := Quotient.exact h.symm
  obtain ⟨S, hd, hS⟩ : ∃ S : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < LinearMap.det
        (S.linearIsometryEquiv.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) ∧
      ∀ x, g • FlatTorus.proj x = FlatTorus.proj (S x) := by
    obtain rfl | hi := eq_one_or_eq_involution g
    · refine ⟨1, ?_, fun x => rfl⟩
      change 0 < LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)
      simp
    · obtain ⟨S, hd, hS⟩ := exists_screw
      exact ⟨S, hd, fun x => (congrArg (· (FlatTorus.proj x)) hi).trans (hS x)⟩
  refine ⟨S.trans (.constVAdd ℝ _ (y - S x)), sub_add_cancel y (S x), fun z => ?_, hd⟩
  refine (congrArg (Quotient.mk _) ?_).trans (Quotient.sound ⟨g, hS z⟩)
  exact (congrArg FlatTorus.proj (add_comm _ _)).trans
    (FlatTorus.exists_translation ((hS x).symm.trans hg) (S z))

/-- An isometry of `ℝ³` is differentiable. -/
private theorem mdifferentiable_isometry
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MDifferentiable (𝓡 3) (𝓡 3) A :=
  A.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.mdifferentiable one_ne_zero

/-- The differential of an isometry of `ℝ³` is its linear part. -/
private theorem mfderiv_isometry
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡 3) A x = (A.linearIsometryEquiv.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  have h : ⇑A = fun x => A.linearIsometryEquiv x + A 0 := funext fun x => by
    simpa using A.map_vadd 0 x
  rw [mfderiv_eq_fderiv, h]
  exact (A.linearIsometryEquiv.toContinuousLinearEquiv.hasFDerivAt.add_const (A 0)).fderiv

/-- There is exactly one orientation of the half-turn manifold for which the projection from `ℝ³`
preserves orientations. -/
theorem existsUnique_orientation :
    ∃! o : Orientation (𝓡 3) Space, (Orientation.euclidean 3).Preserves o proj :=
  (Orientation.euclidean 3).existsUnique_preserves_of_isLocalDiffeomorph le_rfl
    (isLocalDiffeomorph_proj 1) proj_surjective fun x y h => by
      obtain ⟨A, rfl, hA, hd⟩ := exists_isometry h
      exact ⟨A, rfl, .of_forall hA, mdifferentiable_isometry A x,
        Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (mfderiv_isometry A x) hd⟩

/-- There is exactly one Riemannian metric on the half-turn manifold for which the projection from
`ℝ³` is a local isometry. -/
theorem existsUnique_metric :
    ∃! g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun q : Space => TangentSpace (𝓡 3) q), ∀ x v w : EuclideanSpace ℝ (Fin 3),
        g.inner (proj x) (mfderiv (𝓡 3) (𝓡 3) proj x v) (mfderiv (𝓡 3) (𝓡 3) proj x w) =
          inner ℝ v w := by
  have hL := isLocalDiffeomorph_proj ∞
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨g, hg⟩ := Riemannian.exists_metric_of_surjective
    (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 3))) hL proj_surjective fun a b h => by
      obtain ⟨A, rfl, hA, -⟩ := exists_isometry h
      have hd (v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) proj a v =
          mfderiv (𝓡 3) (𝓡 3) proj (A a) (A.linearIsometryEquiv v) := by
        have h1 := mfderiv_comp a (hL.mdifferentiable hn (A a)) (mdifferentiable_isometry A a)
        rw [show proj ∘ A = proj from funext hA, mfderiv_isometry] at h1
        exact congrArg (· v) h1
      intro v w v' w' hv hw
      have hi := (hL.mfderivToContinuousLinearEquiv hn (A a)).injective
      rw [hi (hv.symm.trans (hd v)), hi (hw.symm.trans (hd w))]
      exact (A.linearIsometryEquiv.inner_map_map v w).symm
  refine ⟨g, hg, fun g' hg' => Riemannian.ContMDiffRiemannianMetric.ext_inner fun q v w => ?_⟩
  obtain ⟨x, rfl⟩ := proj_surjective q
  obtain ⟨v, rfl⟩ := (hL.mfderivToContinuousLinearEquiv hn x).surjective v
  obtain ⟨w, rfl⟩ := (hL.mfderivToContinuousLinearEquiv hn x).surjective w
  exact (hg' x v w).trans (hg x v w).symm

end Published2.HalfTurnManifold
