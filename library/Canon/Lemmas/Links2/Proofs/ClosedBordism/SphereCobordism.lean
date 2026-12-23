/-
The sphere as a cobordism between empty manifolds.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Sphere
import Canon.Published2.ClosedBordism
import Canon.Published2.ClosedManifold.Sphere

/-!
# The sphere as a cobordism between empty manifolds

The proofs regard the unit sphere `Sⁿ⁺¹` as a cobordism `ClosedOrientedManifold.Cobordism.sphere n`
from the empty manifold to itself; it is charted over `ℝⁿ × [0, ∞)` and oriented by frames.  The
official bordism of a closed manifold is charted over the half-space, and oriented in charts.  The
identity map of the sphere is a diffeomorphism between the two that preserves orientation.

## Main results

* `Published2.Links.ClosedBordism.exists_diffeomorph_sphere`: this diffeomorphism.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ClosedBordism

open ClosedOrientedManifold.Cobordism Published2.ClosedBordism

/-- An orientation by frames, moved along an equality of dimensions, orients each tangent space as
before, up to the numbering of the frames. -/
theorem cast_toFun {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {k m : ℕ} (h : k = m) (o : TangentOrientation I M k) (x : M) :
    (cast (congrArg (TangentOrientation I M) h) o).toFun x =
      Orientation.reindex ℝ (TangentSpace I x) (finCongr h) (o.toFun x) := by
  subst h
  exact (DFunLike.congr_fun (Orientation.reindex_refl ℝ (TangentSpace I x)) (o.toFun x)).symm

/-- The unit sphere `Sⁿ⁺¹` as a cobordism between empty manifolds is the official bordism of this
closed manifold: the identity map of the sphere is a diffeomorphism that preserves orientation.
Here `o` is the orientation of the cobordism, given in charts, and the two ends are empty. -/
theorem exists_diffeomorph_sphere (n : ℕ) :
    ∃ (o : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) (sphere n).W)
      (φ : (sphere n).W ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯
        (toBordism (ClosedManifold.sphere (n + 1))).carrier),
      (∀ x, (sphere n).orientation.toFun x =
        Orientation.reindex ℝ _ (finCongr (finrank_modelProd n)) (o.toFun x)) ∧
      o.Preserves (toBordism (ClosedManifold.sphere (n + 1))).orientation φ ∧
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1,
        φ (Manifold.OverProdHalf.equiv n (Metric.sphere _ _) x) =
          Manifold.OverHalfSpace.diffeomorph (n + 1) (Metric.sphere _ _) ∞ x := by
  let o : Manifold.Orientation ((𝓡 n).prod (𝓡∂ 1)) (SphereOver n) :=
    Manifold.ModelChange.orientation (Manifold.contMDiffOn_euclideanProdHalf n 1)
      (Manifold.contMDiffOn_euclideanProdHalf_symm n 1) (Manifold.sphereOrientation (n + 1))
  let φ : SphereOver n ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 1), 𝓡∂ (n + 1)⟯ Manifold.OverHalfSpace (n + 1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
    (Manifold.ModelChange.diffeomorph (𝓡 (n + 1)) ((𝓡 n).prod (𝓡∂ 1))
      (Manifold.contMDiffOn_euclideanProdHalf n ∞) (Manifold.contMDiffOn_euclideanProdHalf_symm n ∞)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) _).symm.trans
      (Manifold.OverHalfSpace.diffeomorph (n + 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) ∞)
  have hφ : o.Preserves (Manifold.OverHalfSpace.orientation (n + 1)
      (Manifold.sphereOrientation (n + 1))) φ :=
    (Manifold.ModelChange.preserves_comp_equiv_symm_iff _ _
      ((Manifold.OverHalfSpace.diffeomorph (n + 1) _ ∞).mdifferentiable (by simp))).2
      (Manifold.ModelChange.preserves_equiv _ _ (Manifold.sphereOrientation (n + 1)))
  exact ⟨o, φ, fun x => cast_toFun (finrank_modelProd n) _ x, hφ, fun x => rfl⟩

end Published2.Links.ClosedBordism
