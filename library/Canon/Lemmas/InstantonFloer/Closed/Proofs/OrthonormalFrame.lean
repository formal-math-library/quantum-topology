/-
Every Riemannian metric on a closed oriented three-manifold has a positive orthonormal frame.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.Riemannian.OrthonormalLocalFrame

/-!
# Orthonormal frames of closed three-manifolds

By Stiefel's theorem the tangent bundle of a closed oriented three-manifold is trivial.  So every
Riemannian metric has a positive orthonormal frame, an `InstantonFloer.Closed.OrientedFrame`.

## Main results

* `InstantonFloer.Closed.exists_orientedFrame_inner_eq`: the statement above.
-/

open Bundle InnerProductSpace Manifold Set
open scoped ContDiff Manifold

namespace InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Stiefel's theorem**: every Riemannian metric `g` on a closed connected oriented three-manifold
has a positive orthonormal frame. -/
theorem exists_orientedFrame_inner_eq (o : Manifold.Orientation (𝓡 3) M)
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡 3) : M → Type _)) :
    ∃ e : OrientedFrame o, ∀ x i j,
      g.inner x (e.toFun i x) (e.toFun j x) = if i = j then 1 else 0 := by
  obtain ⟨e, he, ho⟩ := FloerAnalysis.SpinPairing.exists_positive_frame o
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  obtain ⟨hf, hfo⟩ := he.gramSchmidtNormed
  refine ⟨⟨_, hf, fun x => ?_⟩, fun x i j => ?_⟩
  · obtain ⟨b, hb, hbe⟩ := exists_basis_lineMap_gramSchmidtNormed (he.toBasisAt (mem_univ x))
      zero_le_one le_rfl
    have h : hf.toBasisAt (mem_univ x) = b := Module.Basis.eq_of_apply_eq fun i => by
      rw [hf.toBasisAt_coe, hbe i, sub_self, zero_smul, zero_add, one_smul,
        show ⇑(he.toBasisAt (mem_univ x)) = fun j => e j x from funext (he.toBasisAt_coe _)]
    rw [h, ← ho x, Module.Basis.orientation_reindex, Module.Basis.orientation_reindex, hb]
  · exact orthonormal_iff_ite.1 (hfo x (mem_univ x)) i j

end InstantonFloer.Closed
