/-
Closed bordisms of a manifold are closed bordisms of the manifolds diffeomorphic to it.
-/
import Canon.Bordism.Higher.ClosedManifold

/-!
# Closed bordisms along diffeomorphisms

Being the closed oriented manifold of a vertex of the bordisms depends on the manifold only up to
orientation-preserving diffeomorphism.

## Main results

* `HigherBord.PBordStrGamma.IsClosedOrientedManifold.of_preserves`.
-/

open CategoryTheory Opposite Bundle Module
open scoped Manifold ContDiff Simplicial

namespace HigherBord

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {M N : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [CompactSpace N]
  [BoundarylessManifold (𝓡∂ n) N]

/-- A vertex that is a closed oriented manifold `N` is the closed oriented manifold `M` when a
smooth orientation-preserving bijection takes `M` to `N`. -/
theorem PBordStrGamma.IsClosedOrientedManifold.of_preserves
    {p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
    {oN : Manifold.Orientation (𝓡∂ n) N}
    (hp : PBordStrGamma.IsClosedOrientedManifold pr φ p N oN)
    {oM : Manifold.Orientation (𝓡∂ n) M} {f : M → N}
    (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f) (hbij : Function.Bijective f)
    (ho : oM.Preserves oN f) :
    PBordStrGamma.IsClosedOrientedManifold pr φ p M oM := by
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, hbtw, hfr⟩ := hp
  have hcomp : ∀ m, mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ f) m =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (f m)).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) f m) := fun m =>
    mfderiv_comp m (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  refine ⟨hφ, r, j ∘ f, hj.comp hf, hinj.comp hbij.1, fun m => ?_, ?_, fun m => hbtw (f m),
    fun m => ?_⟩
  · obtain ⟨A, hA, -⟩ := ho m
    rw [hcomp]
    exact (hd (f m)).comp fun v w h => A.injective ((hA v).trans (h.trans (hA w).symm))
  · exact hrange.trans (hbij.2.range_comp
      (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))).symm
  · obtain ⟨A, hA, hor⟩ := ho m
    obtain ⟨b, q, hb, hbq⟩ := hfr (f m)
    have h : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) A (oM.toFun m) =
        oN.toFun (f m) := by
      refine Eq.trans ?_ hor
      change _ = _root_.Orientation.reindex ℝ _ (Equiv.refl (Fin _)) _
      rw [_root_.Orientation.reindex_refl]
      rfl
    refine ⟨b.map A.symm, q, ?_, fun i => ?_⟩
    · rw [Basis.orientation_map, hb, ← h, ← _root_.Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    · have e : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ f) m (b.map A.symm i) =
          mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (f m) (b i) := by
        rw [hcomp, Basis.map_apply]
        exact congrArg (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j (f m))
          ((hA _).symm.trans (A.apply_symm_apply _))
      rw [e]
      exact hbq i

end HigherBord
