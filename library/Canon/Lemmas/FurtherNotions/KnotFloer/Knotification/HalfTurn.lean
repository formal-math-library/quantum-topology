/-
Framed zero-spheres of three-manifolds after a half turn of both balls.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.SphereProdBall
import Canon.Manifold.Surgery

/-!
# Half turns of framed zero-spheres

A half turn of space reverses the first axis.  Both balls of a framed zero-sphere may be composed
with it: core and belt spheres stay.

## Main results

* `FurtherNotions.KnotFloer.exists_halfTurn`: a half turn.
* `FurtherNotions.KnotFloer.exists_embedding_halfTurn`: the framed zero-sphere after a half turn.
-/

open Set Metric Function
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

/-- The half turn of space about the third axis. -/
theorem exists_halfTurn : ∃ R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    0 < LinearMap.det (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∧
      ∀ w, R w 0 = -w 0 ∧ R w 1 = -w 1 ∧ R w 2 = w 2 ∧ R (R w) = w := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hv : v ≠ 0 := by simp [v]
  let R := (Submodule.span ℝ {v})ᗮ.reflection.trans (LinearIsometryEquiv.neg ℝ)
  have hR : ∀ w, R w = (2 * w 2) • v - w := fun w => by
    show -(Submodule.span ℝ {v})ᗮ.reflection w = _
    rw [Submodule.reflection_orthogonal_apply, neg_neg, Submodule.reflection_singleton_apply]
    simp [v, EuclideanSpace.inner_single_left, two_smul, two_mul, add_smul]
  refine ⟨R, ?_, fun w => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h1 : (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (-1 : ℝ) • ((Submodule.span ℝ {v})ᗮ.reflection.toLinearEquiv :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ext fun w => (neg_one_smul ℝ _).symm
    rw [h1, LinearMap.det_smul, Manifold.det_reflection_orthogonal_span_singleton v hv,
      finrank_euclideanSpace_fin]
    norm_num
  · simp [hR, v]
  · simp [hR, v]
  · simp [hR, v]; ring
  · ext i
    fin_cases i <;> simp [hR, v]
    ring

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {o : Manifold.Orientation (𝓡 3) M}

/-- Both balls of a framed zero-sphere composed with a half turn: the core and the belt spheres
stay. -/
theorem exists_embedding_halfTurn (S : Manifold.FramedSphere.Embedding o 0 3) :
    ∃ (S' : Manifold.FramedSphere.Embedding o 0 3)
      (ρ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ w, ρ (ρ w) = w ∧ (ρ w).1 0 = -w.1 0 ∧ (ρ w).1 1 = -w.1 1 ∧ (ρ w).1 2 = w.1 2) ∧
      (∀ u w, S'.toFun (u, w) = S.toFun (u, ρ w)) ∧ S'.core = S.core ∧
        ∀ (i : N → M) (B : Set N), S.IsBeltSphere i B → S'.IsBeltSphere i B := by
  obtain ⟨R, hdet, hR⟩ := exists_halfTurn
  have hmem : ∀ w : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, R w ∈ closedBall 0 1 := fun w => by
    rw [mem_closedBall_zero_iff, R.norm_map]
    exact mem_closedBall_zero_iff.1 w.2
  obtain ⟨F, hF, hFS, hFo⟩ := S.exists_extension'
  let S' : Manifold.FramedSphere.Embedding o 0 3 :=
    { toFun := fun p => S.toFun (p.1, ⟨R p.2, hmem p.2⟩)
      injective' := fun p q h => by
        have h1 := Prod.ext_iff.1 (S.injective' h)
        exact Prod.ext h1.1 (Subtype.ext (R.injective (Subtype.ext_iff.1 h1.2)))
      exists_extension' := by
        refine ⟨F ∘ Prod.map id R, hF.comp (contMDiff_id.prodMap
          R.toContinuousLinearEquiv.contDiff.contMDiff), fun p => hFS (p.1, ⟨R p.2, hmem p.2⟩),
          fun p => ?_⟩
        have hR' : MDifferentiable (𝓡 3) (𝓡 3) R :=
          R.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero
        exact Manifold.Orientation.PreservesAt.comp (f := Prod.map id R) (x := (p.1, p.2.1))
          (hFo (p.1, ⟨R p.2, hmem p.2⟩)) (Manifold.Orientation.PreservesAt.prodMap
            (Manifold.Orientation.preservesAt_id _ _)
            (Manifold.Orientation.euclidean_preserves_of_det_pos R.toContinuousLinearEquiv hdet _)
            mdifferentiableAt_id (hR' _)) (hF.mdifferentiableAt (by simp))
          (mdifferentiableAt_id.prodMap (hR' _)) }
  refine ⟨S', fun w => ⟨R w, hmem w⟩, fun w => ?_, fun u w => rfl,
    congrArg range (funext fun u => congrArg (fun x => S.toFun (u, x)) (Subtype.ext R.map_zero)),
    fun i B hB => ?_⟩
  · obtain ⟨e0, e1, e2, e3⟩ := hR w
    exact ⟨Subtype.ext e3, e0, e1, e2⟩
  · obtain ⟨g, hgi, hgs, hgd, rfl, hg⟩ := hB
    have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
    let ψ := (Diffeomorph.refl (𝓡 (0 + 1)) (EuclideanSpace ℝ (Fin (0 + 1))) ω).prodCongr
      (Manifold.sphereDiffeomorph (n := 2) R)
    have hψ (A : Set (EuclideanSpace ℝ (Fin (0 + 1)))) : MapsTo ψ (A ×ˢ univ) (A ×ˢ univ) :=
      fun _ hq => ⟨hq.1, mem_univ _⟩
    refine ⟨g ∘ ψ, hgi.comp ψ.injective.injOn (hψ _),
      hgs.comp (ψ.contMDiff.of_le (by simp)).contMDiffOn (hψ _), fun q hq => ?_, ?_,
      fun u v w θ hθ hw => ?_⟩
    · have h1 : MDifferentiableAt ((𝓡 (0 + 1)).prod (𝓡 2)) (𝓡 3) g (ψ q) :=
        (hgs.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds (hψ _ hq))).mdifferentiableAt
          (by simp)
      rw [mfderiv_comp q h1 (ψ.contMDiff.mdifferentiable (by simp) q)]
      exact (hgd _ (hψ _ hq)).comp
        ((ψ.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).bijective
    · rw [image_comp]
      refine congrArg (g '' ·) (Subset.antisymm (fun q hq => ?_) (hψ _).image_subset)
      exact ⟨ψ.symm q, ⟨hq.1, mem_univ _⟩, ψ.apply_symm_apply q⟩
    · exact hg u (Manifold.sphereDiffeomorph (n := 2) R v) ⟨R w, hmem w⟩ θ hθ (by simp [hw])

end FurtherNotions.KnotFloer
