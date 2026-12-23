import Canon.Lemmas.Manifold.StandardFraming.Smoothing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.Exists

/-!
# Positive frames

A closed connected oriented three-manifold has a smooth frame that is positive at every point.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_positive_frame`
-/

open scoped Manifold ContDiff Topology

open Set Module

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open FurtherProofs.DInvariant

/-- **Positive frames exist.** -/
theorem exists_positive_frame {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      ∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := SurgeryFrame.exists_coframe N
  obtain ⟨σ, hσ, hpos⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  let b : ∀ x : M, Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = σ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun i x => by simp [b]
  have he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => b x i) univ :=
    ⟨fun {x} _ => (b x).linearIndependent, fun {x} _ => (b x).span_eq.ge, fun i => by
      simp only [hb]
      exact (hσ _).contMDiffOn⟩
  refine ⟨_, he, fun x => ?_⟩
  rw [← hpos x, show he.toBasisAt (mem_univ x) = b x from Basis.eq_of_apply_eq fun i => by simp]
  rw [show (b x).reindex (finCongr finrank_euclideanSpace_fin.symm) =
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)).map (σ x) from
    Basis.eq_of_apply_eq fun i => by simp [b], Basis.orientation_map]
  exact congrArg _ (Basis.orientation_reindex _ _)

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
