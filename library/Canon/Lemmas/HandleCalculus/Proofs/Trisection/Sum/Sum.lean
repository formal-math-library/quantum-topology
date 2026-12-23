/-
Sums of trisections are trisections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.ImageTrisection
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Faces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Pieces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.SumData

/-!
# Sums of trisections are trisections

A sum with a trisection of the four-sphere is carried to one along adapted charts, whose pieces
and faces are the models of the added parameters.  So a stabilisation of a trisection is a
trisection of one genus more, one parameter being raised by one.

## Main results

* `HandleCalculus.IsSumData.isTrisection`: the sum is a trisection.
* `HandleCalculus.IsStabilisation.exists_isTrisection`: stabilisations are trisections.
-/

open Set Function Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The pieces of a sum cover it when those of the two summands do. -/
theorem IsSumData.iUnion_eq {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]
    {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N} {T T' : Fin 3 → Set M}
    {T₀ : Fin 3 → Set N} {φ : EuclideanSpace ℝ (Fin 4) → M} {ψ : EuclideanSpace ℝ (Fin 4) → N}
    {j : M → M} {j₀ : N → M} (hd : IsSumData o oN T T₀ T' φ ψ j j₀) (hT : ⋃ c, T c = univ)
    (h0 : ⋃ c, T₀ c = univ) : ⋃ c, T' c = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
  rcases hd.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (hT.symm.subset (mem_univ x))
    exact ⟨c, (hd.apply_mem_iff hx c).2 hc⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (h0.symm.subset (mem_univ y))
    exact ⟨c, (hd.apply₀_mem_iff hy c).2 hc⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {g g₀ : ℕ} {k k₀ : Fin 3 → ℕ}
  {T T' : Fin 3 → Set M} {T₀ : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)}
  {φ : EuclideanSpace ℝ (Fin 4) → M}
  {ψ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
  {j : M → M} {j₀ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → M}

/-- **A sum with a trisection of the four-sphere is a trisection**, the genera and the parameters
being added. -/
theorem IsSumData.isTrisection (hd : IsSumData o (Manifold.sphereOrientation 4) T T₀ T' φ ψ j j₀)
    (hT : IsTrisection g k T) (h0 : IsTrisection g₀ k₀ T₀) :
    IsTrisection (g + g₀) (k + k₀) T' := by
  obtain ⟨φ', ψ', j', j₀', T'', F, hφ, hψ, hd', hF⟩ := hd.exists_adapted hT h0
  rw [show T' = fun c => F '' T'' c from funext fun c => (hF c).symm]
  refine IsTrisection.image ⟨hd'.iUnion_eq hT.iUnion_eq h0.iUnion_eq, fun c => ?_, fun c => ?_⟩ F
  · obtain ⟨f, hf⟩ := hd'.exists_isPieceMap hφ hψ c
    exact ⟨f, hf.continuousOn, hf.injOn, hf.image_eq, hf.isLocalDiffeomorphOn, hf.corner⟩
  · obtain ⟨h, U, hh⟩ := hd'.exists_isFaceMap hφ hψ c
    exact ⟨h, U, hh.isOpen, hh.subset, hh.contMDiffOn, hh.injective_mfderiv, hh.injOn, hh.image_eq,
      hh.image_frontier⟩

/-- **A stabilisation of a trisection is a trisection** of one genus more. -/
theorem IsStabilisation.exists_isTrisection (h : IsStabilisation o T T')
    (hT : IsTrisection g k T) : ∃ i, IsTrisection (g + 1) (k + Pi.single i 1) T' := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h0, hd⟩ := isStabilisation_iff.1 h
  exact ⟨i, hd.isTrisection hT h0⟩

end HandleCalculus

end
