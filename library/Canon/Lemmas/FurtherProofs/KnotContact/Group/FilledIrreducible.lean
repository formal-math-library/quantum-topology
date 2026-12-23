/-
Filled subsets of irreducible 3-manifolds.
-/
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Manifold3.Irreducible

/-!
# Filled subsets of irreducible 3-manifolds

A subset of an irreducible 3-manifold is irreducible when every point outside it lies in a connected
set outside it whose closure is not compact.

## Main results

* `Manifold3.isIrreducible_of_filled`
-/

open Set Topology Metric

namespace Manifold3

/-- A filled subset of an irreducible 3-manifold is irreducible: the ball bounded by a sphere of
the subset contains no point outside it. -/
theorem isIrreducible_of_filled {M : Type*} [TopologicalSpace M] [T2Space M]
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source)
    (hirr : IsIrreducible M) {P : Set M}
    (hP : ∀ x ∉ P, ∃ C, IsPreconnected C ∧ x ∈ C ∧ C ⊆ Pᶜ ∧ ¬ IsCompact (closure C)) :
    IsIrreducible P := by
  intro c hc
  obtain ⟨f, hf, ho, hS⟩ := hirr (fun q => (c q : M))
    (isOpenEmbedding_of_continuous_of_injective rfl hM
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective))
  refine exists_ball_subtype_of_range_subset hf ho (by rw [hS, ← range_comp]; rfl) fun y hy => ?_
  by_contra hyP
  obtain ⟨C, hC, hyC, hCP, hCk⟩ := hP y hyP
  have hCS : Disjoint C (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) := by
    rw [hS, disjoint_left]
    rintro _ hz ⟨s, rfl⟩
    exact hCP hz (c (s, 0)).2
  rcases subset_image_or_disjoint_range hf ho hC hCS with h | h
  · have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have hk := isCompact_range hf.continuous
    exact hCk (hk.of_isClosed_subset isClosed_closure
      (closure_minimal (h.trans (image_subset_range _ _)) hk.isClosed))
  · exact disjoint_left.1 h hyC hy

end Manifold3
