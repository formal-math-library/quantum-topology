/-
Framed links beside the framed links of an open part of a manifold.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThreadRadical
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Links beside other framed links

Given framed links with coefficients are put beside the framed links of an open subset of a
manifold that misses them.

## Main results

* `FurtherNotions.PointAction.exists_besideMap`: this is linear on skeins and keeps the radical.
-/

open scoped Manifold ContDiff
open QuantumRep Set Skein TopologicalSpace

noncomputable section

namespace FurtherNotions.PointAction

/-- **Links beside other framed links.**  Framed links `L k` with the coefficients `w k` that miss
an open set `V` have an open neighbourhood of `V` for which putting them beside framed links is
linear on skeins and keeps the radical. -/
theorem exists_besideMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [SecondCountableTopology M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (A : ℂˣ)
    {σ : Type*} {s : Finset σ} (w : σ → ℂ) {L : σ → FramedLink I M} {V : Set M}
    (hL : ∀ k ∈ s, Disjoint (L k : Set M) V) :
    ∃ U : Opens M, V ⊆ U ∧ ∃ Φ : SkeinModule (o.restrictOpens U) ℂ A →ₗ[ℂ] SkeinModule o ℂ A,
      (∀ (J : FramedLink I U) (J' : FramedLink I M), Subtype.val '' (J : Set U) = J' →
        Φ (SkeinModule.mk (o.restrictOpens U) ℂ A J) =
          ∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J')) ∧
      ∀ y ∈ radical (o.restrictOpens U) A, Φ y ∈ radical o A := by
  let U : Opens M := ⟨(⋃ k ∈ s, (L k : Set M))ᶜ,
    (isClosed_biUnion_finset fun k _ => (L k).isCompact_coe.isClosed).isOpen_compl⟩
  have hUL : ∀ k ∈ s, Disjoint (range (Subtype.val : U → M)) (L k : Set M) := fun k hk => by
    rw [Subtype.range_coe]
    exact disjoint_compl_left.mono_right (subset_biUnion_of_mem (u := fun k => (L k : Set M)) hk)
  refine ⟨U, subset_compl_iff_disjoint_left.2 (disjoint_iUnion₂_left.2 hL),
    ∑ k ∈ s, w k • SkeinModule.unionRight (o.restrictOpens U) o ℂ A Subtype.val (L k),
    fun J J' h => ?_, fun y hy => ?_⟩
  · rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hd := (hUL k hk).mono_left (image_subset_range _ (J : Set U))
    rw [LinearMap.smul_apply, SkeinModule.unionRight_mk_of_coe_eq contMDiff_subtype_val
      Subtype.val_injective (o.restrictOpens_preserves U) (hUL k hk)
        (by rw [FramedLink.coe_union (h ▸ hd.symm), h, union_comm])]
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
      (unionRight_mem_radical contMDiff_subtype_val Subtype.val_injective
        (o.restrictOpens_preserves U) (hUL k hk) hy)

end FurtherNotions.PointAction
