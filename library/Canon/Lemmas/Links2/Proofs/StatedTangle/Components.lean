/-
The components of a tangle are the connected components of its bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Topology.FiniteComponents
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Cuts

/-!
# Components of tangles

The components of a tangle given by framed curves are its loops and its arcs.  They correspond to
the connected components of the set of points of the bands along the curves.

## Main results

* `Published2.Links.StatedTangle.exists_bandEquiv`: the bands of a tangle are its connected
  components.
* `Published2.Links.StatedTangle.IsBandsOf.exists_compEquiv`: the curves of a tangle correspond to
  the connected components of the bands along them.
-/

open Set Function Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The bands of a tangle** are the connected components of its set of points. -/
theorem exists_bandEquiv [T2Space F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    {B : Set (F × ℝ)} (hB : B = bandSystemSet c a) :
    ∃ e : Fin n ⊕ Fin m ≃ ConnectedComponents B, ∀ k, ∀ x : B,
      x.1 ∈ Sum.elim (band c) (fun j => a j '' bandRect) k → e k = ConnectedComponents.mk x := by
  have hrect : IsConnected bandRect :=
    (isConnected_Icc zero_le_one).prod (isConnected_Icc (by simp))
  have hca : ∀ i j, Disjoint (band c i) (a j '' bandRect) := fun i j =>
    h.1.2.2.2.2.2.mono (bandSet_eq_iUnion c ▸ subset_iUnion _ i)
      (subset_iUnion (fun j => a j '' bandRect) j)
  refine FinitePieces.exists_equiv_connectedComponents ?_ ?_ ?_ ?_
  · rintro (i | j)
    exacts [h.1.1.isConnected_band i, hrect.image _ (h.1.continuousOn_arc j)]
  · rintro (i | j)
    exacts [(h.1.1.isCompact_band i).isClosed, ((isCompact_Icc.prod
      isCompact_Icc).image_of_continuousOn (h.1.continuousOn_arc j)).isClosed]
  · rintro (i | j) (i' | j') hne
    · exact h.1.1.pairwise_disjoint_band fun e => hne (congrArg _ e)
    · exact hca i j'
    · exact (hca i' j).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp₁, rfl⟩ ⟨q, hq, e⟩
      exact hne (congrArg _ (h.1.2.2.2.1 j' j q hq p hp₁ e).1.symm)
  · rw [hB, iUnion_sum, bandSystemSet, bandSet_eq_iUnion]
    rfl

/-- **The components of a tangle** given by framed curves, its loops and its arcs, are the connected
components of the set of points of the bands along the curves. -/
theorem IsBandsOf.exists_compEquiv [T2Space F] (h : IsBandsOf α T) :
    ∃ e : α.Comp ≃ ConnectedComponents T.1.1,
      (∀ i t, ∃ hx, e (.inl i) = ConnectedComponents.mk ⟨(α.loop i t).proj, hx⟩) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ hx,
        e (.inr j) = ConnectedComponents.mk ⟨(α.arc j t).proj, hx⟩ := by
  obtain ⟨c, a, hp, hT, hl, ha⟩ := h
  have hB : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  obtain ⟨e, he⟩ := exists_bandEquiv hp hB
  refine ⟨e, fun i t => ?_, fun j t ht => ?_⟩
  · have hx : (α.loop i t).proj ∈ band c i := (hl i t).1 ▸ ⟨(t, 0), by simp, rfl⟩
    exact ⟨hB ▸ .inl (bandSet_eq_iUnion c ▸ mem_iUnion_of_mem i hx), he (.inl i) _ hx⟩
  · have hx : (α.arc j t).proj ∈ a j '' bandRect := (ha j t ht).1 ▸ ⟨(t, 0), ⟨ht, by simp⟩, rfl⟩
    exact ⟨hB ▸ .inr (mem_iUnion_of_mem j hx), he (.inr j) _ hx⟩

end Published2.Links.StatedTangle
