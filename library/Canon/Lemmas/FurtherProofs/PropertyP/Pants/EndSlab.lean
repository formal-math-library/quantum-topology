/-
Parts of the ends of the product of pants and a double torus, with the rotations of the circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsTerm

/-!
# Slabs in the ends

Let a framed four-manifold have a product end with the same slices as the product of the plane
without two points and a double torus.  The part of one of the three ends between two times is
connected, and the rotations of the circles move it.

## Main definitions

* `FurtherProofs.PropertyP.endSlab j l a b`: the part of the end `l` between the times `a`, `b`.

## Main results

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.isPreconnected_endSlab`
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}

/-- The part of the end `l` between the times `a` and `b`. -/
def endSlab (j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) M) (l : Fin 3) (a b : ℝ) : Set M :=
  j '' (Ioo a b ×ˢ range (endInclusion α l))

variable {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) M} {l : Fin 3} {a b : ℝ}

omit [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem mem_range_endInclusion {y : (endRoots α).Cover} :
    y ∈ range (endInclusion α l) ↔ ((endRoots α).proj y).index = l := by
  rw [endInclusion, RootData.range_coverMap]
  refine ⟨?_, fun h => ⟨((endRoots α).proj y).2, Prod.ext h.symm rfl⟩⟩
  rintro ⟨z, hz⟩
  exact (congrArg EndSlices.index hz).symm

variable (hj : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u)) e τ Q j)
  (ha : 0 ≤ a)
include hj ha

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem isOpen_endSlab : IsOpen (endSlab j l a b) := by
  refine j.isOpen_image_of_subset_source (isOpen_Ioo.prod ?_) fun p hp =>
    hj.mem_source (ha.trans_lt hp.1.1)
  have h1 : range (endInclusion α l) = {y | ((endRoots α).proj y).index = l} :=
    Set.ext fun y => mem_range_endInclusion
  rw [h1]
  exact (isOpen_discrete {l}).preimage
    (EndSlices.continuous_index.comp (RootData.continuous_proj (a := endRoots α)))

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem smul_mem_endSlab (g : Fin 2 → ℤˣ) {x : M} (hx : x ∈ endSlab j l a b) :
    g • x ∈ endSlab j l a b := by
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
  exact ⟨(t, g • y), ⟨ht, mem_range_endInclusion.2 (mem_range_endInclusion (y := y).1 hy)⟩,
    hj.smul g t y (ha.trans_lt ht.1)⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem endMotion_mem_endSlab (s : ℝ) {x : M} (hx : x ∈ endSlab j l a b) :
    endMotion j (endTurn α) s x ∈ endSlab j l a b := by
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
  exact ⟨(t, endTurn α s y), ⟨ht, mem_range_endInclusion.2 (mem_range_endInclusion (y := y).1 hy)⟩,
    (hj.endMotion_apply (ha.trans_lt ht.1) s y).symm⟩

omit [IsManifold 𝓘(ℝ, ℂ) ∞ R] in
theorem endMotion_one_endSlab {x : M} (hx : x ∈ endSlab j l a b) :
    endMotion j (endTurn α) 1 x = (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ) • x := by
  obtain ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ := hx
  rw [hj.endMotion_apply (ha.trans_lt ht.1), endTurn_one, mem_range_endInclusion.1 hy]
  exact hj.smul _ t y (ha.trans_lt ht.1)

variable {up low : ℂ → R}

/-- **The slabs are connected.** -/
theorem IsFramedDoubleTorus.isPreconnected_endSlab (h : IsFramedDoubleTorus up low α n u) :
    IsPreconnected (endSlab j l a b) := by
  obtain ⟨d, d', p, q, hN, -⟩ := h.exists_isFramedNeck l
  have := hN.preconnectedSpace
  have h1 := (isFrameEmbedding_endInclusion (n := n) (u := u) α l).isLocalDiffeomorph.contMDiff
  exact (isPreconnected_Ioo.prod (isPreconnected_range h1.continuous)).image j
    (hj.contMDiffOn.continuousOn.mono fun p hp => hj.mem_source (ha.trans_lt hp.1.1))

end FurtherProofs.PropertyP
