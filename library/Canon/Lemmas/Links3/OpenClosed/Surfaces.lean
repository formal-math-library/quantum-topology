/-
Some open-closed cobordisms between sequences.
-/
import Canon.Bordism.OpenClosed.WordCategory
import Canon.Bordism.OpenClosed.Generators
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.OpenClosedBordism.MergeFreeArcs
import Canon.Lemmas.OpenClosedBordism.TensorLaws
import Canon.Lemmas.OpenClosedTFT.Marked.DatumCylinder
import Canon.Lemmas.OpenClosedTFT.Marked.GeneratorData
import Canon.Lemmas.Surface.CircleCap
import Canon.Lemmas.Surface.PlanarType
import Canon.Surface.BorderedGenus
import Mathlib.Topology.Separation.Connected

/-!
# Some open-closed cobordisms

* The strip, the cylinder over an interval, is a disc; its free boundary has two components.
* The annulus with one black boundary circle has a free circle.
* The merging strip joins two intervals to one.
-/

open Set CompactOrientedCurve OpenClosedBordism OpenClosedTFT.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace Published3.OpenClosed

/-- Homeomorphic surfaces have the same genus. -/
theorem borderedGenus_congr {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : Surface.borderedGenus M = Surface.borderedGenus N := by
  have hset : {g | ∃ k, Surface.IsOfType M g k 0} = {g | ∃ k, Surface.IsOfType N g k 0} := by
    ext g
    exact ⟨fun ⟨k, h⟩ => ⟨k, h.of_homeomorph e⟩, fun ⟨k, h⟩ => ⟨k, h.of_homeomorph e.symm⟩⟩
  rw [Surface.borderedGenus, Surface.borderedGenus, hset]

/-- The strip: the cylinder over an interval. -/
abbrev strip : OpenClosedBordism OpenClosedWord.interval.toCurve OpenClosedWord.interval.toCurve :=
  OpenClosedBordism.cylinder OpenClosedWord.interval.toCurve

/-- The strip is a disc. -/
theorem isOfType_strip : Surface.IsOfType strip.carrier 0 1 0 := by
  have e : strip.carrier ≃ₜ Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 :=
    (Homeomorph.refl (Icc (0 : ℝ) 1)).prodCongr
      (Homeomorph.sumEmpty (X := Icc (0 : ℝ) 1) (Y := Empty))
  have hK : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (convex_Icc _ _).prod (convex_Icc _ _)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
      (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ)
  have hK' : Convex ℝ (L ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := hK.affine_preimage
    L.toLinearEquiv.toLinearMap.toAffineMap
  refine (Surface.isOfType_of_convex hK' ?_ ?_).of_homeomorph ?_
  · exact L.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  · refine ⟨L.symm (1 / 2, 1 / 2), ?_⟩
    have h : L.toHomeomorph ⁻¹' interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      interior (L ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := L.toHomeomorph.preimage_interior _
    rw [← h, interior_prod_eq, interior_Icc]
    show L (L.symm (1 / 2, 1 / 2)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    rw [L.apply_symm_apply]
    norm_num
  · exact ((L.toHomeomorph.sets rfl).trans (Homeomorph.Set.prod _ _)).trans e.symm

/-- The point with parameter `t` of the one-manifold of the sequence `(1)`. -/
def pt (t : Icc (0 : ℝ) 1) : OpenClosedWord.interval.toCurve.carrier := Sum.inl t

/-- The boundary points of an interval are its two ends. -/
theorem boundary_interval :
    (𝓡∂ 1).boundary OpenClosedWord.interval.toCurve.carrier = {pt 0, pt 1} := by
  have h : (𝓡∂ 1).boundary (interval.carrier ⊕ empty.carrier) = _ :=
    ModelWithCorners.boundary_disjointUnion
  have h0 : (𝓡∂ 1).boundary empty.carrier = ∅ := eq_empty_of_isEmpty _
  rw [h0, image_empty, union_empty] at h
  refine h.trans ?_
  have h1 : (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) = {0, 1} := boundary_Icc
  exact (congrArg (image pt) h1).trans (image_pair _ _ _)

/-- The components of the free boundary of the strip are the segments over the ends of the interval.
-/
theorem connectedComponentIn_strip {t : Icc (0 : ℝ) 1} {x : OpenClosedWord.interval.toCurve.carrier}
    (hx : x ∈ (𝓡∂ 1).boundary OpenClosedWord.interval.toCurve.carrier) :
    connectedComponentIn strip.freeBoundary (t, x) = range fun s : Icc (0 : ℝ) 1 => (s, x) := by
  have hsub : (range fun s : Icc (0 : ℝ) 1 => ((s, x) : strip.carrier)) ⊆ strip.freeBoundary := by
    rintro _ ⟨s, rfl⟩
    rw [cylinder_freeBoundary]
    exact ⟨trivial, hx⟩
  refine Subset.antisymm ?_ ((isPreconnected_range (by fun_prop)).subset_connectedComponentIn
    ⟨t, rfl⟩ hsub)
  intro q hq
  have h1 : IsPreconnected (Prod.snd '' connectedComponentIn strip.freeBoundary (t, x)) :=
    isPreconnected_connectedComponentIn.image _ continuous_snd.continuousOn
  have h2 : (Prod.snd '' connectedComponentIn strip.freeBoundary (t, x)).Finite := by
    have h0 : ((𝓡∂ 1).boundary OpenClosedWord.interval.toCurve.carrier).Finite := by
      rw [boundary_interval]
      exact (finite_singleton _).insert _
    refine h0.subset ?_
    rintro _ ⟨r, hr, rfl⟩
    have := connectedComponentIn_subset _ _ hr
    rw [cylinder_freeBoundary] at this
    exact this.2
  have h3 : (Prod.snd '' connectedComponentIn strip.freeBoundary (t, x)).Subsingleton := by
    by_contra h
    exact IsPreconnected.infinite_of_nontrivial h1 (not_subsingleton_iff.1 h) h2
  have h4 : q.2 = x := h3 ⟨q, hq, rfl⟩ ⟨(t, x), mem_connectedComponentIn (hsub ⟨t, rfl⟩), rfl⟩
  exact ⟨q.1, Prod.ext rfl h4.symm⟩

/-- A circle has no boundary points. -/
theorem boundary_circle : (𝓡∂ 1).boundary OpenClosedWord.circle.toCurve.carrier = ∅ := by
  have h : (𝓡∂ 1).boundary (circle.carrier ⊕ empty.carrier) = _ :=
    ModelWithCorners.boundary_disjointUnion
  have h0 : (𝓡∂ 1).boundary empty.carrier = ∅ := eq_empty_of_isEmpty _
  have h1 : (𝓡∂ 1).boundary (Manifold.OverHalfSpace 1 Circle) = ∅ :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  exact h.trans (by rw [h0, image_empty, union_empty]; exact (congrArg _ h1).trans (image_empty _))

/-- The cylinder over a circle. -/
abbrev tube : OpenClosedBordism OpenClosedWord.circle.toCurve OpenClosedWord.circle.toCurve :=
  OpenClosedBordism.cylinder OpenClosedWord.circle.toCurve

/-- The annulus from a circle to nothing whose second boundary circle is free. -/
def windowedCap : OpenClosedBordism OpenClosedWord.circle.toCurve empty where
  carrier := tube.carrier
  orientation := tube.orientation
  inEnd := tube.inEnd
  outEnd := isEmptyElim
  exists_collars :=
    ⟨tube.inCollar, fun p => isEmptyElim p.2,
      ⟨tube.isLocalDiffeomorph_inCollar, tube.injective_inCollar, tube.preserves_inCollar,
        tube.inCollar_zero⟩,
      ⟨fun p => isEmptyElim p.2, fun p => isEmptyElim p.2, fun p => isEmptyElim p.2,
        fun y => isEmptyElim y⟩,
      disjoint_left.2 fun _ _ ⟨p, _⟩ => isEmptyElim p.2⟩
  corner_mem w hw := by
    obtain ⟨x, hx, -⟩ | ⟨x, hx, -⟩ := tube.corner_mem w hw <;>
    · rw [boundary_circle] at hx
      exact hx.elim

/-- The free boundary of the annulus is its second circle. -/
theorem freeBoundary_windowedCap :
    windowedCap.freeBoundary = range fun x => ((1 : Icc (0 : ℝ) 1), x) := by
  ext ⟨t, x⟩
  have hb : (t, x) ∈ Manifold.quarterPlane.boundary windowedCap.carrier ↔ t = 0 ∨ t = 1 := by
    show (t, x) ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary
      (Icc (0 : ℝ) 1 × OpenClosedWord.circle.toCurve.carrier) ↔ _
    rw [ModelWithCorners.boundary_prod, boundary_Icc, boundary_circle]
    exact ⟨fun h => h.elim (fun h => h.2.elim) fun h => h.1, fun h => Or.inr ⟨h, trivial⟩⟩
  have hin : ∀ y, windowedCap.inEnd y = ((0 : Icc (0 : ℝ) 1), y) := fun y => cylinder_inEnd y
  refine (and_congr hb Iff.rfl).trans ⟨fun ⟨h, hn⟩ => ?_, ?_⟩
  · rcases h with rfl | rfl
    · refine (hn (Or.inl ⟨x, ?_, hin x⟩)).elim
      rw [← ModelWithCorners.compl_boundary, boundary_circle]
      exact notMem_empty x
    · exact ⟨x, rfl⟩
  · rintro ⟨y, hy⟩
    have ht : t = 1 := (congrArg Prod.fst hy).symm
    refine ⟨Or.inr ht, ?_⟩
    rintro (⟨z, -, hz⟩ | ⟨z, -, -⟩)
    · have h0 : (0 : Icc (0 : ℝ) 1) = t := congrArg Prod.fst ((hin z).symm.trans hz)
      exact zero_ne_one (h0.trans ht)
    · exact isEmptyElim z

/-- The annulus has genus zero and two boundary circles. -/
theorem isOfType_windowedCap : Surface.IsOfType windowedCap.carrier 0 2 0 :=
  Surface.isOfType_cylinder.of_homeomorph <|
    (Homeomorph.prodComm Circle unitInterval).trans <| (Homeomorph.refl unitInterval).prodCongr <|
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ⊤).toHomeomorph.trans
        (Homeomorph.sumEmpty (X := Manifold.OverHalfSpace 1 Circle) (Y := Empty)).symm

/-- The one-manifold of `(1, 1)` is the disjoint union of two intervals. -/
def twoIntervals : (OpenClosedWord.toCurve ⟨[1, 1]⟩).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
    (interval.sum interval).carrier :=
  sumCongr (X := interval) (X' := interval.sum empty) (Diffeomorph.refl _ _ _) (sumEmpty interval)

/-- The merging strip, from `(1, 1)` to `(1)`. -/
def mergeWord :
    OpenClosedBordism (OpenClosedWord.toCurve ⟨[1, 1]⟩) OpenClosedWord.interval.toCurve :=
  (merge.relabelIn twoIntervals (preserves_sumCongr (X := interval) (X' := interval.sum empty)
    (Manifold.Orientation.preserves_diffeomorph_refl _) (preserves_sumEmpty interval))).relabelOut
      (sumEmpty interval).symm (preserves_sumEmpty interval).diffeomorph_symm

/-- The free boundary of the merging strip does not depend on the names of the intervals. -/
theorem freeBoundary_mergeWord : mergeWord.freeBoundary = merge.freeBoundary := by
  have hin : mergeWord.inEnd '' (𝓡∂ 1).interior (OpenClosedWord.toCurve ⟨[1, 1]⟩).carrier =
      merge.inEnd '' (𝓡∂ 1).interior (interval.sum interval).carrier := by
    rw [← twoIntervals.image_interior (by simp), image_image]
    rfl
  have hout : mergeWord.outEnd '' (𝓡∂ 1).interior OpenClosedWord.interval.toCurve.carrier =
      merge.outEnd '' (𝓡∂ 1).interior interval.carrier := by
    rw [← (sumEmpty interval).image_interior (by simp), image_image]
    rfl
  exact congrArg (Manifold.quarterPlane.boundary merge.carrier \ ·) (congrArg₂ (· ∪ ·) hin hout)

/-- Two points of the merging strip are joined by an arc of its free boundary when, in the plane,
the segment between them lies on its boundary and avoids the three intervals of the black boundary.
-/
theorem mem_connectedComponentIn_mergeWord {ι : merge.carrier → ℂ} (hι : IsStandardMerge merge ι)
    {a b : merge.carrier} (v : ℂ)
    (hseg : segment ℝ (ι a) (ι b) ⊆ range ι)
    (hv : ∀ z ∈ segment ℝ (ι a) (ι b), ∀ t ∈ Ioo (0 : ℝ) 1, z + t • v ∉ range ι)
    (h1 : ∀ t ∈ Ioo (0 : ℝ) 1, (t + (1 + t) * Complex.I : ℂ) ∉ segment ℝ (ι a) (ι b))
    (h2 : ∀ t ∈ Ioo (0 : ℝ) 1, (2 + t + (2 - t) * Complex.I : ℂ) ∉ segment ℝ (ι a) (ι b))
    (h3 : ∀ t ∈ Ioo (0 : ℝ) 1, (1 + t : ℂ) ∉ segment ℝ (ι a) (ι b)) :
    b ∈ connectedComponentIn mergeWord.freeBoundary a := by
  have hs := hι.1.isSmoothDomain
  have hemb : Topology.IsEmbedding ι :=
    (hs.contMDiff.continuous.isClosedEmbedding hs.injective).isEmbedding
  have hS : IsPreconnected (ι ⁻¹' segment ℝ (ι a) (ι b)) := hemb.isInducing.isPreconnected_image.1
    ((image_preimage_eq_of_subset hseg).symm ▸ (convex_segment _ _).isPreconnected)
  have hval : ∀ x ∈ (𝓡∂ 1).interior interval.carrier, intervalVal x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    obtain ⟨h0, h1⟩ := (mem_interior_interval_iff x).1 hx
    have hx : intervalVal x ∈ Icc (0 : ℝ) 1 := Subtype.property (p := fun t => t ∈ Icc (0 : ℝ) 1) x
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
  have hsub : ι ⁻¹' segment ℝ (ι a) (ι b) ⊆ mergeWord.freeBoundary := by
    refine fun w hw => ⟨(mem_boundary_iff_notMem_interior_range hs hι.1.2 w).2
      (OpenClosedWord.notMem_interior_of_forall (hv _ hw)), ?_⟩
    rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rcases y with y | y | y
      · exact h1 _ (hval y (ModelWithCorners.isInteriorPoint_disjointUnion_left hy rfl))
          (mem_of_eq_of_mem (hι.2.2.1 y).symm hw)
      · exact h2 _ (hval y (ModelWithCorners.isInteriorPoint_disjointUnion_left
          (ModelWithCorners.isInteriorPoint_disjointUnion_right hy rfl) rfl))
          (mem_of_eq_of_mem (hι.2.2.2.1 y).symm hw)
      · exact Empty.elim y
    · rcases y with y | y
      · exact h3 _ (hval y (ModelWithCorners.isInteriorPoint_disjointUnion_left hy rfl))
          (mem_of_eq_of_mem (hι.2.2.2.2 y).symm hw)
      · exact Empty.elim y
  exact hS.subset_connectedComponentIn (left_mem_segment ℝ _ _) hsub (right_mem_segment ℝ _ _)

end Published3.OpenClosed
