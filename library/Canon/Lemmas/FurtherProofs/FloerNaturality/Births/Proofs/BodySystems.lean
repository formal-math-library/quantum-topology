/-
Systems of circles of a handlebody with one more handle.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Bodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CircleSystems

/-!
# Systems of circles and handles

A system of circles of a handlebody on the surface that is cut along a circle and capped lifts to
the surface, when its circles are off the two new points. Together with the circle of the cut, or
with a dual circle, it is a system of the handlebody with one more handle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.isOfSystem_add`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- The complement of a circle is dense. -/
theorem dense_compl_range_curve (γ : SimpleClosedCurve (𝓡 2) F) : Dense γ.rangeᶜ := by
  have h := dense_compl (countable_singleton γ.range) (P := ∅) countable_empty fun S hS =>
    ⟨γ, (mem_singleton_iff.1 hS).symm⟩
  rwa [sUnion_singleton, union_empty] at h

namespace Cut

variable (K : Cut F) {V : Body K.base}

/-- The complement of lifted circles and of the circle of the cut is connected. -/
theorem isConnected_compl_union {B : Set F} (hB : IsClosed (K.cap.toFun '' B))
    (hoff : Disjoint B K.curve.range) (hc : IsConnected (K.cap.toFun '' B)ᶜ) :
    IsConnected (K.curve.range ∪ B)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hne : ((K.cap.toFun '' B)ᶜ \ K.cap.centres).Nonempty :=
    (dense_compl_of_finite (EuclideanSpace ℝ (Fin 2)) CutAndCap.finite_centres).inter_open_nonempty
      _ hB.isOpen_compl hc.nonempty
  have h1 : IsConnected ((K.cap.toFun '' B)ᶜ \ K.cap.centres) :=
    ⟨hne, isPreconnected_diff_finite hrank hB.isOpen_compl hc.isPreconnected
      CutAndCap.finite_centres⟩
  have h2 : (K.curve.range ∪ B)ᶜ = K.cap.invFun '' ((K.cap.toFun '' B)ᶜ \ K.cap.centres) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxK : x ∉ K.curve.range := fun h => hx (.inl h)
      refine ⟨K.cap.toFun x, ⟨?_, K.cap.mapsTo_toFun hxK⟩, K.cap.leftInvOn hxK⟩
      rintro ⟨y, hy, hyx⟩
      exact hx (.inr (K.cap.leftInvOn.injOn (disjoint_left.1 hoff hy) hxK hyx ▸ hy))
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩ (h | h)
      · exact K.cap.mapsTo_invFun hy' h
      · exact hy ⟨_, h, K.cap.rightInvOn hy'⟩
  rw [h2]
  exact h1.image _ (K.cap.contMDiffOn_invFun.continuousOn.mono fun y hy => hy.2)

/-- The complement of lifted circles and of a dual circle is connected. -/
theorem isConnected_compl_union_dual (e : K.Dual) {B : Set F} (hB : IsClosed B)
    (hB' : IsClosed (K.cap.toFun '' B)) (hoff : Disjoint B (K.curve.range ∪ e.curve.range))
    (hc : IsConnected (K.cap.toFun '' B)ᶜ) : IsConnected (e.curve.range ∪ B)ᶜ := by
  obtain ⟨x, hx⟩ := e.crossing
  have h1 := K.isConnected_compl_union hB' (hoff.mono_right subset_union_left) hc
  have h2 := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation hB.isOpen_compl
    (fun x hx hx' => disjoint_left.1 hoff hx' (.inl hx))
    (fun x hx hx' => disjoint_left.1 hoff hx' (.inr hx)) e.isTransverse
    (by rw [hx, ncard_singleton]) (by rw [sdiff_eq, ← compl_union, union_comm]; exact h1.2)
  have h3 : (Bᶜ \ K.curve.range) \ e.curve.range = (e.curve.range ∪ B)ᶜ ∩ K.curve.rangeᶜ := by
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_union, mem_inter_iff]
    tauto
  rw [h3] at h2
  have ho : IsOpen (e.curve.range ∪ B)ᶜ := (e.curve.isCompact_range.isClosed.union hB).isOpen_compl
  obtain ⟨y, hy, hy'⟩ := (dense_compl_range_curve e.curve).inter_open_nonempty _
    (K.curve.isCompact_range.isClosed.union hB).isOpen_compl h1.nonempty
  exact ⟨⟨y, fun h => h.elim hy' fun h => hy (.inr h)⟩, h2.subset_closure inter_subset_left
    ((dense_compl_range_curve K.curve).open_subset_closure_inter ho)⟩

/-- Circles off a handle that bound after surgery bound before. -/
theorem bounds_add_of_bounds {b : Option K.Dual} {γ : SimpleClosedCurve (𝓡 2) F}
    {γ' : SimpleClosedCurve (𝓡 2) K.base}
    (hγ : Disjoint γ.range (K.curve.range ∪ (K.rim b).range))
    (hr : K.cap.toFun '' γ.range = γ'.range) (h : V.Bounds γ') : (add b V).Bounds γ := by
  have hk : (QuotientGroup.mk' (add b V)).ker = add b V := QuotientGroup.ker_mk' _
  obtain ⟨ρ', h1, h2⟩ := exists_read (b := b) (ρ := QuotientGroup.mk' (add b V))
    ((bounds_add b V).mono hk.ge)
  exact ((h2 hγ hr).1 (h.mono (le_ker_of_add_le h1 hk.ge))).mono hk.le

/-- **Systems of a handlebody with one more handle**: the rim of the handle and the circles of a
system before it. -/
theorem isOfSystem_add (b : Option K.Dual) {n : ℕ} {a : Fin n → SimpleClosedCurve (𝓡 2) K.base}
    (h : V.IsOfSystem a) {a' : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hoff : ∀ i, Disjoint (a' i).range (K.curve.range ∪ (K.rim b).range))
    (hr : ∀ i, K.cap.toFun '' (a' i).range = (a i).range) :
    (add b V).IsOfSystem
      (Fin.cons (K.rim b) a' : Fin (n + 1) → SimpleClosedCurve (𝓡 2) F) := by
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := h
  have hB : K.cap.toFun '' ⋃ i, (a' i).range = ⋃ i, (a i).range := by
    rw [image_iUnion]
    exact iUnion_congr hr
  have hBc : IsClosed (K.cap.toFun '' ⋃ i, (a' i).range) := by
    rw [hB]
    exact isClosed_iUnion_of_finite fun i => (a i).isCompact_range.isClosed
  have hδ : ∀ i, Disjoint (K.rim b).range (a' i).range := fun i =>
    ((hoff i).mono_right subset_union_right).symm
  refine ⟨fun i j hij => ?_, fun i => ?_, ?_, normal_add b V, fun i => ?_, fun W hW hb => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hδ j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hδ i).symm
      | succ j =>
        exact disjoint_left.2 fun x hx hx' => (h1 fun h => hij (congrArg _ h)).le_bot
          ⟨(hr i).le (mem_image_of_mem _ hx), (hr j).le (mem_image_of_mem _ hx')⟩
  · refine Fin.cases ?_ (fun i h => h2 i ?_) i
    · obtain _ | e := b
      exacts [K.notMem, e.notMem]
    · rw [← hr]
      exact mem_image_of_mem _ h
  · have h : IsConnected ((K.rim b).range ∪ ⋃ i, (a' i).range)ᶜ := by
      obtain _ | e := b
      · exact K.isConnected_compl_union hBc
          (disjoint_iUnion_left.2 fun i => (hoff i).mono_right subset_union_left) (hB ▸ h3)
      · exact K.isConnected_compl_union_dual e
          (isClosed_iUnion_of_finite fun i => (a' i).isCompact_range.isClosed) hBc
          (disjoint_iUnion_left.2 hoff) (hB ▸ h3)
    convert h using 2
    ext x
    simp [Fin.exists_fin_succ]
  · exact Fin.cases (bounds_add b V)
      (fun i => K.bounds_add_of_bounds (hoff i) (hr i) (h5 i)) i
  · have hk : (QuotientGroup.mk' W).ker = W := QuotientGroup.ker_mk' W
    have h0 : Body.Bounds (QuotientGroup.mk' W).ker (K.rim b) := (hb 0).mono hk.ge
    obtain ⟨ρ', h7, h8⟩ := exists_read h0
    exact (add_le_ker h0 h7 (h6 _ inferInstance fun i =>
      (h8 (hoff i) (hr i)).2 ((hb i.succ).mono hk.ge))).trans hk.le

end Cut

end FurtherProofs.FloerNaturality

end
