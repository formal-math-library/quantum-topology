/-
Disjoint dual circles of two disjoint circles, before and after surgery.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Bridge.Proofs.Surface.CutSystem.Resolution
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares

/-!
# Duals of two circles

Two disjoint circles that do not separate a surface together have disjoint dual circles, each off
the other circle. A dual circle off the other circle is carried to a dual circle after surgery on
that one.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_isCarried`;
* `FurtherProofs.FloerNaturality.Cut.exists_duals`;
* `FurtherProofs.FloerNaturality.Cut.exists_isSquare_duals`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface} {K K' : Cut F}

/-- A dual circle off the other circle is a dual circle after surgery on that one. -/
theorem Dual.exists_isCarried {L : Cut K'.base} (e : K.Dual)
    (he : Disjoint e.curve.range K'.curve.range) (hd : Disjoint K.curve.range K'.curve.range)
    (hL : L.curve.range = K'.cap.toFun '' K.curve.range) : ∃ d : L.Dual, e.IsCarried d := by
  have he' : e.curve.range ⊆ K'.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 he hx hx'
  have hK' : K.curve.range ⊆ K'.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 hd hx hx'
  obtain ⟨δ, hδ, hδr⟩ := K'.cap.exists_curve_toFun e.curve he'
  obtain ⟨κ, hκ, hκr⟩ := K'.cap.exists_curve_toFun K.curve hK'
  have ht : κ.IsTransverse δ := CutAndCap.isTransverse_toFun e.isTransverse hK' he' hκ hδ
  obtain ⟨x, hx⟩ := e.crossing
  have hp : K'.cap.toFun F.point ∉ δ.range := by
    rw [hδr]
    rintro ⟨y, hy, hyx⟩
    exact e.notMem (K'.cap.leftInvOn.injOn (he' hy) K'.notMem hyx ▸ hy)
  have hκδ : κ.range ∩ δ.range = {K'.cap.toFun x} := by
    rw [hκr, hδr, ← K'.cap.leftInvOn.injOn.image_inter hK' he', hx, image_singleton]
  exact ⟨⟨δ, hp, ht.of_range_eq (hL.trans hκr.symm) rfl, K'.cap.toFun x,
    (congrArg (· ∩ δ.range) (hL.trans hκr.symm)).trans hκδ⟩, he, hδr.symm⟩

/-- **Disjoint dual circles** of two disjoint circles that do not separate the surface together. -/
theorem exists_duals (hd : Disjoint K.curve.range K'.curve.range)
    (hc : IsConnected (K.curve.range ∪ K'.curve.range)ᶜ) :
    ∃ (e : K.Dual) (e' : K'.Dual), Disjoint e.curve.range K'.curve.range ∧
      Disjoint e'.curve.range K.curve.range ∧ Disjoint e.curve.range e'.curve.range := by
  have hone : ∀ {a b : SimpleClosedCurve (𝓡 2) F}, (a.range ∩ b.range).ncard = 1 →
      ∃ x, a.range ∩ b.range = {x} := fun h => ncard_eq_one.1 h
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  -- the complement of the second circle and the basepoint
  have hU : IsOpen (K'.curve.rangeᶜ \ {F.point}) :=
    K'.curve.isCompact_range.isClosed.isOpen_compl.sdiff isClosed_singleton
  have hKU : K.curve.range ⊆ K'.curve.rangeᶜ \ {F.point} := fun x hx =>
    ⟨fun hx' => Set.disjoint_left.1 hd hx hx', fun h => K.notMem (mem_singleton_iff.1 h ▸ hx)⟩
  have hn : IsPreconnected ((K'.curve.rangeᶜ \ {F.point}) \ K.curve.range) := by
    have h := isPreconnected_diff_singleton hrank
      (K.curve.isCompact_range.union K'.curve.isCompact_range).isClosed.isOpen_compl
      hc.isPreconnected F.point
    convert h using 1
    ext x
    simp only [mem_sdiff, mem_compl_iff, mem_union, mem_singleton_iff]
    tauto
  obtain ⟨e, heU, het, he1⟩ := exists_dual F.surface.orientation hU hKU hn
  -- the complement of the first circle, its dual and the basepoint
  have hn' := isPreconnected_diff_diff_of_meetsOnce F.surface.orientation hU hKU heU het he1 hn
  have hU' : IsOpen (((K.curve.range ∪ e.range)ᶜ) \ {F.point}) :=
    (K.curve.isCompact_range.union e.isCompact_range).isClosed.isOpen_compl.sdiff
      isClosed_singleton
  obtain ⟨e', he'U, he't, he'1⟩ := exists_dual F.surface.orientation hU' (a := K'.curve)
    (fun x hx => ⟨fun h => h.elim (fun h => Set.disjoint_left.1 hd h hx) fun h => (heU h).1 hx,
      fun h => K'.notMem (mem_singleton_iff.1 h ▸ hx)⟩) (by
        convert hn' using 1
        ext x
        simp only [mem_sdiff, mem_compl_iff, mem_union, mem_singleton_iff]
        tauto)
  exact ⟨⟨e, fun h => (heU h).2 rfl, het, hone he1⟩, ⟨e', fun h => (he'U h).2 rfl, he't, hone he'1⟩,
    Set.disjoint_left.2 fun x hx => (heU hx).1,
    Set.disjoint_left.2 fun x hx hx' => (he'U hx).1 (.inl hx'),
    Set.disjoint_left.2 fun x hx hx' => (he'U hx').1 (.inr hx)⟩

/-- **A square of cuts with disjoint dual circles** for two disjoint circles that do not separate
the surface together. -/
theorem exists_isSquare_duals (hd : Disjoint K.curve.range K'.curve.range)
    (hc : IsConnected (K.curve.range ∪ K'.curve.range)ᶜ) :
    ∃ (L' : Cut K.base) (L : Cut K'.base) (h : Diffeo L'.base L.base) (e : K.Dual) (e' : K'.Dual)
      (d : L.Dual) (d' : L'.Dual), K.IsSquare K' L' L h ∧ e.IsCarried d ∧ e'.IsCarried d' ∧
        Disjoint e.curve.range e'.curve.range := by
  obtain ⟨L', L, h, hs⟩ := exists_isSquare hd hc
  obtain ⟨e, e', he, he', hee'⟩ := exists_duals hd hc
  obtain ⟨d, hed⟩ := e.exists_isCarried he hd hs.image_curve.symm
  obtain ⟨d', hed'⟩ := e'.exists_isCarried he' hd.symm hs.image_curve'.symm
  exact ⟨L', L, h, e, e', d, d', hs, hed, hed', hee'⟩

end FurtherProofs.FloerNaturality.Cut

end
