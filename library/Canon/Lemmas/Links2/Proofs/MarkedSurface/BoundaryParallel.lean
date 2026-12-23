import Canon.Lemmas.Export.Skein.MulticurveHomotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoundaryCurve
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoundaryPush
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Crossingless
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveIsotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.MarkedPath
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Other.Proofs.Lemmas.Topology.LocallyInjective
import Canon.Skein.BoundaryCurve

/-!
# Boundary curves of the proofs and officially

In the proofs a boundary curve is one simple curve that bounds a half disc or an annulus together
with a part of the boundary of the surface.  Officially a boundary curve is a simple curve that is
homotopic, through immersed curves, to a curve in the boundary.  The two agree on every surface that
has an ideal triangulation and all marked points on the boundary; there both are the simple arcs
homotopic to a boundary edge.

## Main results

* `Published2.Links.MarkedSurface.exists_edge_of_range_subset`: an official curve in the boundary is
  an arc along a boundary edge.
* `Published2.Links.MarkedSurface.isBoundaryCurve_iff_isBoundaryParallel`: boundary curves agree.
-/

noncomputable section

open Set Metric Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram paramDomain innerDomain endParam IsArcHomotopic)

variable {S : Canon.MarkedSurface}

/-- An open ideal arc is a copy of the open interval. -/
theorem exists_coordinate (a : Canon.IdealArc S) : ∃ u : S.carrier → ℝ,
    ContinuousOn u a.inner ∧ InjOn u a.inner := by
  let c : C(unitInterval, S.carrier) := ⟨(Icc 0 1).domRestrict a, a.continuousOn.domRestrict⟩
  have hc := isEmbedding_of_injOn (M := (S.marked : Set S.carrier)) c a.zero_mem a.one_mem
    (fun t ht => a.notMem_marked t ht) fun s hs t ht e => Subtype.ext (a.injOn hs ht e)
  have hr : a.inner = range fun t : Ioo (0 : unitInterval) 1 => c t := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨⟨t, Ioo_subset_Icc_self ht⟩, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, t.2, rfl⟩
  classical
  refine ⟨fun x => if h : x ∈ range _ then (hc.toHomeomorph.symm ⟨x, h⟩).1.1 else 0, ?_, ?_⟩
  · rw [hr, continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp
      hc.toHomeomorph.symm.continuous)).congr fun x => by
        rw [domRestrict_apply, dif_pos x.2]
        rfl
  · rw [hr]
    intro x hx y hy e
    simp only [dif_pos hx, dif_pos hy] at e
    exact congrArg Subtype.val (hc.toHomeomorph.symm.injective (Subtype.ext (Subtype.ext e)))

/-- A locally injective path in an open ideal arc is injective. -/
theorem injOn_of_mapsTo_inner (a : Canon.IdealArc S) {γ : ℝ → S.carrier} {s : Set ℝ}
    [s.OrdConnected] (hc : ContinuousOn γ s) (hs : MapsTo γ s a.inner)
    (hi : ∀ t ∈ s, ∃ U ∈ 𝓝 t, InjOn γ U) : InjOn γ s := by
  obtain ⟨u, huc, hui⟩ := exists_coordinate a
  have h : InjOn (u ∘ γ) s := Canon.injOn_of_locallyInjOn_real (huc.comp hc hs) fun t ht => by
    obtain ⟨U, hU, h⟩ := hi t ht
    exact ⟨U, hU, fun x hx y hy e => h hx.2 hy.2 (hui (hs hx.1) (hs hy.1) e)⟩
  exact h.of_comp

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- A curve is locally injective away from its ends. -/
theorem exists_nhds_injOn (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) {t : ℝ}
    (ht : c.loop = true ∨ t ∈ Ioo (0 : ℝ) 1) : ∃ U ∈ 𝓝 t, InjOn c.toFun U := by
  have hd : MarkedCurve.domain c.loop ∈ 𝓝 t := by
    rcases ht with h | h
    · rw [h]; exact Filter.univ_mem
    · cases c.loop
      exacts [Icc_mem_nhds h.1 h.2, Filter.univ_mem]
  refine Manifold.exists_nhds_injOn_of_mfderiv_ne_zero (I := 𝓡∂ 2)
    (((c.2.2.2.1 t (mem_of_mem_nhds hd)).contMDiffAt hd).of_le (by simp)) ?_
  have h : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (MarkedCurve.domain c.loop) t ≠ 0 :=
    c.2.2.2.2.1 t (mem_of_mem_nhds hd)
  rwa [mfderivWithin_of_mem_nhds hd] at h

/-- An official arc whose inner part lies in an open ideal arc is homotopic to it, in one of its
directions. -/
theorem exists_isArcHomotopic_of_image_subset (a : Canon.IdealArc S)
    (d : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) (hl : d.loop = false)
    (hd : d.toFun '' Ioo 0 1 ⊆ a.inner) :
    ∃ b : Bool, IsArcHomotopic d.toFun fun t => a (bif b then 1 - t else t) := by
  have hcont : ContinuousOn d.toFun (MarkedCurve.domain d.loop) := d.2.2.2.1.continuousOn
  rw [hl] at hcont
  replace hcont : ContinuousOn d.toFun (Icc 0 1) := hcont
  have hi := injOn_of_mapsTo_inner a (hcont.mono Ioo_subset_Icc_self)
    (mapsTo_iff_image_subset.2 hd) fun t ht => exists_nhds_injOn d (.inr ht)
  have hm := d.2.2.2.2.2.1 hl
  exact a.exists_isArcHomotopic hcont hi (a.image_Ioo_eq_inner hcont hi hm.1 hm.2 hd)

/-- **Curves in the boundary** are arcs along the boundary edges of a triangulation. -/
theorem exists_edge_of_range_subset (T : Canon.IdealTriangulation S)
    (d : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier))
    (hd : range d.toFun ⊆ (𝓡∂ 2).boundary S.carrier) :
    d.loop = false ∧ ∃ (e : Fin T.numEdges) (b : Bool), (T.edge e).IsBoundary ∧
      IsArcHomotopic d.toFun fun t => T.edge e (bif b then 1 - t else t) := by
  have hcont : ContinuousOn d.toFun (MarkedCurve.domain d.loop) := d.2.2.2.1.continuousOn
  have hM : ∀ t, (d.loop = true ∨ t ∈ Ioo (0 : ℝ) 1) → d.toFun t ∉ S.marked := d.2.2.2.2.2.2
  cases hl : d.loop
  · rw [hl] at hcont
    replace hcont : ContinuousOn d.toFun (Icc 0 1) := hcont
    obtain ⟨e, he, hb⟩ := T.exists_inner_subset_of_isPreconnected (C := d.toFun '' Ioo 0 1)
      ((nonempty_Ioo.2 zero_lt_one).image _)
      (isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self))
      ((image_subset_range _ _).trans hd) (forall_mem_image.2 fun t ht => hM t (.inr ht))
    obtain ⟨b, h⟩ := exists_isArcHomotopic_of_image_subset (T.edge e) d hl he
    exact ⟨rfl, e, b, hb, h⟩
  · rw [hl] at hcont
    replace hcont : ContinuousOn d.toFun univ := hcont
    obtain ⟨e, he, -⟩ := T.exists_inner_subset_of_isPreconnected (range_nonempty d.toFun)
      (image_univ ▸ isPreconnected_univ.image _ hcont) hd
      (forall_mem_range.2 fun t => hM t (.inl hl))
    have hi := injOn_of_mapsTo_inner (T.edge e) (s := univ) hcont
      (fun t _ => he (mem_range_self t)) fun t _ => exists_nhds_injOn d (.inl hl)
    have hp : d.toFun (0 + 1) = d.toFun 0 := d.2.1 hl 0
    exact absurd (hi trivial trivial hp) (by norm_num)

/-- The two official forms of a curve are the same. -/
theorem toMarkedCurve_eq_markedCurve (D : CurveDiagram S) (i : Fin D.numCurves) :
    toMarkedCurve D i = markedCurve D i := by
  refine Subtype.ext (Prod.ext rfl ?_)
  show officialCurve (D.isArc i) (D.curve i) = extended (D.isArc i) (D.curve i)
  cases D.isArc i <;> rfl

/-- The multicurve of a diagram with one curve. -/
theorem multicurve_eq_singleton {D : CurveDiagram S} (h1 : D.numCurves = 1) (i : Fin D.numCurves) :
    multicurve D = {toMarkedCurve D i} := by
  let : Unique (Fin D.numCurves) := ⟨⟨i⟩, fun j => Fin.ext (by omega)⟩
  rw [toMarkedCurve_eq_markedCurve, multicurve, Finset.univ_unique, Finset.singleton_val,
    Multiset.map_singleton]
  rfl

/-- A homotopy of official curves is a homotopy of arcs. -/
theorem isArcHomotopic_of_isRegularHomotopy
    {F : unitInterval → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (hF : MarkedCurve.IsRegularHomotopy F) (hl : (F 0).loop = false) :
    IsArcHomotopic (F 0).toFun (F 1).toFun := by
  obtain ⟨h1, h2, h3⟩ := hF
  rw [hl] at h2
  refine ⟨fun p => (F (projIcc 0 1 zero_le_one p.1)).toFun p.2, h2.continuousOn, fun t _ => ?_,
    fun t _ => ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · simp
  · simp
  · exact h3 hl _
  · exact (F _).2.2.2.2.2.2 t (.inr ht)

/-- An official boundary curve is a boundary curve of the proofs. -/
theorem isBoundaryCurve_of_isBoundaryParallel (hS : S.BoundaryMarked)
    (T : Canon.IdealTriangulation S) {D : CurveDiagram S} (h1 : D.numCurves = 1)
    (i : Fin D.numCurves) (h : (toMarkedCurve D i).IsBoundaryParallel) : D.IsBoundaryCurve := by
  obtain ⟨hs, d, hd, F, hF, hF0, hF1⟩ := h
  have hr : range (F 1).toFun ⊆ (𝓡∂ 2).boundary S.carrier := by
    rcases hF1 with h | h
    · rwa [h]
    · rw [h]
      exact (range_comp_subset_range (fun t => 1 - t) d.toFun).trans hd
  obtain ⟨hl, e, b, he, H⟩ := exists_edge_of_range_subset T (F 1) hr
  rw [hF.1 1] at hl
  have hi : D.isArc i = true := by
    simpa using show (!D.isArc i) = false from (congrArg MarkedCurve.loop hF0).symm.trans hl
  refine (isBoundaryCurve_iff_isArcHomotopic hS T h1 i).2 ⟨?_, hi, e, b, he, ?_⟩
  · rw [isCrossingless_iff, multicurve_eq_singleton h1 i]
    exact hs.2.1
  · have h0 := isArcHomotopic_of_isRegularHomotopy hF hl
    rw [hF0] at h0
    exact (h0.congr_left fun t ht => (eqOn_officialCurve _ _ (hi ▸ ht)).symm).trans H

/-- A simple arc of the proofs is a simple official arc. -/
theorem isSimpleMulticurve_of_isIrreducible {D : CurveDiagram S} (h1 : D.numCurves = 1)
    (i : Fin D.numCurves) (hi : D.isArc i = true) (hD : D.IsIrreducible) :
    IsSimpleMulticurve {toMarkedCurve D i} := by
  have h := multicurve_eq_singleton h1 i
  have hT := (isTransverseMulticurve_toMarkedCurve D).1
  rw [funext (toMarkedCurve_eq_markedCurve D)] at hT
  refine ⟨h ▸ hT, h ▸ isCrossingless_iff.1 hD.1, fun c hc => ?_⟩
  obtain rfl := Multiset.mem_singleton.1 hc
  have hl : (toMarkedCurve D i).loop = false := congrArg (!·) hi
  refine ⟨fun hc => absurd (hc.1.symm.trans hl) (by decide), ?_⟩
  rintro ⟨-, -, -, f, hf, hC, hM⟩
  refine hD.2 i ⟨f, hf, hC.trans (range_toMarkedCurve D i), ?_⟩
  rw [hi, (ncard_eq_zero (S.marked.finite_toSet.inter_of_right _)).2]
  · rfl
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨z, hz, rfl⟩, hm⟩
  obtain ⟨w, hw, e⟩ := hC.superset (mem_range_self 0)
  rw [hf.injective (e.trans (hM z hm).symm)] at hw
  exact hz.ne hw

/-- Homotopic official arcs are homotopic arcs of the proofs, up to the direction. -/
theorem exists_isArcHomotopic_of_homotopic
    {x y : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} (h : x.Homotopic y)
    (hx : x.loop = false) :
    ∃ b : Bool, IsArcHomotopic x.toFun fun t => y.toFun (bif b then 1 - t else t) := by
  obtain ⟨F, hF, rfl, h⟩ := h
  have := isArcHomotopic_of_isRegularHomotopy hF hx
  rcases h with h | h
  · exact ⟨false, h ▸ this⟩
  · exact ⟨true, h ▸ this⟩

/-- **Boundary curves agree** on every surface with an ideal triangulation and all marked points on
the boundary: a diagram of one curve is a boundary curve in the sense of the proofs exactly if its
curve is an official boundary curve. -/
theorem isBoundaryCurve_iff_isBoundaryParallel (hS : S.BoundaryMarked)
    (T : Canon.IdealTriangulation S) {D : CurveDiagram S} (h1 : D.numCurves = 1)
    (i : Fin D.numCurves) : D.IsBoundaryCurve ↔ (toMarkedCurve D i).IsBoundaryParallel := by
  refine ⟨fun h => ?_, isBoundaryCurve_of_isBoundaryParallel hS T h1 i⟩
  obtain ⟨-, hi, e, b, he, H⟩ := (isBoundaryCurve_iff_isArcHomotopic hS T h1 i).1 h
  obtain ⟨P, j, d, hP1, hj, hP, hdl, hda, hPd⟩ := exists_boundaryPush (T.edge e) he
  obtain ⟨b₁, h₁⟩ := exists_isArcHomotopic_of_image_subset (T.edge e) d hdl hda.subset
  obtain ⟨b₂, h₂⟩ := exists_isArcHomotopic_of_homotopic hPd (congrArg (!·) hj)
  have h₂ : IsArcHomotopic (P.curve j) fun t => d.toFun (bif b₂ then 1 - t else t) :=
    h₂.congr_left fun t ht => (eqOn_officialCurve _ _ (hj ▸ ht)).symm
  have h₃ := isArcHomotopic_reverse_trans h₂ h₁
  have hPb := (isBoundaryCurve_iff_isArcHomotopic hS T hP1 j).2 ⟨hP, hj, e, _, he, h₃⟩
  have hiso := isIsotopic_of_isArcHomotopic hS T h1 hP1 h.2.1 hPb.2.1 hi hj
    (isArcHomotopic_reverse_trans H (isArcHomotopic_reverse_symm h₃))
  obtain ⟨σ, G, hG, -⟩ := isIsotopic_map_iff.1 (isIsotopic_toTransverseMulticurve hiso)
  have hσ : σ i = j := Fin.ext (by omega)
  have hDP : (toMarkedCurve D i).Homotopic (toMarkedCurve P j) := ⟨G i, hσ ▸ hG i⟩
  refine ⟨isSimpleMulticurve_of_isIrreducible h1 i hi h.2.1, d, ?_,
    Export.markedCurve_homotopic_trans hDP hPd⟩
  rw [range_toFun, hdl, image_subset_iff]
  intro t ht
  have hm := d.2.2.2.2.2.1 hdl
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (show t ∈ Icc (0 : ℝ) 1 from ht) with rfl | rfl | ht
  exacts [hS hm.1, hS hm.2, he (hda ▸ mem_image_of_mem _ ht)]

end Published2.Links.MarkedSurface
