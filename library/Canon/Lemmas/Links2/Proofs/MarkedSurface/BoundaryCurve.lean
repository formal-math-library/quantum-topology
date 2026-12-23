import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Isotopy
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryStrip

/-!
# Boundary curves and boundary edges

In the proofs a boundary curve of a marked surface is one simple curve that bounds a half disc or an
annulus together with a part of the boundary.  On a surface with an ideal triangulation and with all
marked points on the boundary these are the simple arcs that are homotopic to a boundary edge.  For
this one needs that homotopic simple arcs are isotopic.

## Main results

* `Published2.Links.MarkedSurface.isIsotopic_of_isArcHomotopic`: homotopic simple arcs are isotopic.
* `Published2.Links.MarkedSurface.isBoundaryCurve_iff_isArcHomotopic`: boundary curves are the
  simple arcs homotopic to a boundary edge.
-/

noncomputable section

open Set Metric
open scoped Manifold

namespace Published2.Links.MarkedSurface

open Canon Canon.Skein Canon.MarkedSurface Canon.IdealTriangulation

variable {S : Canon.MarkedSurface}

/-- If an arc is homotopic to another one or to its reverse, then so is the other one to it. -/
theorem isArcHomotopic_reverse_symm {γ γ' : ℝ → S.carrier} {b : Bool}
    (h : IsArcHomotopic γ fun t => γ' (bif b then 1 - t else t)) :
    IsArcHomotopic γ' fun t => γ (bif b then 1 - t else t) := by
  cases b
  · exact h.symm
  · simpa using h.symm.reverse

/-- Homotopies of arcs up to their directions can be put together. -/
theorem isArcHomotopic_reverse_trans {γ γ' γ'' : ℝ → S.carrier} {b c : Bool}
    (h : IsArcHomotopic γ fun t => γ' (bif b then 1 - t else t))
    (h' : IsArcHomotopic γ' fun t => γ'' (bif c then 1 - t else t)) :
    IsArcHomotopic γ fun t => γ'' (bif b ^^ c then 1 - t else t) := by
  refine h.trans ?_
  cases b
  · simpa using h'
  · cases c <;> simpa using h'.reverse

/-- **Homotopic simple arcs are isotopic** on a triangulated surface with all marked points on the
boundary. -/
theorem isIsotopic_of_isArcHomotopic (hS : S.BoundaryMarked) (T : IdealTriangulation S)
    {D D' : CurveDiagram S} (h1 : D.numCurves = 1) (h1' : D'.numCurves = 1) (hD : D.IsIrreducible)
    (hD' : D'.IsIrreducible) {i : Fin D.numCurves} {i' : Fin D'.numCurves}
    (hi : D.isArc i = true) (hi' : D'.isArc i' = true) {b : Bool}
    (h : IsArcHomotopic (D.curve i) fun t => D'.curve i' (bif b then 1 - t else t)) :
    D.IsIsotopic D' := by
  classical
  let : TopologicalSpace (FreeGroup (Fin T.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin T.numEdges)) := ⟨rfl⟩
  obtain ⟨B⟩ := MarkedSurface.exists_shiftBoxes hS
  obtain ⟨c, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hD
  obtain ⟨c', hc'⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hD'
  suffices c = c' from hc.isIsotopic hS (this ▸ hc')
  have hone : ∀ j, j = i := fun j => Fin.ext (by omega)
  have hone' : ∀ j, j = i' := fun j => Fin.ext (by omega)
  obtain ⟨γ, s, H, t, hcr, hs, ht, hγZ, hz, hcol⟩ := hc.exists_crossesAlong_of_arc hone hi
  obtain ⟨γ', s', H', t', hcr', hs', ht', hγZ', -, hcol'⟩ :=
    hc'.exists_crossesAlong_of_arc hone' hi'
  have hsub : T.endCusps γ ⊆ T.endCusps γ' := by
    rw [hγZ, hγZ', arcCusps_eq_of_isArcHomotopic (D.isTransverse.end_mem_marked hi false)
      (D.isTransverse.end_mem_marked hi true) h]
    refine arcCusps_subset_of_eqOn_comp (g := fun t => bif b then 1 - t else t) ?_ ?_ ?_ ?_
    · cases b <;> simp only [cond_true, cond_false] <;> fun_prop
    · intro u hu
      cases b
      exacts [hu, ⟨sub_pos.2 hu.2, sub_lt_self _ hu.1⟩]
    · cases b <;> simp
    · intro u _
      cases b <;> simp
  funext l
  have e := hcol l
  rw [show (fun e => ((T.side s.1 s.2 :: H.map (fun p => T.side p.1 p.2) ++
      [T.side t.1 t.2]).count e : ℤ)) = _ from funext fun e => congrArg Nat.cast
        (hcr.count_eq_of_mem_endCusps hcr' hs ht hs' ht' (hsub hz) e), hcol' l] at e
  exact_mod_cast e.symm

/-- Isotopic diagrams with one curve each are boundary curves together. -/
theorem isBoundaryCurve_of_isIsotopic {D D' : CurveDiagram S} (h1' : D'.numCurves = 1)
    (hD' : D'.IsIrreducible) (hi' : ∀ i, D'.isArc i = true) (hD : D.IsBoundaryCurve)
    (hi : ∀ i, D.isArc i = true) (h : D.IsIsotopic D') : D'.IsBoundaryCurve := by
  obtain ⟨g, -, -, hgM, himg⟩ := h.ambientIsotopic
  obtain ⟨h1, -, hD⟩ := hD
  refine ⟨h1', hD', fun i' => .inl ⟨hi' i', ?_⟩⟩
  let i : Fin D.numCurves := ⟨0, by omega⟩
  rcases hD i with ⟨-, f, hfc, hfi, hup, hlow, hdisj⟩ | ⟨hl, -⟩
  swap
  · exact absurd (hl.symm.trans (hi i)) (by decide)
  have hb : g 1 '' S.boundary = S.boundary := by
    have := Canon.image_manifoldBoundary (n := 2) (g 1)
    rwa [Canon.manifoldBoundary_eq_boundary] at this
  have hgm : ∀ x, g 1 x ∈ S.marked → x ∈ S.marked := fun x hx => by
    rwa [← (g 1).injective (hgM 1 _ hx)]
  rw [CurveDiagram.image_eq_component h1 i, CurveDiagram.image_eq_component h1' i'] at himg
  refine ⟨g 1 ∘ f, (g 1).continuous.comp_continuousOn hfc,
    fun z hz w hw e => hfi z hz w hw ((g 1).injective e), ?_, ?_, ?_⟩
  · rw [image_comp, hup, himg]
  · rw [image_comp, ← hb]
    exact image_mono hlow
  · rw [image_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hm
    exact disjoint_left.1 hdisj hx (hgm x hm)

/-- **Boundary curves are the simple arcs homotopic to a boundary edge** of a triangulation, on a
surface with all marked points on the boundary. -/
theorem isBoundaryCurve_iff_isArcHomotopic (hS : S.BoundaryMarked) (T : IdealTriangulation S)
    {D : CurveDiagram S} (h1 : D.numCurves = 1) (i : Fin D.numCurves) : D.IsBoundaryCurve ↔
      D.IsCrossingless ∧ D.isArc i = true ∧ ∃ (e : Fin T.numEdges) (b : Bool),
        (T.edge e).IsBoundary ∧
          IsArcHomotopic (D.curve i) fun t => T.edge e (bif b then 1 - t else t) := by
  constructor
  · intro h
    obtain ⟨e, he, harc, H⟩ := T.exists_edge_homotopy_of_isBoundaryCurve h
    obtain ⟨b, hb⟩ := H i
    exact ⟨h.2.1.1, harc i, e, b, (T.gluing_isBoundaryEdge_iff e).1 he, hb⟩
  · rintro ⟨hD, hi, e, b, he, h⟩
    have hall : ∀ j, j = i := fun j => Fin.ext (by omega)
    obtain ⟨L, ⟨⟨hLn, hLi, hLa⟩, hL⟩, hLb⟩ := T.exists_isEdgeLink_isBoundaryCurve hS he
    have hDe : T.IsEdgeLink e hD.flatLink := T.isEdgeLink_of_isArcHomotopic (L := hD.flatLink) h1 hD
      (fun j => ⟨hall j ▸ hi, fun _ => rfl⟩) fun j => ⟨b, hall j ▸ h⟩
    obtain ⟨b', h'⟩ := hL ⟨0, by omega⟩
    have key := isArcHomotopic_reverse_trans h (isArcHomotopic_reverse_symm h')
    exact isBoundaryCurve_of_isIsotopic h1 hDe.1.2.1 (fun j => hall j ▸ hi) hLb (fun j => (hLa j).1)
      (.symm _ _ (isIsotopic_of_isArcHomotopic hS T h1 hLn hDe.1.2.1 hLi hi (hLa _).1 key))

end Published2.Links.MarkedSurface
