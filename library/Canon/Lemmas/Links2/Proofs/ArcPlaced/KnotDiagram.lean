import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedKnotSides
import Canon.Lemmas.FloerAnalysis.BP.Proofs.DiagramsArcPlaced
import Canon.Lemmas.Links2.Proofs.ArcPlaced.LinkDiagram

/-!
# Arc placed diagrams are the official diagrams of knots

The proof that further pairs of basepoints are free stabilisations moves a diagram of a knot about
in the three-manifold, and asks of the moving diagram only that it is arc placed,
`FloerAnalysis.BP.IsArcPlaced`: it lies at a side of the manifold, its circles bound discs off the
knot and the arcs of the knot have shadows off the circles, both up to homotopy.  The official
notion is `FloerAnalysis.PointedDiagram.IsKnotDiagramOf`, which asks for embedded discs on a
Heegaard splitting.  The two notions agree for any number of pairs of basepoints.

## Main results

* `Published2.Links.ArcPlaced.isKnotDiagramOf_iff`
-/

open Set Function FloerAnalysis FloerAnalysis.Link
open scoped Manifold ContDiff

namespace Published2.Links.ArcPlaced

variable {M : Canon.ClosedOrientedManifold 3} {D : PointedDiagram}
  {L : Knot.Link (𝓡 3) M.carrier 1} {U : Set M.carrier} {e : D.Surface → M.carrier}

/-- An arc placed diagram is placed for the knot as a link of one component, once each further point
is numbered as the basepoint to which the knot runs from it. -/
theorem exists_isPlacedFor_of_isArcPlaced {z : Set D.Surface}
    (h : BP.IsArcPlaced D z (L.toCircle 0) U e) :
    ∃ z' : Fin D.k → D.Surface, range z' = z ∧
      LinkPointed.IsPlacedFor ⟨D, D.w, z', D.w_injective, rfl⟩ L (fun _ => 0) U e := by
  have hK := (L.isSmoothEmbedding_toCircle 0).isEmbedding
  choose θ θ' hlt hz hw hin hs using h.lower_arc
  choose z' hz' hzθ using hz
  have harc := fun i => h.isArcIn (hlt i) (hzθ i).symm (hw i) (hin i)
  have hr : range z' = z := by
    refine Subset.antisymm (range_subset_iff.2 hz') fun x hx => ?_
    obtain ⟨i, φ, φ', hφ, hφ', ha⟩ := (h.exists_arcs_at hK (h.finite_furtherPoints hK) hx).1
    obtain ⟨m, hm, -⟩ :=
      BP.IsArcIn.eq_turn_of_right hK.injective (harc i) ha (hφ'.trans (hw i).symm)
    refine ⟨i, h.isEmbedding.injective ?_⟩
    rw [← hφ, hm, BP.IsArcIn.apply_add_turn (L.toCircle 0), hzθ i]
  have hcar : L.carrier = range (L.toCircle 0) := by
    rw [L.range_toCircle]
    exact iSup_unique (f := fun i : Fin 1 => range (L i))
  have hoff : offOthers L 0 = univ :=
    eq_univ_of_forall fun q j hj => absurd (Subsingleton.elim j 0) hj
  refine ⟨z', hr,
    { toIsPlaced := hcar ▸ h.toIsPlaced
      isSide := h.isSide
      crossesOut := h.crossesOut
      crossesIn := fun i => h.crossesIn _ (hz' i)
      inter_eq := by rw [hcar, hr]; exact h.inter_eq
      z_injective := fun i j hij => ?_
      lower_arc := fun i => ⟨θ i, θ' i, hlt i, (hzθ i).symm, hw i, hin i, ?_⟩
      upper_arc := fun i => ?_ }⟩
  · obtain ⟨m, -, hm⟩ := BP.IsArcIn.eq_turn_of_left hK.injective (harc i) (harc j)
      (by rw [← hzθ, ← hzθ]; exact congrArg e hij.symm)
    refine D.w_injective (h.isEmbedding.injective ?_)
    rw [← hw i, ← hw j, hm, BP.IsArcIn.apply_add_turn (L.toCircle 0)]
  · rw [hoff, inter_univ]
    exact hs i
  · rw [hoff, inter_univ, hr]
    exact h.upper_arc i

/-- **Arc placed diagrams are the diagrams of knots.**  Let `D` be a pointed diagram with any number
of basepoints and `z` as many further points of its surface.  It is an official diagram of the knot
`L` in a connected closed oriented three-manifold if and only if the points `z` are distinct and `D`
with the set of these points is arc placed for `L` at some side of the manifold. -/
theorem isKnotDiagramOf_iff [ConnectedSpace M.carrier] {z : Fin D.k → D.Surface} :
    D.IsKnotDiagramOf (Manifold.Orientation.ofOther M.orientation) z L ↔
      Injective z ∧ ∃ U e, BP.IsArcPlaced D (range z) (L.toCircle 0) U e := by
  refine ⟨fun h => ⟨?_, BP.diagramsArcPlaced M L D z h⟩, fun ⟨hz, U, e, h⟩ => ?_⟩
  · obtain ⟨H₁, H₂, ι, -, hK⟩ := h
    exact hK.isPointed.2.basepoint_injective.of_comp
  · obtain ⟨z', hr, hP⟩ := exists_isPlacedFor_of_isArcPlaced h
    obtain ⟨p, hp⟩ := (dense_compl_iUnion_range D.isCurveFamily_lower).nonempty
    obtain ⟨H₁, H₂, ι, hD, hL, -⟩ := isDiagramOfLink_of_isPlacedFor hP fun c =>
      ⟨(D.lower_component p hp).choose, Subsingleton.elim _ _⟩
    choose τ hτ using fun i => hr.ge (mem_range_self i)
    have hτi : Injective τ := fun i j hij => hz (by rw [← hτ i, hij, hτ j])
    have hK := isLinkDiagram_comp hL (Equiv.ofBijective τ (Finite.injective_iff_bijective.1 hτi))
    rw [show (ι ∘ z') ∘ Equiv.ofBijective τ _ = ι ∘ z from funext fun i => congrArg ι (hτ i)] at hK
    refine ⟨H₁, H₂, ι, hD, hK.isPointed, fun i => ?_, hK.disjoint_basepoints, hK.carrier_inter,
      hK.lower_arcs, hK.upper_arcs⟩
    obtain ⟨c, d, h⟩ := hK.crosses i
    rwa [Subsingleton.elim c 0, Subsingleton.elim d 0] at h

end Published2.Links.ArcPlaced
