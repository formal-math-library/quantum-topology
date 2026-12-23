/-
The diagrams of Müller's basis: framed curves and bands.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.EdgeOrder
import Canon.Lemmas.Links2.Proofs.StatedTangle.MarkedCorner
import Canon.Lemmas.Links2.Proofs.StatedTangle.SimpleDiagram
import Canon.Lemmas.Skein.EndHeightOrder

/-!
# The diagrams of Müller's basis

Müller's basis of the reduced stated skein algebra consists of the classes of positively ordered
tangles over simple diagrams, with conditions on the states.  In the proofs such a tangle consists
of framed curves, and the arcs around a corner are told by homotopies.  Officially it consists of
bands, and these arcs are told by what they cut off from the surface.  Every official tangle of this
kind is represented by one of the proofs.

## Main results

* `Published2.Links.StatedTangle.exists_represents_isSimple`: positively ordered tangles over simple
  diagrams.
* `Published2.Links.StatedTangle.exists_represents_isMullerDiagram`: the tangles of Müller's basis.
-/

open Set Canon.Skein Skein Skein.MarkedBridge Skein.MullerSmoothing
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.StatedTangle

variable {S : Canon.MarkedSurface}

/-- A marked surface that is punctured bordered in the sense of the proofs is so officially. -/
theorem isPuncturedBordered_punctured (hS : S.IsPuncturedBordered) :
    Surface.IsPuncturedBordered (MarkedSurface.puncturedOrientation S) :=
  ⟨S, inferInstance, inferInstance, inferInstance, .ofOther S.orientation, S.marked, S.punctured,
    Diffeomorph.refl _ _ _, inferInstance, inferInstance, S.marked.finite_toSet, hS.1,
    fun y hy => (hS.2 y hy).imp fun _ h => ⟨h.2, h.1⟩, rfl, MarkedSurface.preserves_val⟩

/-- **Positively ordered simple diagrams.**  Let every boundary circle of a marked surface contain a
marked point, or let the surface have no boundary.  A positively ordered official tangle over a
simple diagram which meets every vertical line in an interval is represented by a tangle that is
simple and positively ordered in the sense of the proofs. -/
theorem exists_represents_isSimple (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1))
    (hf : ∀ z : S.punctured, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected)
    (hT : T.IsPositivelyOrdered (MarkedSurface.puncturedOrientation S)) :
    ∃ α : Canon.Skein.StatedTangle S.punctured, Represents α T ∧ α.IsSimple ∧
      α.IsPositivelyOrdered ∧
      (∀ i, ∃ γ : ℝ → S.punctured, IsSimpleArc γ ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          connectedComponentIn (Prod.fst '' T.1.1) (γ t) = γ '' Icc 0 1) ∧
        HomotopicRelEnds γ fun t => (α.arc i t).proj.1) ∧
      ∀ q : α.End, ∃ p ∈ T.1.2 (α.state q), (α.endPoint q).proj = squashMap p := by
  obtain ⟨α, hα, he, hl, ha, hend⟩ :=
    exists_represents_of_isSimpleDiagram S.puncturedOrientation hD hf
  have hb (q : α.End) : ((α.endPoint q).proj.1 : S.carrier) ∈ S.boundary :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary q.1 q.2)
  refine ⟨α, hα, ⟨he, hl, fun i => ?_⟩, fun p q hpq => ?_, ha, hend⟩
  · rcases hS with hS | hS
    · obtain ⟨γ, hγ, hc, hh⟩ := ha i
      refine not_isTrivialArc_of_homotopicRelEnds (isPuncturedBordered_punctured hS) hγ hh ?_
      rw [← hc 0 (by simp)]
      exact hD.2 _
    · exact (hS.le (hb (i, false))).elim
  · rcases hS with hS | hS
    · obtain ⟨x, hx, ex⟩ := hend p
      obtain ⟨y, hy, ey⟩ := hend q
      have hm : HasMarkedCircle (α.endPoint p).proj.1 := hS.2 _ (hb p)
      have h := (MarkedSurface.boundaryPrecedes_iff hm).1 hpq
      rw [ex, ey] at h
      have hlt := Real.sigmoid_strictMono (hT x (StatedTangle.ends_subset_bands T _ hx) y
        (StatedTangle.ends_subset_bands T _ hy) h)
      rw [FramedPoint.height, FramedPoint.height, ex, ey]
      exact hlt
    · exact (hS.le (hb p)).elim

/-- **Müller's diagrams.**  Let every boundary circle of a marked surface contain a marked point, or
let the surface have no boundary.  Then every official stated diagram of Müller's basis is
represented by a stated diagram of Müller's basis in the sense of the proofs. -/
theorem exists_represents_isMullerDiagram (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    (hT : T.IsMullerDiagram (MarkedSurface.puncturedOrientation S)) :
    ∃ α : Canon.Skein.StatedTangle S.punctured, Represents α T ∧ α.IsMullerDiagram := by
  obtain ⟨hD, hf, hpos, hplus, hcorner⟩ := hT
  obtain ⟨α, hα, hs, ho, ha, hend⟩ := exists_represents_isSimple hS hD hf hpos
  choose γ hγ hc hh using ha
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the states of the ends over a component
  have hstate (i : Fin α.numArcs) (b : Bool) {ε : ℤˣ} (h : ∀ l, ∀ p ∈ T.1.2 l,
      p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) (γ i 0) → l = ε) : α.state (i, b) = ε := by
    obtain ⟨p, hp, ep⟩ := hend (i, b)
    refine h _ p hp ?_
    obtain ⟨H, -, -, h₁, he⟩ := hh i
    have e : p.1 = γ i (endTime b) := by
      rw [show p.1 = (α.endPoint (i, b)).proj.1 from (congrArg Prod.fst ep).symm]
      refine (h₁ _ (endTime_mem b)).symm.trans ?_
      cases b
      exacts [(he 1).1, (he 1).2]
    rw [hc i 0 h0, e]
    exact mem_image_of_mem _ (endTime_mem b)
  have hpar (i : Fin α.numArcs) : IsParallel (fun t => (α.arc i t).proj.1) (γ i) :=
    ((hγ i).isParallel_of_homotopicRelEnds (hh i)).symm
  refine ⟨α, hα, hs, ho, fun i hi b => hstate i b (hplus (γ i 0) ?_), fun p => ?_⟩
  · rw [hc i 0 h0]
    exact fun h => (exists_isParallelToCorner (hγ i) (hpar i) h).elim hi
  · by_cases hp : p ∈ S.marked ∧ p ∈ S.boundary
    · obtain ⟨ψ, hψ, h⟩ := exists_forall_isParallelToCorner (isPuncturedBordered_punctured
        (hS.resolve_right fun hb => (hb.le hp.2).elim)) hp.1 hp.2
      obtain ⟨ε, hε⟩ := hcorner ψ hψ
      refine ⟨ε, fun i hi b => hstate i b (hε (γ i 0) ?_)⟩
      rw [hc i 0 h0]
      exact h _ i (γ i) (hγ i) (hc i 0 h0 ▸ hD.2 _) (hpar i) hi
    · exact ⟨1, fun i hi => (hp (mem_marked_of_isParallelToCorner hi)).elim⟩

end Published2.Links.StatedTangle
