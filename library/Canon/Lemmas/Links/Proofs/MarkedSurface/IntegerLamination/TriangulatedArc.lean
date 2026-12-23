import Canon.Bridge.Proofs.MullerSkein.Bracelet.Homotopic.Isotopy
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.InnerHomotopy

/-!
# Homotopic arcs of a triangulated surface

On a surface with an ideal triangulation and with the marked points on the boundary, two simple
arcs which are homotopic with fixed ends cross the same edges of the triangulation, in normal form.
So they are isotopic.

## Main statements

* `Published.Links.IntegerLamination.isIsotopic_of_isArcHomotopic_of_idealTriangulation`
-/

open Set
open scoped Manifold

namespace Published.Links.IntegerLamination

open Canon Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram Canon.Skein Canon.IdealTriangulation

variable {S : Canon.MarkedSurface} {D D' : CurveDiagram S}

/-- Homotopic simple arcs of a triangulated surface are isotopic. -/
theorem isIsotopic_of_isArcHomotopic_of_idealTriangulation (hS : S.BoundaryMarked)
    (TT : IdealTriangulation S) {i : Fin D.numCurves} {i' : Fin D'.numCurves}
    (hD : IsSingleArc D i) (hD' : IsSingleArc D' i')
    (h : IsArcHomotopic (D.curve i) (D'.curve i')) : D.IsIsotopic D' := by
  let : TopologicalSpace (FreeGroup (Fin TT.numEdges)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin TT.numEdges)) := ⟨rfl⟩
  obtain ⟨B⟩ := MarkedSurface.exists_shiftBoxes hS
  obtain ⟨c, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := TT) hD.isIrreducible
  obtain ⟨c', hc'⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := TT) hD'.isIrreducible
  suffices c = c' from hc.isIsotopic hS (this ▸ hc')
  obtain ⟨γ, s, H, t, hcr, hs, ht, hγZ, hz, hcol⟩ := hc.exists_crossesAlong_of_arc hD.eq hD.isArc
  obtain ⟨γ', s', H', t', hcr', hs', ht', hγZ', -, hcol'⟩ :=
    hc'.exists_crossesAlong_of_arc hD'.eq hD'.isArc
  have hend : ∀ b, D.curve i (endParam b) ∈ S.marked := D.isTransverse.end_mem_marked hD.isArc
  have hsub : TT.endCusps γ ⊆ TT.endCusps γ' := by
    rw [hγZ, hγZ', arcCusps_eq_of_isArcHomotopic (hend false) (hend true) h]
  funext l
  have e := hcol l
  rw [show (fun e => ((TT.side s.1 s.2 :: H.map (fun p => TT.side p.1 p.2) ++
      [TT.side t.1 t.2]).count e : ℤ)) = _ from funext fun e => congrArg Nat.cast
        (hcr.count_eq_of_mem_endCusps hcr' hs ht hs' ht' (hsub hz) e), hcol' l] at e
  exact_mod_cast e.symm

end Published.Links.IntegerLamination
