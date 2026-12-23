import Canon.Lemmas.Jacobi.AdjacentLegs
import Canon.Lemmas.Jacobi.PBW.FuseNatural

/-!
# Neighbouring legs and identifications of diagrams on a directed line

A diagram with its legs on one directed line is presented by naming its vertices and by listing
its legs in their order along the line. Two presentations are identified by bijections of the
trivalent vertices and of the legs that carry the graph to the graph and the list of legs to the
list of legs. The operations on two neighbouring legs, their exchange `U_i` and their merging
`S_i`, are compatible with such identifications.

## Main statements

* `Jacobi.TangleDiagram.iso_swapAt`, `Jacobi.TangleDiagram.iso_fuseAt`,
  `Jacobi.TangleDiagram.iso_actWord`: identified presentations have identified images under
  `U_i`, under `S_i` and under the action of a word.
-/

namespace Jacobi

namespace TangleDiagram

/-- Exchanging two neighbouring legs is compatible with the identifications of diagrams on a
directed line. -/
theorem iso_swapAt {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.interval) D E)
    (i : ℕ) : Iso (fun _ => SiteKind.interval) (D.swapAt i) (E.swapAt i) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hl : E.legs () = (D.legs ()).map g := hlegs ()
  by_cases hi : i + 1 < (D.legs ()).length
  · have hi' : i + 1 < (E.legs ()).length := by rw [hl, List.length_map]; exact hi
    rw [swapAt_of_lt D hi, swapAt_of_lt E hi']
    refine ⟨f, g, hgraph, fun s => ?_⟩
    cases s
    change (E.legs ()).map _ = ((D.legs ()).map _).map g
    have e1 : (E.legs ())[i] = g ((D.legs ())[i]) := by simp [hl]
    have e2 : (E.legs ())[i + 1] = g ((D.legs ())[i + 1]) := by simp [hl]
    rw [e1, e2, hl, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact g.injective.swap_apply _ _ _
  · have hi' : ¬ i + 1 < (E.legs ()).length := by rw [hl, List.length_map]; exact hi
    rw [swapAt, dif_neg hi, swapAt, dif_neg hi']
    exact ⟨f, g, hgraph, hlegs⟩

/-- Merging two neighbouring legs is compatible with the identifications of diagrams on a
directed line. -/
theorem iso_fuseAt {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.interval) D E)
    (i : ℕ) : Iso (fun _ => SiteKind.interval) (D.fuseAt i) (E.fuseAt i) := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  have hl : E.legs () = (D.legs ()).map g := hlegs ()
  by_cases hi : i + 1 < (D.legs ()).length
  · have hi' : i + 1 < (E.legs ()).length := by rw [hl, List.length_map]; exact hi
    rw [fuseAt_of_lt D hi, fuseAt_of_lt E hi']
    have e1 : (E.legs ())[i] = g ((D.legs ())[i]) := by simp [hl]
    have e2 : (E.legs ())[i + 1] = g ((D.legs ())[i + 1]) := by simp [hl]
    have e : E.fuse ((E.legs ())[i]) ((E.legs ())[i + 1]) (E.getElem_legs_ne hi') =
        E.fuse (g ((D.legs ())[i])) (g ((D.legs ())[i + 1]))
          (fun h => D.getElem_legs_ne hi (g.injective h)) := by
      congr 1
    rw [e]
    exact iso_fuse_of_iso f g hgraph hlegs (D.getElem_legs_ne hi)
  · have hi' : ¬ i + 1 < (E.legs ()).length := by rw [hl, List.length_map]; exact hi
    rw [fuseAt, dif_neg hi, fuseAt, dif_neg hi']
    exact ⟨f, g, hgraph, hlegs⟩

/-- The action of a word in the exchanges of neighbouring legs is compatible with the
identifications of diagrams on a directed line. -/
theorem iso_actWord {D E : TangleDiagram Unit} (h : Iso (fun _ => SiteKind.interval) D E)
    (w : List ℕ) : Iso (fun _ => SiteKind.interval) (D.actWord w) (E.actWord w) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact iso_swapAt ih i

end TangleDiagram

end Jacobi
