/-
The birth and the death of a circle on the canonical classes of Lee homology, in terms of the
colours of the arcs.
-/
import Canon.Lemmas.Lee.Birth
import Canon.Lemmas.Lee.Colour

/-!
# Births and deaths as steps between numbered diagrams

The maps of Lee homology given by the birth and by the death of a circle
(`KhovanovB.addLoopIncl`, `KhovanovB.addLoopProj`) in terms of the colours of the arcs: the entry
of the map at two canonical classes is nonzero exactly when the two alternating enhanced states
give the same colour to every arc of `D`, seen in `D` and in `D.addLoop`
(`KhovanovB.leeCoordEquiv_addLoopIncl_ne_zero_iff`,
`KhovanovB.leeCoordEquiv_addLoopProj_ne_zero_iff`); and the maps shift the filtration of Lee
homology by one.
-/

namespace Diagram.PD

/-- An arc of `D` as an arc of `D.addLoop`: the arcs between crossings are the same, and the
components without crossings of `D` come first among those of `D.addLoop`. -/
def addLoopEdge (D : PD) : D.Edge → D.addLoop.Edge :=
  Sum.elim (fun q => Sum.inl q) (fun l => Sum.inr l.castSucc)

end Diagram.PD

namespace KhovanovB

open Diagram

variable {D : PD}

/-- Forgetting the added circle keeps the colours of the arcs of `D`. -/
theorem EnhancedState.colour_removeLoop (S : EnhancedState D.addLoop) (e : D.Edge) :
    S.removeLoop.colour e = S.colour (D.addLoopEdge e) := by
  induction e using D.edge_cases with
  | dart d => exact S.removeLoop_label_dartCircle d
  | loop l => rfl

/-- Two alternating enhanced states of `D` and of `D.addLoop` give the same colours to the arcs
of `D` exactly when the first is the second with the added circle forgotten. -/
theorem colourRel_addLoopEdge_iff (x : {x : EnhancedState D // x.IsAlternating})
    (Y : {Y : EnhancedState D.addLoop // Y.IsAlternating}) :
    ColourRel (fun e e' => e' = D.addLoopEdge e) x Y ↔ Y.1.removeLoop = x.1 := by
  constructor
  · intro h
    refine EnhancedState.IsAlternating.eq_of_colour_eq
      ((EnhancedState.isAlternating_removeLoop_iff Y.1).2 Y.2) x.2 fun e => ?_
    rw [EnhancedState.colour_removeLoop]
    exact (h e _ rfl).symm
  · rintro h e e' rfl
    rw [← h, EnhancedState.colour_removeLoop]

/-- The same with the two diagrams exchanged. -/
theorem colourRel_addLoopEdge_iff' (Y : {Y : EnhancedState D.addLoop // Y.IsAlternating})
    (x : {x : EnhancedState D // x.IsAlternating}) :
    ColourRel (fun e' e => e' = D.addLoopEdge e) Y x ↔ Y.1.removeLoop = x.1 := by
  rw [← colourRel_addLoopEdge_iff]
  exact ⟨fun h e e' hee => (h e' e hee).symm, fun h e' e hee => (h e e' hee).symm⟩

/-- **The birth of a circle on canonical classes.**  The map of Lee homology that adds a circle
with the label `ℓ` has a nonzero entry at the canonical classes of `x` and `Y` exactly when `x`
and `Y` give the same colours to the arcs of `D`. -/
theorem leeCoordEquiv_addLoopIncl_ne_zero_iff (h : D.IsPlanar) (h' : D.addLoop.IsPlanar)
    (ℓ : Bool) (x : {x : EnhancedState D // x.IsAlternating})
    (Y : {Y : EnhancedState D.addLoop // Y.IsAlternating}) :
    leeCoordEquiv h' (leeHomologyMap (addLoopIncl D ℓ) (addLoopIncl_comp_leeDifferential ℓ)
      (leeCanonical h x)) Y ≠ 0 ↔ ColourRel (fun e e' => e' = D.addLoopEdge e) x Y := by
  rw [leeCoordEquiv_homologyMap_leeCanonical h h', leeCoord_addLoopIncl_leeCanonicalCycle,
    colourRel_addLoopEdge_iff]
  by_cases hY : Y.1.removeLoop = x.1
  · rw [if_pos hY]
    exact iff_of_true (LeeCube.sg_ne_zero _) hY
  · rw [if_neg hY]
    exact iff_of_false (fun h0 => h0 rfl) hY

/-- **The death of a circle on canonical classes.**  The map of Lee homology that takes the part
with the label `ℓ` on the added circle has a nonzero entry at the canonical classes of `Y` and
`x` exactly when `Y` and `x` give the same colours to the arcs of `D`. -/
theorem leeCoordEquiv_addLoopProj_ne_zero_iff (h : D.IsPlanar) (h' : D.addLoop.IsPlanar)
    (ℓ : Bool) (Y : {Y : EnhancedState D.addLoop // Y.IsAlternating})
    (x : {x : EnhancedState D // x.IsAlternating}) :
    leeCoordEquiv h (leeHomologyMap (addLoopProj D ℓ) (addLoopProj_comp_leeDifferential ℓ)
      (leeCanonical h' Y)) x ≠ 0 ↔ ColourRel (fun e' e => e' = D.addLoopEdge e) Y x := by
  rw [leeCoordEquiv_homologyMap_leeCanonical h' h, leeCoord_addLoopProj_leeCanonicalCycle,
    colourRel_addLoopEdge_iff']
  by_cases hY : Y.1.removeLoop = x.1
  · rw [if_pos hY]
    exact iff_of_true (div_ne_zero (LeeCube.sg_ne_zero _) (by norm_num)) hY
  · rw [if_neg hY]
    exact iff_of_false (fun h0 => h0 rfl) hY

/-- **The birth of a circle shifts the filtration of Lee homology by one.** -/
theorem leeHomologyMap_addLoopIncl_mem_leeFiltration (o : D.Orientation)
    (o' : D.addLoop.Orientation) (ho : o'.out = o.out) {n : ℤ} {v : LeeHomology D}
    (hv : v ∈ leeFiltration D o n) :
    leeHomologyMap (addLoopIncl D false) (addLoopIncl_comp_leeDifferential false) v ∈
      leeFiltration D.addLoop o' (n + 1) :=
  FilteredComplex.homologyMap_mem_inducedFiltration (addLoopIncl_comp_leeDifferential false)
    (fun _ hf => addLoopIncl_mem_qFiltration o o' ho false hf) hv

/-- **The death of a circle shifts the filtration of Lee homology by one.** -/
theorem leeHomologyMap_addLoopProj_mem_leeFiltration (o : D.Orientation)
    (o' : D.addLoop.Orientation) (ho : o'.out = o.out) {n : ℤ} {v : LeeHomology D.addLoop}
    (hv : v ∈ leeFiltration D.addLoop o' n) :
    leeHomologyMap (addLoopProj D true) (addLoopProj_comp_leeDifferential true) v ∈
      leeFiltration D o (n + 1) :=
  FilteredComplex.homologyMap_mem_inducedFiltration (addLoopProj_comp_leeDifferential true)
    (fun _ hf => addLoopProj_mem_qFiltration o o' ho true hf) hv

end KhovanovB
