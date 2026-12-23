/-
A labelled state of the diagram of `J` that tells its two discs apart, as codes.
-/
import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.BallSurface.Proofs.Khovanov.DotCode
import Canon.Knot.BallSurface.Proofs.Khovanov.FaceBands
import Canon.Knot.BallSurface.Proofs.Khovanov.SaddleCode

/-!
# The cycle that tells the two discs of `J` apart

One labelled state of the diagram of `J` is a cycle: each crossing with the `0`-smoothing joins
two circles labelled `x`.  The band `b'` joins two circles labelled `x` and sends it to zero, the
band `b` cuts a circle labelled `x`.  All of it is checked on numbers.

## Main results

* `FurtherProofs.HaydenSundberg.khovanovDifferential_discCycle`.
* `FurtherProofs.HaydenSundberg.saddleChains_discCycle`.
* `FurtherProofs.HaydenSundberg.pointDot_discImage_mem_range`.
-/

noncomputable section

open Canon Canon.LinkHomology
open FarFloer.HaydenSundberg
open Knot.HaydenSundberg (knotCode)

namespace FurtherProofs.HaydenSundberg

/-- The diagram of `J`, with the slot `0` of each crossing at the incoming lower end. -/
abbrev discDiagram : LinkDiagram := knotCode.1.toLinkDiagram knotCode.2

/-- The slots at which the edges cut by the band moves leave, on the first side of the band. -/
def discSlot : Fin 2 → Fin discDiagram.numCrossings × Fin 4 :=
  ![((3 : Fin 17), 3), ((15 : Fin 17), 2)]

/-- The slots at which the edges cut by the band moves leave, on the second side of the band. -/
def discSlot' : Fin 2 → Fin discDiagram.numCrossings × Fin 4 :=
  ![((11 : Fin 17), 3), ((7 : Fin 17), 2)]

/-- The knot leaves its crossing at the slots on the first side of the bands. -/
theorem isOutgoing_discSlot : ∀ i, discDiagram.isOutgoing (discSlot i) = true := by
  decide +kernel

/-- The knot leaves its crossing at the slots on the second side of the bands. -/
theorem isOutgoing_discSlot' : ∀ i, discDiagram.isOutgoing (discSlot' i) = true := by
  decide +kernel

/-- The two sides of a band are at different slots. -/
theorem discSlot_ne : ∀ i, discSlot i ≠ discSlot' i := by
  decide +kernel

/-- The two sides of a band lie at one face. -/
theorem canBand_disc : ∀ i, discDiagram.CanBand (discSlot i) (discSlot' i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    refine canBand_of_iterate_right 2 ?_ ?_ <;> decide +kernel

/-- The band of the band move number `i`. -/
abbrev discBand (i : Fin 2) : discDiagram.SaddleBand :=
  .betweenEdges (discSlot i) (discSlot' i) (isOutgoing_discSlot i) (isOutgoing_discSlot' i)
    (discSlot_ne i) (canBand_disc i)

/-- The packed edges of the diagram. -/
def discEdges : ℕ :=
  11483701389517391571097208926509769031412658994338550436357799106830949667172787373482916183367731695525715221829886049385505412059304221784268592808919988803412273

/-- The packed edges after the band moves. -/
def discEdges' : Fin 2 → ℕ :=
  ![11483701387841415579854384289063015906636928228398704458009200624713969606695048917998102317869843891945786703066227437879239205659537273338727522230341872291094833,
    11483701389523938352313001210249795410806314192642983720743453059256645403395164715674392604360352481415608467317079170421894153861161476409315622042921298967339313]

/-- The cycle: one labelled state. -/
def discCycle : List (Code × ℤ) := [((74156, 110680464442257334272), 1)]

set_option maxRecDepth 100000 in
/-- The packed edges are those of the diagram. -/
theorem readsEdges_discEdges : ReadsEdges discDiagram.toUnorientedDiagram discEdges := by
  unfold ReadsEdges
  decide +kernel

set_option maxRecDepth 100000 in
/-- The packed edges after the band moves are those of the diagrams after the saddles. -/
theorem readsEdges_discEdges' : ∀ i,
    ReadsEdges (discDiagram.saddle (discBand i)).toUnorientedDiagram (discEdges' i) := by
  unfold ReadsEdges
  decide +kernel

variable (R : Type*) [CommRing R]

/-- **The state is a cycle.** -/
theorem khovanovDifferential_discCycle :
    khovanovDifferential R discDiagram
      (codeChain R discDiagram.toUnorientedDiagram discCycle) = 0 := by
  rw [khovanovDifferential_codeChain_eq readsEdges_discEdges (T := []) (by decide +kernel)]
  exact codeChain_eq_zero rfl

/-- **The two bands on the cycle**: the first one keeps the state, the second one kills it. -/
theorem saddleChains_discCycle : ∀ i,
    saddleChains (D := discDiagram) R 0 0 (discBand i)
        (codeChain R discDiagram.toUnorientedDiagram discCycle) =
      codeChain R (discDiagram.saddle (discBand i)).toUnorientedDiagram
        (if i = 0 then discCycle else []) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact saddleChains_codeChain readsEdges_discEdges (readsEdges_discEdges' 0) (by decide +kernel)
  · exact saddleChains_codeChain readsEdges_discEdges (readsEdges_discEdges' 1) (by decide +kernel)

/-- **Every dot sends the image under the first band to a boundary.** -/
theorem pointDot_discImage_mem_range
    (q : MarkedPoint (discDiagram.saddle (discBand 0)).toUnorientedDiagram) :
    pointDot R (discDiagram.saddle (discBand 0)) q
        (codeChain R (discDiagram.saddle (discBand 0)).toUnorientedDiagram discCycle) ∈
      LinearMap.range (khovanovDifferential R (discDiagram.saddle (discBand 0))) := by
  have key : ∀ p < 68, (dotTerms (discEdges' 0) 17 0 p discCycle).any (fun L =>
      [[], [((74148, 0), -1)]].any fun u => (differentialTerms (discEdges' 0) 17 0 u).any fun L' =>
        sumsToZero (L' ++ L.map fun v => (v.1, -v.2))) = true := by
    decide +kernel
  have h := key (pointIndex q) (pointIndex_lt q)
  simp only [Option.any_eq_true, List.any_eq_true] at h
  obtain ⟨L, hL, u, -, hu⟩ := h
  refine ⟨codeChain R _ u, ?_⟩
  rw [pointDot_codeChain (readsEdges_discEdges' 0) q hL]
  exact khovanovDifferential_codeChain_eq (readsEdges_discEdges' 0)
    ((Option.any_eq_true _ _).2 hu)

end FurtherProofs.HaydenSundberg

end
