/-
The value of the cycle of Piccirillo's knot at an alternating colouring.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Pieces

/-!
# The value of the cycle of Piccirillo's knot at an alternating colouring

At the state that smooths every negative crossing to `1`, some colouring gives the two points of
every crossing different colours.  The values of all nodes there are computed.

* `Knot.PiccirilloCycle.value108_witness_ne_zero`: the value of the whole diagram is not zero.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The negative crossings as a mask. -/
def witnessState (i : ℕ) : Bool := bit 0x785d132684a838 i

/-- The colours of the points that alternate at every crossing. -/
def witnessColouring (x : Fin 110) : Bool := bit 0x2a9a66aaa66a59a9a9aa99999aa6 x.val

/-- The values of node 3 at the witness. -/
def values3 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 0, 1⟩, .zero]

/-- The table of node 3 holds its values. -/
theorem value3_witness : ∀ g < layer3.checked,
    (tableValue values3 g).toComplex = value3 g witnessState witnessColouring :=
  toComplex_tableValue isPiece1 isPiece2 structure3 (oa := 1) (ob := 0)
    (wa := (leafAt 42 witnessState)) (wb := (leafAt 41 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 42 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 41 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 6 at the witness. -/
def values6 : List SurdInt :=
  [⟨0, 0, 1, 0⟩, .zero, .zero, .zero]

/-- The table of node 6 holds its values. -/
theorem value6_witness : ∀ g < layer6.checked,
    (tableValue values6 g).toComplex = value6 g witnessState witnessColouring :=
  toComplex_tableValue isPiece4 isPiece5 structure6 (oa := 0) (ob := 0)
    (wa := (leafAt 7 witnessState)) (wb := (leafAt 6 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 7 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 6 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 7 at the witness. -/
def values7 : List SurdInt :=
  [.zero, .zero, ⟨-4, 0, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 7 holds its values. -/
theorem value7_witness : ∀ g < layer7.checked,
    (tableValue values7 g).toComplex = value7 g witnessState witnessColouring :=
  toComplex_tableValue isPiece3 isPiece6 structure7 (oa := 1) (ob := 0)
    (wa := (tableValue values3)) (wb := (tableValue values6))
    (by decide +kernel) (by decide +kernel) value3_witness
    value6_witness (by decide +kernel)

/-- The values of node 10 at the witness. -/
def values10 : List SurdInt :=
  [.zero, ⟨0, 0, 1, 0⟩, .zero, .zero]

/-- The table of node 10 holds its values. -/
theorem value10_witness : ∀ g < layer10.checked,
    (tableValue values10 g).toComplex = value10 g witnessState witnessColouring :=
  toComplex_tableValue isPiece8 isPiece9 structure10 (oa := 0) (ob := 1)
    (wa := (leafAt 9 witnessState)) (wb := (leafAt 40 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 9 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 40 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 13 at the witness. -/
def values13 : List SurdInt :=
  [⟨0, 0, 2, 0⟩, .zero, .zero]

/-- The table of node 13 holds its values. -/
theorem value13_witness : ∀ g < layer13.checked,
    (tableValue values13 g).toComplex = value13 g witnessState witnessColouring :=
  toComplex_tableValue isPiece11 isPiece12 structure13 (oa := 0) (ob := 0)
    (wa := (leafAt 31 witnessState)) (wb := (leafAt 8 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 31 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 8 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 14 at the witness. -/
def values14 : List SurdInt :=
  [.zero, ⟨0, 0, 0, 4⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 14 holds its values. -/
theorem value14_witness : ∀ g < layer14.checked,
    (tableValue values14 g).toComplex = value14 g witnessState witnessColouring :=
  toComplex_tableValue isPiece10 isPiece13 structure14 (oa := 1) (ob := 0)
    (wa := (tableValue values10)) (wb := (tableValue values13))
    (by decide +kernel) (by decide +kernel) value10_witness
    value13_witness (by decide +kernel)

/-- The values of node 15 at the witness. -/
def values15 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, ⟨0, -128, 0, 0⟩,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero]

/-- The table of node 15 holds its values. -/
theorem value15_witness : ∀ g < layer15.checked,
    (tableValue values15 g).toComplex = value15 g witnessState witnessColouring :=
  toComplex_tableValue isPiece7 isPiece14 structure15 (oa := 1) (ob := 1)
    (wa := (tableValue values7)) (wb := (tableValue values14))
    (by decide +kernel) (by decide +kernel) value7_witness
    value14_witness (by decide +kernel)

/-- The values of node 16 at the witness. -/
def values16 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  ⟨256, 0, 0, 0⟩, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 16 holds its values. -/
theorem value16_witness : ∀ g < layer16.checked,
    (tableValue values16 g).toComplex = value16 g witnessState witnessColouring :=
  toComplex_tableValue isPiece0 isPiece15 structure16 (oa := 1) (ob := 2)
    (wa := (leafAt 52 witnessState)) (wb := (tableValue values15))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 52 witnessState witnessColouring g)
    value15_witness (by decide +kernel)

/-- The values of node 19 at the witness. -/
def values19 : List SurdInt :=
  [.zero, .zero, .zero, ⟨0, 0, 1, 0⟩]

/-- The table of node 19 holds its values. -/
theorem value19_witness : ∀ g < layer19.checked,
    (tableValue values19 g).toComplex = value19 g witnessState witnessColouring :=
  toComplex_tableValue isPiece17 isPiece18 structure19 (oa := 1) (ob := 1)
    (wa := (leafAt 32 witnessState)) (wb := (leafAt 33 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 32 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 33 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 20 at the witness. -/
def values20 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, ⟨-1024, 0, 0, 0⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 20 holds its values. -/
theorem value20_witness : ∀ g < layer20.checked,
    (tableValue values20 g).toComplex = value20 g witnessState witnessColouring :=
  toComplex_tableValue isPiece16 isPiece19 structure20 (oa := 3) (ob := 2)
    (wa := (tableValue values16)) (wb := (tableValue values19))
    (by decide +kernel) (by decide +kernel) value16_witness
    value19_witness (by decide +kernel)

/-- The values of node 24 at the witness. -/
def values24 : List SurdInt :=
  [⟨0, 0, 0, 1⟩, .zero, .zero, .zero]

/-- The table of node 24 holds its values. -/
theorem value24_witness : ∀ g < layer24.checked,
    (tableValue values24 g).toComplex = value24 g witnessState witnessColouring :=
  toComplex_tableValue isPiece22 isPiece23 structure24 (oa := 0) (ob := 0)
    (wa := (leafAt 19 witnessState)) (wb := (leafAt 20 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 19 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 20 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 25 at the witness. -/
def values25 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  ⟨0, 2, 0, 0⟩, .zero, .zero, .zero]

/-- The table of node 25 holds its values. -/
theorem value25_witness : ∀ g < layer25.checked,
    (tableValue values25 g).toComplex = value25 g witnessState witnessColouring :=
  toComplex_tableValue isPiece21 isPiece24 structure25 (oa := 1) (ob := 0)
    (wa := (leafAt 18 witnessState)) (wb := (tableValue values24))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 18 witnessState witnessColouring g)
    value24_witness (by decide +kernel)

/-- The values of node 29 at the witness. -/
def values29 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 1, 0⟩, .zero]

/-- The table of node 29 holds its values. -/
theorem value29_witness : ∀ g < layer29.checked,
    (tableValue values29 g).toComplex = value29 g witnessState witnessColouring :=
  toComplex_tableValue isPiece27 isPiece28 structure29 (oa := 1) (ob := 0)
    (wa := (leafAt 5 witnessState)) (wb := (leafAt 34 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 5 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 34 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 30 at the witness. -/
def values30 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 1, 0⟩, .zero,
  .zero, .zero, .zero]

/-- The table of node 30 holds its values. -/
theorem value30_witness : ∀ g < layer30.checked,
    (tableValue values30 g).toComplex = value30 g witnessState witnessColouring :=
  toComplex_tableValue isPiece26 isPiece29 structure30 (oa := 0) (ob := 1)
    (wa := (leafAt 21 witnessState)) (wb := (tableValue values29))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 21 witnessState witnessColouring g)
    value29_witness (by decide +kernel)

/-- The values of node 31 at the witness. -/
def values31 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  ⟨0, 0, 0, -8⟩, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 31 holds its values. -/
theorem value31_witness : ∀ g < layer31.checked,
    (tableValue values31 g).toComplex = value31 g witnessState witnessColouring :=
  toComplex_tableValue isPiece25 isPiece30 structure31 (oa := 1) (ob := 1)
    (wa := (tableValue values25)) (wb := (tableValue values30))
    (by decide +kernel) (by decide +kernel) value25_witness
    value30_witness (by decide +kernel)

/-- The values of node 32 at the witness. -/
def values32 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, ⟨0, 0, 32768, 0⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 32 holds its values. -/
theorem value32_witness : ∀ g < layer32.checked,
    (tableValue values32 g).toComplex = value32 g witnessState witnessColouring :=
  toComplex_tableValue isPiece20 isPiece31 structure32 (oa := 5) (ob := 2)
    (wa := (tableValue values20)) (wb := (tableValue values31))
    (by decide +kernel) (by decide +kernel) value20_witness
    value31_witness (by decide +kernel)

/-- The values of node 35 at the witness. -/
def values35 : List SurdInt :=
  [⟨0, 0, 2, 0⟩, .zero, .zero]

/-- The table of node 35 holds its values. -/
theorem value35_witness : ∀ g < layer35.checked,
    (tableValue values35 g).toComplex = value35 g witnessState witnessColouring :=
  toComplex_tableValue isPiece33 isPiece34 structure35 (oa := 0) (ob := 0)
    (wa := (leafAt 39 witnessState)) (wb := (leafAt 22 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 39 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 22 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 38 at the witness. -/
def values38 : List SurdInt :=
  [.zero, ⟨0, 0, 1, 0⟩, .zero, .zero]

/-- The table of node 38 holds its values. -/
theorem value38_witness : ∀ g < layer38.checked,
    (tableValue values38 g).toComplex = value38 g witnessState witnessColouring :=
  toComplex_tableValue isPiece36 isPiece37 structure38 (oa := 0) (ob := 1)
    (wa := (leafAt 10 witnessState)) (wb := (leafAt 11 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 10 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 11 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 39 at the witness. -/
def values39 : List SurdInt :=
  [⟨-8, 0, 0, 0⟩, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 39 holds its values. -/
theorem value39_witness : ∀ g < layer39.checked,
    (tableValue values39 g).toComplex = value39 g witnessState witnessColouring :=
  toComplex_tableValue isPiece35 isPiece38 structure39 (oa := 0) (ob := 1)
    (wa := (tableValue values35)) (wb := (tableValue values38))
    (by decide +kernel) (by decide +kernel) value35_witness
    value38_witness (by decide +kernel)

/-- The values of node 43 at the witness. -/
def values43 : List SurdInt :=
  [⟨0, 0, 0, 1⟩, .zero, .zero, .zero]

/-- The table of node 43 holds its values. -/
theorem value43_witness : ∀ g < layer43.checked,
    (tableValue values43 g).toComplex = value43 g witnessState witnessColouring :=
  toComplex_tableValue isPiece41 isPiece42 structure43 (oa := 0) (ob := 0)
    (wa := (leafAt 50 witnessState)) (wb := (leafAt 49 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 50 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 49 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 44 at the witness. -/
def values44 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  ⟨0, 2, 0, 0⟩, .zero, .zero, .zero]

/-- The table of node 44 holds its values. -/
theorem value44_witness : ∀ g < layer44.checked,
    (tableValue values44 g).toComplex = value44 g witnessState witnessColouring :=
  toComplex_tableValue isPiece40 isPiece43 structure44 (oa := 1) (ob := 0)
    (wa := (leafAt 51 witnessState)) (wb := (tableValue values43))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 51 witnessState witnessColouring g)
    value43_witness (by decide +kernel)

/-- The values of node 48 at the witness. -/
def values48 : List SurdInt :=
  [.zero, ⟨0, 0, 0, 1⟩, .zero, .zero]

/-- The table of node 48 holds its values. -/
theorem value48_witness : ∀ g < layer48.checked,
    (tableValue values48 g).toComplex = value48 g witnessState witnessColouring :=
  toComplex_tableValue isPiece46 isPiece47 structure48 (oa := 0) (ob := 1)
    (wa := (leafAt 37 witnessState)) (wb := (leafAt 23 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 37 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 23 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 49 at the witness. -/
def values49 : List SurdInt :=
  [⟨0, 0, 0, 2⟩, .zero, .zero, .zero,
  .zero]

/-- The table of node 49 holds its values. -/
theorem value49_witness : ∀ g < layer49.checked,
    (tableValue values49 g).toComplex = value49 g witnessState witnessColouring :=
  toComplex_tableValue isPiece45 isPiece48 structure49 (oa := 0) (ob := 1)
    (wa := (leafAt 38 witnessState)) (wb := (tableValue values48))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 38 witnessState witnessColouring g)
    value48_witness (by decide +kernel)

/-- The values of node 51 at the witness. -/
def values51 : List SurdInt :=
  [.zero, ⟨-4, 0, 0, 0⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 51 holds its values. -/
theorem value51_witness : ∀ g < layer51.checked,
    (tableValue values51 g).toComplex = value51 g witnessState witnessColouring :=
  toComplex_tableValue isPiece49 isPiece50 structure51 (oa := 1) (ob := 1)
    (wa := (tableValue values49)) (wb := (leafAt 36 witnessState))
    (by decide +kernel) (by decide +kernel) value49_witness
    (fun g _ =>
      toComplex_leafAt 36 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 52 at the witness. -/
def values52 : List SurdInt :=
  [.zero, .zero, ⟨0, 32, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 52 holds its values. -/
theorem value52_witness : ∀ g < layer52.checked,
    (tableValue values52 g).toComplex = value52 g witnessState witnessColouring :=
  toComplex_tableValue isPiece44 isPiece51 structure52 (oa := 1) (ob := 2)
    (wa := (tableValue values44)) (wb := (tableValue values51))
    (by decide +kernel) (by decide +kernel) value44_witness
    value51_witness (by decide +kernel)

/-- The values of node 53 at the witness. -/
def values53 : List SurdInt :=
  [.zero, .zero, ⟨1024, 0, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero]

/-- The table of node 53 holds its values. -/
theorem value53_witness : ∀ g < layer53.checked,
    (tableValue values53 g).toComplex = value53 g witnessState witnessColouring :=
  toComplex_tableValue isPiece39 isPiece52 structure53 (oa := 1) (ob := 3)
    (wa := (tableValue values39)) (wb := (tableValue values52))
    (by decide +kernel) (by decide +kernel) value39_witness
    value52_witness (by decide +kernel)

/-- The values of node 58 at the witness. -/
def values58 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 0, 1⟩, .zero]

/-- The table of node 58 holds its values. -/
theorem value58_witness : ∀ g < layer58.checked,
    (tableValue values58 g).toComplex = value58 g witnessState witnessColouring :=
  toComplex_tableValue isPiece56 isPiece57 structure58 (oa := 1) (ob := 0)
    (wa := (leafAt 29 witnessState)) (wb := (leafAt 12 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 29 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 12 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 59 at the witness. -/
def values59 : List SurdInt :=
  [⟨0, 0, -2, 0⟩, .zero, .zero, .zero,
  .zero]

/-- The table of node 59 holds its values. -/
theorem value59_witness : ∀ g < layer59.checked,
    (tableValue values59 g).toComplex = value59 g witnessState witnessColouring :=
  toComplex_tableValue isPiece55 isPiece58 structure59 (oa := 0) (ob := 1)
    (wa := (leafAt 30 witnessState)) (wb := (tableValue values58))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 30 witnessState witnessColouring g)
    value58_witness (by decide +kernel)

/-- The values of node 60 at the witness. -/
def values60 : List SurdInt :=
  [⟨-4, 0, 0, 0⟩, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 60 holds its values. -/
theorem value60_witness : ∀ g < layer60.checked,
    (tableValue values60 g).toComplex = value60 g witnessState witnessColouring :=
  toComplex_tableValue isPiece54 isPiece59 structure60 (oa := 0) (ob := 1)
    (wa := (leafAt 24 witnessState)) (wb := (tableValue values59))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 24 witnessState witnessColouring g)
    value59_witness (by decide +kernel)

/-- The values of node 61 at the witness. -/
def values61 : List SurdInt :=
  [.zero, .zero, ⟨0, 16384, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero]

/-- The table of node 61 holds its values. -/
theorem value61_witness : ∀ g < layer61.checked,
    (tableValue values61 g).toComplex = value61 g witnessState witnessColouring :=
  toComplex_tableValue isPiece53 isPiece60 structure61 (oa := 4) (ob := 1)
    (wa := (tableValue values53)) (wb := (tableValue values60))
    (by decide +kernel) (by decide +kernel) value53_witness
    value60_witness (by decide +kernel)

/-- The values of node 62 at the witness. -/
def values62 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, ⟨0, 0, 0, 4294967296⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 62 holds its values. -/
theorem value62_witness : ∀ g < layer62.checked,
    (tableValue values62 g).toComplex = value62 g witnessState witnessColouring :=
  toComplex_tableValue isPiece32 isPiece61 structure62 (oa := 7) (ob := 5)
    (wa := (tableValue values32)) (wb := (tableValue values61))
    (by decide +kernel) (by decide +kernel) value32_witness
    value61_witness (by decide +kernel)

/-- The values of node 65 at the witness. -/
def values65 : List SurdInt :=
  [.zero, .zero, .zero, ⟨0, 0, 0, 1⟩]

/-- The table of node 65 holds its values. -/
theorem value65_witness : ∀ g < layer65.checked,
    (tableValue values65 g).toComplex = value65 g witnessState witnessColouring :=
  toComplex_tableValue isPiece63 isPiece64 structure65 (oa := 1) (ob := 1)
    (wa := (leafAt 53 witnessState)) (wb := (leafAt 43 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 53 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 43 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 69 at the witness. -/
def values69 : List SurdInt :=
  [⟨0, 0, 2, 0⟩, .zero, .zero]

/-- The table of node 69 holds its values. -/
theorem value69_witness : ∀ g < layer69.checked,
    (tableValue values69 g).toComplex = value69 g witnessState witnessColouring :=
  toComplex_tableValue isPiece67 isPiece68 structure69 (oa := 0) (ob := 0)
    (wa := (leafAt 1 witnessState)) (wb := (leafAt 35 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 1 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 35 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 70 at the witness. -/
def values70 : List SurdInt :=
  [⟨0, 4, 0, 0⟩, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 70 holds its values. -/
theorem value70_witness : ∀ g < layer70.checked,
    (tableValue values70 g).toComplex = value70 g witnessState witnessColouring :=
  toComplex_tableValue isPiece66 isPiece69 structure70 (oa := 0) (ob := 0)
    (wa := (leafAt 17 witnessState)) (wb := (tableValue values69))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 17 witnessState witnessColouring g)
    value69_witness (by decide +kernel)

/-- The values of node 71 at the witness. -/
def values71 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, ⟨-8, 0, 0, 0⟩, .zero,
  .zero, .zero, .zero]

/-- The table of node 71 holds its values. -/
theorem value71_witness : ∀ g < layer71.checked,
    (tableValue values71 g).toComplex = value71 g witnessState witnessColouring :=
  toComplex_tableValue isPiece65 isPiece70 structure71 (oa := 2) (ob := 0)
    (wa := (tableValue values65)) (wb := (tableValue values70))
    (by decide +kernel) (by decide +kernel) value65_witness
    value70_witness (by decide +kernel)

/-- The values of node 75 at the witness. -/
def values75 : List SurdInt :=
  [⟨0, 0, 0, -2⟩, .zero, .zero]

/-- The table of node 75 holds its values. -/
theorem value75_witness : ∀ g < layer75.checked,
    (tableValue values75 g).toComplex = value75 g witnessState witnessColouring :=
  toComplex_tableValue isPiece73 isPiece74 structure75 (oa := 0) (ob := 0)
    (wa := (leafAt 2 witnessState)) (wb := (leafAt 48 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 2 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 48 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 76 at the witness. -/
def values76 : List SurdInt :=
  [.zero, .zero, .zero, ⟨0, -4, 0, 0⟩,
  .zero, .zero]

/-- The table of node 76 holds its values. -/
theorem value76_witness : ∀ g < layer76.checked,
    (tableValue values76 g).toComplex = value76 g witnessState witnessColouring :=
  toComplex_tableValue isPiece72 isPiece75 structure76 (oa := 1) (ob := 0)
    (wa := (leafAt 4 witnessState)) (wb := (tableValue values75))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 4 witnessState witnessColouring g)
    value75_witness (by decide +kernel)

/-- The values of node 80 at the witness. -/
def values80 : List SurdInt :=
  [.zero, .zero, ⟨0, 2, 0, 0⟩]

/-- The table of node 80 holds its values. -/
theorem value80_witness : ∀ g < layer80.checked,
    (tableValue values80 g).toComplex = value80 g witnessState witnessColouring :=
  toComplex_tableValue isPiece78 isPiece79 structure80 (oa := 1) (ob := 1)
    (wa := (leafAt 3 witnessState)) (wb := (leafAt 13 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 3 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 13 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 81 at the witness. -/
def values81 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, -2, 0⟩, .zero,
  .zero, .zero]

/-- The table of node 81 holds its values. -/
theorem value81_witness : ∀ g < layer81.checked,
    (tableValue values81 g).toComplex = value81 g witnessState witnessColouring :=
  toComplex_tableValue isPiece77 isPiece80 structure81 (oa := 0) (ob := 2)
    (wa := (leafAt 47 witnessState)) (wb := (tableValue values80))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 47 witnessState witnessColouring g)
    value80_witness (by decide +kernel)

/-- The values of node 82 at the witness. -/
def values82 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, ⟨0, 32, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 82 holds its values. -/
theorem value82_witness : ∀ g < layer82.checked,
    (tableValue values82 g).toComplex = value82 g witnessState witnessColouring :=
  toComplex_tableValue isPiece76 isPiece81 structure82 (oa := 1) (ob := 2)
    (wa := (tableValue values76)) (wb := (tableValue values81))
    (by decide +kernel) (by decide +kernel) value76_witness
    value81_witness (by decide +kernel)

/-- The values of node 85 at the witness. -/
def values85 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 0, 1⟩, .zero]

/-- The table of node 85 holds its values. -/
theorem value85_witness : ∀ g < layer85.checked,
    (tableValue values85 g).toComplex = value85 g witnessState witnessColouring :=
  toComplex_tableValue isPiece83 isPiece84 structure85 (oa := 1) (ob := 0)
    (wa := (leafAt 46 witnessState)) (wb := (leafAt 14 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 46 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 14 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 88 at the witness. -/
def values88 : List SurdInt :=
  [.zero, ⟨0, 0, 0, 1⟩, .zero, .zero]

/-- The table of node 88 holds its values. -/
theorem value88_witness : ∀ g < layer88.checked,
    (tableValue values88 g).toComplex = value88 g witnessState witnessColouring :=
  toComplex_tableValue isPiece86 isPiece87 structure88 (oa := 0) (ob := 1)
    (wa := (leafAt 45 witnessState)) (wb := (leafAt 15 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 45 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 15 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 89 at the witness. -/
def values89 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, ⟨-4, 0, 0, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 89 holds its values. -/
theorem value89_witness : ∀ g < layer89.checked,
    (tableValue values89 g).toComplex = value89 g witnessState witnessColouring :=
  toComplex_tableValue isPiece85 isPiece88 structure89 (oa := 1) (ob := 1)
    (wa := (tableValue values85)) (wb := (tableValue values88))
    (by decide +kernel) (by decide +kernel) value85_witness
    value88_witness (by decide +kernel)

/-- The values of node 92 at the witness. -/
def values92 : List SurdInt :=
  [.zero, ⟨0, 0, 1, 0⟩, .zero, .zero]

/-- The table of node 92 holds its values. -/
theorem value92_witness : ∀ g < layer92.checked,
    (tableValue values92 g).toComplex = value92 g witnessState witnessColouring :=
  toComplex_tableValue isPiece90 isPiece91 structure92 (oa := 0) (ob := 1)
    (wa := (leafAt 28 witnessState)) (wb := (leafAt 25 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 28 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 25 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 95 at the witness. -/
def values95 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 1, 0⟩, .zero]

/-- The table of node 95 holds its values. -/
theorem value95_witness : ∀ g < layer95.checked,
    (tableValue values95 g).toComplex = value95 g witnessState witnessColouring :=
  toComplex_tableValue isPiece93 isPiece94 structure95 (oa := 1) (ob := 0)
    (wa := (leafAt 54 witnessState)) (wb := (leafAt 0 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 54 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 0 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 98 at the witness. -/
def values98 : List SurdInt :=
  [.zero, ⟨0, 0, 1, 0⟩, .zero, .zero]

/-- The table of node 98 holds its values. -/
theorem value98_witness : ∀ g < layer98.checked,
    (tableValue values98 g).toComplex = value98 g witnessState witnessColouring :=
  toComplex_tableValue isPiece96 isPiece97 structure98 (oa := 0) (ob := 1)
    (wa := (leafAt 16 witnessState)) (wb := (leafAt 44 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 16 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 44 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 101 at the witness. -/
def values101 : List SurdInt :=
  [.zero, .zero, ⟨0, 0, 1, 0⟩, .zero]

/-- The table of node 101 holds its values. -/
theorem value101_witness : ∀ g < layer101.checked,
    (tableValue values101 g).toComplex = value101 g witnessState witnessColouring :=
  toComplex_tableValue isPiece99 isPiece100 structure101 (oa := 1) (ob := 0)
    (wa := (leafAt 26 witnessState)) (wb := (leafAt 27 witnessState))
    (by decide +kernel) (by decide +kernel) (fun g _ =>
      toComplex_leafAt 26 witnessState witnessColouring g)
    (fun g _ =>
      toComplex_leafAt 27 witnessState witnessColouring g) (by decide +kernel)

/-- The values of node 102 at the witness. -/
def values102 : List SurdInt :=
  [.zero, .zero, .zero, ⟨-4, 0, 0, 0⟩,
  .zero, .zero, .zero, .zero,
  .zero]

/-- The table of node 102 holds its values. -/
theorem value102_witness : ∀ g < layer102.checked,
    (tableValue values102 g).toComplex = value102 g witnessState witnessColouring :=
  toComplex_tableValue isPiece98 isPiece101 structure102 (oa := 1) (ob := 1)
    (wa := (tableValue values98)) (wb := (tableValue values101))
    (by decide +kernel) (by decide +kernel) value98_witness
    value101_witness (by decide +kernel)

/-- The values of node 103 at the witness. -/
def values103 : List SurdInt :=
  [.zero, .zero, .zero, ⟨0, 0, 0, -8⟩,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero]

/-- The table of node 103 holds its values. -/
theorem value103_witness : ∀ g < layer103.checked,
    (tableValue values103 g).toComplex = value103 g witnessState witnessColouring :=
  toComplex_tableValue isPiece95 isPiece102 structure103 (oa := 1) (ob := 2)
    (wa := (tableValue values95)) (wb := (tableValue values102))
    (by decide +kernel) (by decide +kernel) value95_witness
    value102_witness (by decide +kernel)

/-- The values of node 104 at the witness. -/
def values104 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, ⟨0, 0, -32, 0⟩,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 104 holds its values. -/
theorem value104_witness : ∀ g < layer104.checked,
    (tableValue values104 g).toComplex = value104 g witnessState witnessColouring :=
  toComplex_tableValue isPiece92 isPiece103 structure104 (oa := 1) (ob := 3)
    (wa := (tableValue values92)) (wb := (tableValue values103))
    (by decide +kernel) (by decide +kernel) value92_witness
    value103_witness (by decide +kernel)

/-- The values of node 105 at the witness. -/
def values105 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, ⟨0, 0, 0, -512⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  ⟨0, 0, 0, -512⟩, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero]

/-- The table of node 105 holds its values. -/
theorem value105_witness : ∀ g < layer105.checked,
    (tableValue values105 g).toComplex = value105 g witnessState witnessColouring :=
  toComplex_tableValue isPiece89 isPiece104 structure105 (oa := 2) (ob := 4)
    (wa := (tableValue values89)) (wb := (tableValue values104))
    (by decide +kernel) (by decide +kernel) value89_witness
    value104_witness (by decide +kernel)

/-- The values of node 106 at the witness. -/
def values106 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, ⟨0, 0, -32768, 0⟩, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, ⟨0, 0, 0, -32768⟩, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero]

/-- The table of node 106 holds its values. -/
theorem value106_witness : ∀ g < layer106.checked,
    (tableValue values106 g).toComplex = value106 g witnessState witnessColouring :=
  toComplex_tableValue isPiece82 isPiece105 structure106 (oa := 3) (ob := 6)
    (wa := (tableValue values82)) (wb := (tableValue values105))
    (by decide +kernel) (by decide +kernel) value82_witness
    value105_witness (by decide +kernel)

/-- The values of node 107 at the witness. -/
def values107 : List SurdInt :=
  [.zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, ⟨2097152, 0, 0, 0⟩,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero,
  .zero, .zero, .zero, .zero]

/-- The table of node 107 holds its values. -/
theorem value107_witness : ∀ g < layer107.checked,
    (tableValue values107 g).toComplex = value107 g witnessState witnessColouring :=
  toComplex_tableValue isPiece71 isPiece106 structure107 (oa := 2) (ob := 9)
    (wa := (tableValue values71)) (wb := (tableValue values106))
    (by decide +kernel) (by decide +kernel) value71_witness
    value106_witness (by decide +kernel)

/-- The values of node 108 at the witness. -/
def values108 : List SurdInt :=
  [⟨0, -576460752303423488, 0, 0⟩]

/-- The table of node 108 holds its values. -/
theorem value108_witness : ∀ g < layer108.checked,
    (tableValue values108 g).toComplex = value108 g witnessState witnessColouring :=
  toComplex_tableValue isPiece62 isPiece107 structure108 (oa := 12) (ob := 11)
    (wa := (tableValue values62)) (wb := (tableValue values107))
    (by decide +kernel) (by decide +kernel) value62_witness
    value107_witness (by decide +kernel)

/-- The value of the whole diagram at the witness is not zero. -/
theorem value108_witness_ne_zero : value108 0 witnessState witnessColouring ≠ 0 := by
  rw [← value108_witness 0 (by decide +kernel)]
  exact SurdInt.toComplex_ne_zero (by decide +kernel)

end PiccirilloCycle

end Knot
