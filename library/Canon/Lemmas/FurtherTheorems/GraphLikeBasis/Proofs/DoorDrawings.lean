/-
Lollipops in a cylinder that is cut round a hole.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PictureSets
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnTangles

/-!
# Lollipops round a hole

The cylinder over a surface is cut into a part at its incoming and a part at its outgoing end, so
that a hole of the incoming part lies below the lines over a banded point.  In the strip over the
point the pictures of two lollipops round a hole, turned upside down, are drawn at the levels from
`-2` to `9`: the lower lollipop now hangs from the strands of the incoming end and runs round the
hole, the upper one stands on the strands of the outgoing end.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.lowerDrawing`, `FurtherTheorems.GraphLikeBasis.upperDrawing`
* `FurtherTheorems.GraphLikeBasis.IsLowerLollipop`: the lower lollipops of the incoming part.
* `FurtherTheorems.GraphLikeBasis.turnOver`, `FurtherTheorems.GraphLikeBasis.ringSet`: the rings of the
  upper lollipops and their coordinates.
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum Set
open Canon.BHMVPlanar (mirror netHeight petalStrand)
open Canon.Skein.LineKink (Space)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints)

namespace FurtherTheorems.GraphLikeBasis

/-- The drawing of a lollipop that hangs from the strands above: the tangle `T` and the strands of a
petal of colour `e` at its legs, turned upside down. -/
def lowerDrawing (e : ℕ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  mirror (netHeight 1) '' (T ∪ ⋃ i, petalStrand ![e] 0 i)

/-- The drawing of a lollipop that stands on the strands below: the tangle `T`, turned upside down,
and the strands of a petal of colour `e` at its legs. -/
def upperDrawing (e : ℕ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  mirror (netHeight 1) '' T ∪ ⋃ i, petalStrand ![e] 0 i

/-- Space turned about the line of height zero in the middle of the slab. -/
def turnOver (p : Space) : Space := !₂[p 0, -p 1, 1 - p 2]

/-- Rings round the axis: the points at the distance three quarters from the axis whose places along
the axis are at most `η` from those of the set `σ`. -/
def ringSet (σ : Finset ℝ) (η : ℝ) : Set Space :=
  {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ q 1 ∈ {y | ∃ t ∈ σ, |y - t| ≤ η}}

variable {S T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}

/-- The set `W` of the incoming part of the cylinder is a *lower lollipop* with `m` strands, the
tangle `T₁` and petals of colour `e`: it is drawn by the lollipop over the banded point `i`, off the
outgoing part. -/
structure IsLowerLollipop (P : BandedPoints S) (i : Fin P.count) (c : Fin P.count → ℕ)
    (l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier)
    (l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier) (e m : ℕ) (T₁ : Set (ℝ × ℝ))
    (W : Set D.toBordismB.carrier) : Prop where
  /-- The set is drawn by the lollipop. -/
  isDrawnTangle : IsDrawnTangle P (fun _ => 0) (update c i m) (fun _ => lowerDrawing e T₁) (l₁ '' W)
  /-- It keeps away from the outgoing part. -/
  disjoint : Disjoint (l₁ '' W) (range l₂)

end FurtherTheorems.GraphLikeBasis

end
