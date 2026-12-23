import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.LinkingExponents
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.Glue

/-!
# Drawn readings

A drawn reading of a model is a drawing of its surface cut along the standard circles together
with a reading of the loops at a far point of the holed plane as words in the sides, one letter
for each disc, and a marking of the surface less the basepoint that reads their images as these
words.  The letter exponents of a word are the turns round the centres, the loops once
counterclockwise round a rim read as conjugates of its letter, and the reading of the model is the
action on the marking of the diffeomorphisms that fix the disc.  As the discs of the left sides are
drawn clockwise, the first generators are the standard circles reversed.

## Main definitions

* `FloerTheory.AbsoluteGrading.GradingModel.DrawnReading M`: the data.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Increment

open FundamentalGroup (fromPath map)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} (M : GradingModel n)

/-- The standard circles are continuous. -/
theorem continuous_circle (i : Fin n) : Continuous (M.circle i) :=
  (M.circle_attaching.1 i).contMDiff.continuous

/-- The basepoint is off the standard circles. -/
theorem base_notMem_circle (i : Fin n) : M.base ∉ range (M.circle i) := fun h =>
  disjoint_left.1 (M.disc_off i).1 (mem_of_mem_nhds M.disc_mem) h

/-- **A drawn reading** of a model. -/
structure DrawnReading where
  /-- The drawing. -/
  drawing : CutDrawing M.base M.disc M.circle M.sect M.stem M.baseAngle
  /-- A point of the holed plane. -/
  origin : ↥(holedPlane drawing.centre drawing.radius)
  /-- It is far out. -/
  origin_far : drawing.far < ‖(origin : ℂ)‖
  /-- The marking of the surface less the basepoint. -/
  marking : FundamentalGroup ↥({M.base}ᶜ : Set M.Surface)
      (drawing.glueMap M.continuous_circle M.base_notMem_circle origin) →*
    FreeGroup (Fin n ⊕ Fin n)
  /-- The word of a loop in the holed plane. -/
  word : FundamentalGroup ↥(holedPlane drawing.centre drawing.radius) origin →*
    FreeGroup (Fin (n * 2))
  /-- The marking reads the glued loop as this word in the sides. -/
  marking_word : ∀ l, marking (map (drawing.glueMap M.continuous_circle M.base_notMem_circle)
    origin l) = sideHom n (word l)
  /-- The exponents of a word are the turns round the centres. -/
  letterExp_word : ∀ (l : Path origin origin) (q : Fin (n * 2)),
    (letterExp (word (fromPath (Path.Homotopic.Quotient.mk l))) q : ℝ) * (2 * π) =
      (increment (fun t => ((l.extend t : ↥(holedPlane drawing.centre drawing.radius)) : ℂ) -
        drawing.centre q) 0 1).im
  /-- A loop once counterclockwise round a rim reads as a conjugate of its letter. -/
  rim_word : ∀ (q : Fin (n * 2)) (b : ↥(holedPlane drawing.centre drawing.radius))
    (p : Path origin b) (rim : Path b b) (θ : ℝ),
    (∀ t, (rim t : ℂ) = drawing.centre q +
      drawing.radius q * Circle.exp (θ + 2 * π * (t : ℝ))) →
    IsConj (word (fromPath (Path.Homotopic.Quotient.mk (p.trans (rim.trans p.symm))))) (FreeGroup.of q)
  /-- Every letter is the word of a loop off the rims. -/
  exists_word : ∀ k, ∃ l : Path origin origin,
    (∀ t q, drawing.radius q < ‖(l t : ℂ) - drawing.centre q‖) ∧
      word (fromPath (Path.Homotopic.Quotient.mk l)) = FreeGroup.of k
  /-- The reading moves the marking as the diffeomorphisms do. -/
  marking_map : ∀ s ∈ M.fixedGroup,
    ∀ l l' : Path (drawing.glueMap M.continuous_circle M.base_notMem_circle origin)
      (drawing.glueMap M.continuous_circle M.base_notMem_circle origin),
    (∀ t, (l' t : M.Surface) = s (l t : M.Surface)) →
      marking (fromPath (Path.Homotopic.Quotient.mk l')) = (M.reading s : Aut n) (marking (fromPath (Path.Homotopic.Quotient.mk l)))

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
