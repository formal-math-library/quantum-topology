/-
A surface between two different lines.
-/
import Canon.DefectTQFT.Gray.Drawing
import Canon.Lemmas.DefectTQFT.Gray.OnePhase
import Mathlib.Tactic.NormNum

/-!
# Two kinds of lines on which a surface ends

One phase, one kind of surface and two kinds of lines, on which it begins and on which it ends. A
strip of the surface between a line of each kind is a 2-morphism from the empty diagram to itself.

## Main definitions and results

* `FurtherTheory.ChartedSphere.strips`: these defect data.
* `FurtherTheory.ChartedSphere.exists_strip`: the two lines.
* `FurtherTheory.ChartedSphere.strip`: the strip between them.
-/

noncomputable section

namespace FurtherTheory.ChartedSphere

universe u

open DefectTQFT

/-- The defect data of one phase, one surface and two lines, on which it begins and ends. -/
abbrev strips : DefectTQFT.DefectData.{0} 3 :=
  OnePhase.data fun k : Bool => [((), if k then 1 else -1)]

/-- The surface begins on a line of one kind and ends on a line of the other, both pointing down. -/
theorem exists_strip : ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
    (l : LineLabel (.id a) g) (l' : LineLabel g (.id a)), l.label = true ∧ l'.label = false ∧
      l.sign = -1 ∧ l'.sign = -1 ∧ g.letters = [((), 1)] := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading
    (fun k : Bool => [((), if k then (1 : ℤˣ) else -1)]) fun _ => List.cons_ne_nil _ _
  exact ⟨A, (), ⟨[((), 1)], rfl, rfl⟩, ⟨true, -1, (hA true).trans (if_neg (by decide)).symm⟩,
    ⟨false, -1, (hA false).trans (if_neg (by decide)).symm⟩, rfl, rfl, rfl, rfl, rfl⟩

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D}

/-- The step with the generator `gen` and no surface beside it. -/
def alone {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {a b : A.data.D3} {f g : SurfaceWord A.data a b} (gen : G f g) : Step G f g :=
  ⟨a, b, .id a, f, g, .id b, gen, (SurfaceWord.comp_id f).symm, (SurfaceWord.comp_id g).symm⟩

/-- A single line is drawn in the middle. -/
theorem drawing_alone {a b : A.data.D3} {f g : SurfaceWord A.data a b} (l : LineLabel f g) :
    (alone l).drawing LineLabel.glyph (1 / 2) (1 / 2) = .line l.label l.sign :=
  if_pos ⟨rfl, show (1 : ℝ) / 2 = slot 1 0 by norm_num [slot]⟩

/-- The surfaces `g` appear on the line `l` and disappear on the line `l'`. -/
def strip {a : A.data.D3} {g : SurfaceWord A.data a a} (l : LineLabel (.id a) g)
    (l' : LineLabel g (.id a)) : StepSequence LineLabel (.id a) (.id a) :=
  (StepSequence.single (alone l)).comp (.single (alone l'))

/-- The first line of a strip. -/
theorem drawing_strip {a : A.data.D3} {g : SurfaceWord A.data a a} (l : LineLabel (.id a) g)
    (l' : LineLabel g (.id a)) :
    (strip l l').drawing LineLabel.glyph (1 / 2) (3 / 4) = .line l.label l.sign := by
  refine Eq.trans ?_ (drawing_alone l)
  norm_num [strip, StepSequence.single, StepSequence.comp, StepSequence.drawing,
    StepSequence.drawingAt, StepSequence.gens]

end FurtherTheory.ChartedSphere

end
