/-
The Neumann–Zagier datum of the figure-eight knot of Dimofte and Garoufalidis.
-/
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.VolumeData

/-!
# The Neumann–Zagier datum of the figure-eight knot

* `FurtherTheorems.StateIntegral.FigureEight.sourceDatum`: the datum with the matrices of Dimofte and
  Garoufalidis, at two regular ideal tetrahedra.
-/

noncomputable section

namespace FurtherTheorems.StateIntegral.FigureEight

open NeumannZagierDatum TuraevViro.GluedTetrahedra

open TuraevViro.GluedTetrahedra.FigureEightCusp FigureEightQuads

/-- The datum of Dimofte and Garoufalidis for the figure-eight knot, with its edge and meridian:
`A = (2 2; 1 1)`, `B = (1 1; 1 0)` and `ν = (2, 1)`. -/
@[reducible] def sourceDatum : NeumannZagierDatum Bool where
  A := Matrix.of fun i _ => if i then 1 else 2
  B := Matrix.of fun i j => if i then (if j then 0 else 1) else 1
  ν i := if i then 1 else 2
  z _ := regularShape
  f t := if t then 1 else 0
  f'' _ := 0
  attached := by
    refine ⟨_, inferInstance, quad sourceQuads, Equiv.refl Bool,
      shortLoop.relabel 1 fun t => shift (sourceQuads t), isOneCusped_quad _,
      isPeripheralCurve_relabel sourceQuads shortLoop_spec.1 shortLoop_spec.2,
      hasNeumannZagierRows_quad sourceQuads shortLoop (Equiv.refl Bool) (Equiv.swap false true) true
        _ _ _ ?_ ?_⟩
    · intro i hi; cases i <;> simp +decide at hi ⊢
    · simp +decide [cornerCount_shortLoop]
  z_ne _ := ⟨Complex.exp_ne_zero _, regularShape_ne_one⟩
  equation i := by
    simp only [one_sub_one_div_regularShape]
    cases i <;> simp
    · right; linear_combination regularShape_pow_three
    · linear_combination regularShape_pow_three
  flattening := by decide +kernel

end FurtherTheorems.StateIntegral.FigureEight

end
