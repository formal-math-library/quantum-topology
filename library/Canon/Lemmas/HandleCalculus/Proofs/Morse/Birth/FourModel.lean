/-
The birth of a pair of indices one and two on a four-manifold as the general model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs

/-!
# The births of the nodes in the general model

The functions of `HandleCalculus.Cerf.Node.IsBirthOneTwo` are those of an inserted birth of the
indices one and two.

## Main results

* `HandleCalculus.BirthModel.flat_morseSign_one`: the function without critical points;
* `HandleCalculus.BirthModel.height_morseSign_one`: the function with the pair.
-/

noncomputable section

open Canon
open HandleCalculus.BirthModel

namespace HandleCalculus.BirthModel

/-- The regular function of a birth of indices one and two in dimension four. -/
theorem flat_morseSign_one (q : EuclideanSpace ℝ (Fin 4)) :
    flat (morseSign 1) q = Cerf.birthFlat q := by
  simp [flat, transForm, Cerf.birthFlat, Fin.sum_univ_three, morseSign]

/-- The function with the pair of indices one and two in dimension four. -/
theorem height_morseSign_one (q : EuclideanSpace ℝ (Fin 4)) :
    height (morseSign 1) 0 q = Cerf.birthHeight q := by
  simp [height, coeff, cutoff, transForm, Cerf.birthHeight, Cerf.birthFlat, Cerf.birthCutoff,
    Fin.sum_univ_three, morseSign]
  ring

end HandleCalculus.BirthModel
