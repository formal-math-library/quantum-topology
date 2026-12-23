import Canon.Lemmas.GaussDiagram.Goussarov.Formula
import Canon.Lemmas.Links.Proofs.GaussDiagram.GaussWordLetter

/-!
# The Gauss word of a based Gauss diagram

The points of a based Gauss diagram, in the order in which they are met from the base point, form a
word.  The library writes this word in two alphabets, in `Published.GaussDiagram.gaussWord` and in
`GaussWord.wordOf`; in both an arrow is named by the position of its head.  We show that the two
words are the same.

## Main results

* `Published.Links.GaussWord.map_gaussWord`: the two words of a diagram agree letter by letter.
-/

namespace Published.Links.GaussWord

/-- **The Gauss word of a based Gauss diagram.**  The bijection of the two alphabets carries the
word `Published.GaussDiagram.gaussWord` of a diagram to its word `GaussWord.wordOf`, letter by
letter. -/
theorem map_gaussWord (D : BasedGaussDiagram) :
    (GaussDiagram.gaussWord D).map letterEquiv = _root_.GaussWord.wordOf D := by
  rw [GaussDiagram.gaussWord, List.map_ofFn, _root_.GaussWord.wordOf]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [Function.comp_apply, BasedGaussDiagram.headOf]
  by_cases h : D.isHead i = true
  · simp [h]
  · simp [h]

end Published.Links.GaussWord
