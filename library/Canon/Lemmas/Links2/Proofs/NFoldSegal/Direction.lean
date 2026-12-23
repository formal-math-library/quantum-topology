/-
The line of the first direction is the official truncation.
-/
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words.Line
import Canon.HigherCat.Truncation

/-!
# The line of the first direction

`CobordismGeneral.Exchange.line X` is the simplicial space of a 3-uple simplicial space `X` in the
first direction, over the objects of the other two.  Officially this is the 1-truncation of `X`, the
1-uple simplicial space of the levels `X_{•, 0, 0}`.

## Main results

* `Published2.Links.NFoldSegal.line_eq_truncation`: the line, from the 1-truncation.
* `Published2.Links.NFoldSegal.truncation_eq_line`: the 1-truncation, from the line.
-/

open CategoryTheory HigherCat NUpleSimplicialSpace

namespace Published2.Links.NFoldSegal

/-- A simplex as a multi-index of length one. -/
abbrev single : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ => 𝟭 _

/-- The index of the line lets the first place vary and has `⦋0⦌` in the other places. -/
theorem lineIndex_eq_single_comp :
    CobordismGeneral.Exchange.lineIndex = single ⋙ appendZeroFunctor 1 2 := by
  refine Functor.pi_ext _ _ fun j => ?_
  fin_cases j <;> rfl

/-- **The line is the 1-truncation**: the line of a 3-uple simplicial space is its 1-truncation, a
1-uple simplicial space, as a simplicial space. -/
theorem line_eq_truncation (X : NUpleSimplicialSpace.{0} 3) :
    CobordismGeneral.Exchange.line X = single.op ⋙ (truncation 1 2).obj X := by
  rw [CobordismGeneral.Exchange.line, lineIndex_eq_single_comp]
  rfl

/-- **The 1-truncation is the line**: the 1-truncation of a 3-uple simplicial space is its line, as
a 1-uple simplicial space. -/
theorem truncation_eq_line (X : NUpleSimplicialSpace.{0} 3) :
    (truncation 1 2).obj X =
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ CobordismGeneral.Exchange.line X := by
  have h : Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ single = 𝟭 _ := by
    refine Functor.pi_ext _ _ fun j => ?_
    fin_cases j
    rfl
  rw [line_eq_truncation]
  exact (congrArg (fun F : (Fin 1 → SimplexCategory) ⥤ (Fin 1 → SimplexCategory) =>
    F.op ⋙ (truncation 1 2).obj X) h).symm

end Published2.Links.NFoldSegal
