import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.JonesCounting.Decode
import Canon.Lemmas.JonesCounting.GaussFourPolyTime

/-!
# The Gauss sum modulo four as an element of a field, in polynomial time

`JonesCounting.gaussFour` writes the Gauss sum of a symmetric table modulo four as a code: a
truth value, a number `u` below `4` and a list of `e` units, standing for zero or for
`ι ^ u * (1 + ι) ^ e`. In a field with a basis over `ℚ` and an element `ι`, this value is
computed in polynomial time from the input of any function that computes the table in
polynomial time.

* `JonesCounting.fieldPolyTime_gaussFour`: the value of the code of the Gauss sum of a table
  computed in polynomial time is computed in polynomial time.
-/

namespace JonesCounting

open Complexity PCode

variable {K : Type*} [Field K] [Algebra ℚ K] {d : ℕ} {α : Type} [PCode α]

/-- **The Gauss sum modulo four in a field, in polynomial time.** For a table computed in
polynomial time, the element `ι ^ u * (1 + ι) ^ e` of the field, or zero, that the code given by
`JonesCounting.gaussFour` on the table stands for is computed in polynomial time. -/
theorem fieldPolyTime_gaussFour (b : Module.Basis (Fin d) ℚ K) (ι : K)
    {T : α → List (List (Fin 4))} (hT : PolyTime T) :
    FieldPolyTime b fun a =>
      if (gaussFour (T a)).1 = true then
        ι ^ ((gaussFour (T a)).2.1 : ℕ) * (1 + ι) ^ (gaussFour (T a)).2.2.length
      else 0 := by
  have hg : PolyTime fun a => gaussFour (T a) := polyTime_gaussFour.comp hT
  have hu : PolyTime fun a => List.replicate ((gaussFour (T a)).2.1 : ℕ) () :=
    (PolyTime.of_finite fun u : Fin 4 => List.replicate (u : ℕ) ()).comp hg.snd.fst
  have he : PolyTime fun a => List.replicate (gaussFour (T a)).2.2.length () :=
    PolyTime.unary_of_length hg.snd.snd fun _ => rfl
  refine (FieldPolyTime.cond hg.fst
    (((FieldPolyTime.const b ι).pow hu).mul ((FieldPolyTime.const b (1 + ι)).pow he))
    (FieldPolyTime.const b 0)).congr fun a => ?_
  cases (gaussFour (T a)).1 <;> rfl

end JonesCounting
