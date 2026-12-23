import Canon.Lemmas.Hecke.Seminormal.PathElement

/-!
# Standard tableaux moved one column to the right

The path element of a standard tableau for `n` rows depends only on the contents of its cells and
on the contents of the cells in the first `n` rows that can be added along the tableau. When a
column of `n` cells is put in front of a tableau, all these contents increase by `1`. The relation
`HeckeAlgebraB.ContentRep.IsColumnShift n C m S S'` records exactly this for a tableau `S'` that
begins with a tableau `C` and continues like the tableau `S` moved one column to the right.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram

/-- `IsColumnShift n C m S S'`: the standard tableau `S'` with `a + m` cells is the tableau `C`
with `a` cells followed by the tableau `S` with `m` cells moved one column to the right, as far
as the path elements for `n` rows see it. The first `a` cells of `S'` are those of `C`; the
content of every later cell of `S'` is the content of the corresponding cell of `S` plus `1`; and
at each of these steps the contents of the cells in the first `n` rows that can be added to the
truncation of `S'` are those for the truncation of `S` plus `1`. -/
inductive IsColumnShift (n : ℕ) {a : ℕ} (C : Std a) : ∀ m : ℕ, Std m → Std (a + m) → Prop
  | zero (S : Std 0) : IsColumnShift n C 0 S C
  | succ {m : ℕ} (S : Std (m + 1)) (S' : Std (a + m + 1)) :
      IsColumnShift n C m S.trunc S'.trunc →
      S'.content (Fin.last (a + m)) = S.content (Fin.last m) + 1 →
      addContents n S'.trunc.shape = (addContents n S.trunc.shape).image (· + 1) →
      IsColumnShift n C (m + 1) S S'

end ContentRep

end HeckeAlgebraB
