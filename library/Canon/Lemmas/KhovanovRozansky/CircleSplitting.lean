import Canon.Lemmas.MatrixFactorization.SplittingSummands
import Canon.KhovanovRozansky.Resolution
import Canon.KhovanovRozansky.Complex

/-!
# The two summands of the factorization of a circle, for `n = 2`

For `n = 2` the factorization `A⟨1⟩` of a circle without marks is free on the two basis elements
`1` and `X`, with zero differential. Seen as a complex in cohomological degree `0`, it is split
into two factorizations of rank one (`KhovanovRozansky.circleSplitting`): the summand `false` is
spanned by `1`, in parity `1` and degree `-1`, and the summand `true` is spanned by `X`, in
parity `1` and degree `1`. The matrix of the differential is zero
(`KhovanovRozansky.circleSplitting_mat`). In this form a circle is one more direction of a cube
of resolutions.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The splitting of the factorization of a circle without marks, for `n = 2`, placed in
cohomological degree `0`, into its two summands of rank one: `false` for the basis element `1`,
of degree `-1`, and `true` for the basis element `X`, of degree `1`. -/
noncomputable def circleSplitting (ι : Type) :
    Splitting (complex.Piece.ofFactorization (loopFactor ι 2)).2 Bool :=
  Splitting.ofZeroDifferential (Fin 2) (fun _ => 1) (fun i => 2 * (i : ℤ) + 1 - (2 : ℕ)) 0
    finTwoEquiv.symm (fun _ => 1) (fun b => cond b 1 (-1)) (fun _ => rfl)
    (fun b => by cases b <;> rfl)

/-- Both summands of the split circle sit in cohomological degree `0`. -/
@[simp]
theorem circleSplitting_deg (b : Bool) : (circleSplitting ι).deg b = 0 :=
  rfl

/-- The differential of the split circle vanishes: every entry of its matrix is zero. -/
@[simp]
theorem circleSplitting_mat (b b' : Bool) : (circleSplitting ι).mat b b' = 0 :=
  Splitting.ofZeroDifferential_mat ..

end KhovanovRozansky
