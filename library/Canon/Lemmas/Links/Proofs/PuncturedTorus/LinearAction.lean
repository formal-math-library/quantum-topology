import Canon.Published.PuncturedTorus.LinearAction
import Canon.Published2.PuncturedTorusSkein

/-!
# Two versions of the linear action on the once-punctured torus

An integral matrix of determinant one acts on the once-punctured torus and on its skein algebra. In
the official definitions the matrix is an element of `SL(2, ℤ)`, and in
`Canon.Lemmas.Skein.Punctured.Shear` it is given by four integers `a`, `b`, `c`, `d` with
`a * d - b * c = 1`. The diffeomorphisms and the automorphisms of the skein algebra are the same.

## Main results

* `linDiffeomorph_eq`: the two diffeomorphisms of the once-punctured torus are equal.
* `linAlgEquiv_eq`: the two automorphisms of its skein algebra are equal.
-/

noncomputable section

open scoped Manifold MatrixGroups

namespace Published.Links.PuncturedTorus

/-- The matrix with the rows `(a, b)` and `(c, d)`, as an element of `SL(2, ℤ)`. -/
def matrix {a b c d : ℤ} (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩

/-- Every element of `SL(2, ℤ)` is given by its four entries. -/
theorem matrix_entries (γ : SL(2, ℤ)) :
    matrix (a := γ 0 0) (b := γ 0 1) (c := γ 1 0) (d := γ 1 1)
      (by rw [← Matrix.det_fin_two, γ.det_coe]) = γ :=
  Subtype.ext (Matrix.eta_fin_two γ.1).symm

variable {a b c d : ℤ} (h : a * d - b * c = 1)

/-- The diffeomorphism `Skein.Punctured.linDiffeomorph` of the once-punctured torus given by the
entries of a matrix of `SL(2, ℤ)` is the diffeomorphism `Published.PuncturedTorus.linearDiffeomorph`
given by the matrix. -/
theorem linDiffeomorph_eq :
    Skein.Punctured.linDiffeomorph h = Published.PuncturedTorus.linearDiffeomorph (matrix h) :=
  Diffeomorph.ext fun _ => rfl

/-- The automorphism `Skein.Punctured.linAlgEquiv` of the skein algebra of the once-punctured torus
given by the entries of a matrix of `SL(2, ℤ)` is the value of the action
`Published2.PuncturedTorusSkein.linearAction` at the matrix. -/
theorem linAlgEquiv_eq (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.Punctured.linAlgEquiv o R A h =
      Published2.PuncturedTorusSkein.linearAction o R A (matrix h) :=
  rfl

end Published.Links.PuncturedTorus
