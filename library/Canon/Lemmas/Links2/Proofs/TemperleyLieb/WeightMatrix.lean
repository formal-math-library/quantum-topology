import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.TensorPowers

/-!
# Planar matchings on tensor powers

The proofs give a planar matching a matrix between tensor powers, from one form for the arcs at the
top and one form for the arcs at the bottom.  Two forms that straighten each other are an invertible
matrix and its inverse.  For these the matrix is the official one of the Temperley–Lieb diagram,
with the form at the bottom, except that the official matrix acts on columns.

## Main results

* `formUnit`: two forms that straighten each other as an invertible matrix.
* `weightMatrix_eq_tensorMatrix`: the matrices of a diagram agree.
* `loopValue_eq_loopValue`: the values of a circle agree.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open Canon Canon.PlanarMatching Published3.TemperleyLieb

variable {n m : ℕ} {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {c d : ι → ι → R}

/-- Two forms that straighten each other, as an invertible matrix: that of the form for the arcs at
the bottom, with the other form as its inverse. -/
def formUnit (h : IsSnakePair c d) : GL ι R where
  val := Matrix.of d
  inv := Matrix.of c
  val_inv := Matrix.ext fun x y => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using h.bottom x y
  inv_val := Matrix.ext fun x y => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using h.top x y

/-- Every invertible matrix consists of two forms that straighten each other. -/
theorem exists_formUnit_eq (E : GL ι R) :
    ∃ (c d : ι → ι → R) (h : IsSnakePair c d), formUnit h = E :=
  ⟨fun x y => (↑E⁻¹ : Matrix ι ι R) x y, fun x y => (E : Matrix ι ι R) x y,
    ⟨fun x y => by rw [← Matrix.mul_apply, E.inv_mul, Matrix.one_apply],
      fun x y => by rw [← Matrix.mul_apply, E.mul_inv, Matrix.one_apply]⟩, Units.ext rfl⟩

/-- **The matrices agree**: for two forms that straighten each other the matrix that the proofs
attach to a planar matching is the official matrix of the diagram, transposed. -/
theorem weightMatrix_eq_tensorMatrix (h : IsSnakePair c d) (D : PlanarMatching n m) :
    weightMatrix c d D = (tensorMatrix (formUnit h) (matchingEquiv n m D)).transpose :=
  Matrix.ext (Published3.Links.TensorPowers.weightMatrix_toMatching (formUnit h)
    (matchingEquiv n m D))

/-- The value of a circle in the proofs is the official one. -/
theorem loopValue_eq_loopValue (h : IsSnakePair c d) :
    Canon.PlanarMatching.loopValue c d = Published3.TemperleyLieb.loopValue (formUnit h) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Published2.Links.TemperleyLieb
