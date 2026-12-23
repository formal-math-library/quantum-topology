import Canon.Geometry.Hyperbolic.ThickThin
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Lorentz form with and without coordinates

The hyperboloid model of hyperbolic `n`-space lies in a real vector space of dimension `n + 1` with
a form of Lorentz signature. The library has this form on the coordinate space `ℝⁿ⁺¹`, where
`Hyperboloid.minkowskiForm` is `-x₀ y₀ + x₁ y₁ + ⋯ + xₙ yₙ`, and on the pairs of a number and a
vector of a real inner product space `E`, where `Hyperbolic.HyperboloidCoord.lorentzProd` is
`s t - ⟪v, w⟫`. An orthonormal basis of `E` with `n` vectors carries the second form to the negative
of the first. An inner product space without such a basis has no counterpart among the coordinate
spaces.

## Main results

* `coordEquiv`: the coordinates of a pair with respect to an orthonormal basis.
* `minkowskiForm_coordEquiv`: the two forms are the negatives of each other in these coordinates.
* `exists_minkowskiForm_eq_neg_iff`: the form on pairs is the negative of the form on `ℝⁿ⁺¹` in
  suitable linear coordinates exactly if `E` has dimension `n`.
-/

open Hyperbolic.HyperboloidCoord Hyperboloid Module
open scoped RealInnerProductSpace

noncomputable section

namespace Published.Links.LorentzForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The coordinates of the pairs `(t, v)` with respect to an orthonormal basis: the first coordinate
is `t`, and the others are the coordinates of `v`. -/
def coordEquiv (b : OrthonormalBasis (Fin n) ℝ E) : (ℝ × E) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  ((LinearEquiv.refl ℝ ℝ).prodCongr
    (b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)))).trans
    (Fin.consLinearEquiv ℝ fun _ => ℝ)

theorem coordEquiv_zero (b : OrthonormalBasis (Fin n) ℝ E) (x : ℝ × E) :
    coordEquiv b x 0 = x.1 :=
  rfl

theorem coordEquiv_succ (b : OrthonormalBasis (Fin n) ℝ E) (x : ℝ × E) (i : Fin n) :
    coordEquiv b x i.succ = ⟪b i, x.2⟫ :=
  b.repr_apply_apply x.2 i

/-- In the coordinates of an orthonormal basis, the form `Hyperboloid.minkowskiForm` on `ℝⁿ⁺¹` is
the negative of the form `Hyperbolic.HyperboloidCoord.lorentzProd` on pairs of a number and a
vector. -/
theorem minkowskiForm_coordEquiv (b : OrthonormalBasis (Fin n) ℝ E) (x y : ℝ × E) :
    minkowskiForm (coordEquiv b x) (coordEquiv b y) = -lorentzProd x y := by
  rw [lorentzProd_apply, minkowskiForm, coordEquiv_zero, coordEquiv_zero,
    ← b.sum_inner_mul_inner x.2 y.2]
  simp only [coordEquiv_succ, real_inner_comm x.2]
  ring

/-- The form on pairs is the negative of the form on `ℝⁿ⁺¹` in suitable linear coordinates exactly
if the inner product space has dimension `n`. -/
theorem exists_minkowskiForm_eq_neg_iff :
    (∃ e : (ℝ × E) ≃ₗ[ℝ] (Fin (n + 1) → ℝ), ∀ x y, minkowskiForm (e x) (e y) = -lorentzProd x y) ↔
      FiniteDimensional ℝ E ∧ finrank ℝ E = n := by
  constructor
  · rintro ⟨e, -⟩
    have : FiniteDimensional ℝ (ℝ × E) := e.symm.finiteDimensional
    have hE : FiniteDimensional ℝ E :=
      FiniteDimensional.of_surjective (LinearMap.snd ℝ ℝ E) Prod.snd_surjective
    have h := e.finrank_eq
    rw [finrank_prod, finrank_self, finrank_fin_fun] at h
    exact ⟨hE, by omega⟩
  · rintro ⟨_, rfl⟩
    exact ⟨coordEquiv (stdOrthonormalBasis ℝ E), minkowskiForm_coordEquiv _⟩

end Published.Links.LorentzForm
