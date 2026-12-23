/-
The signs at the middle vertices absorbed into the values of the rigid rectangles.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TriangleParity
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs

/-!
# Middle signs as values of rectangles

At fixed second and third corners `θ` and `θ'` the rigid rectangles beside a disc at a middle
vertex have another second or another third corner, as a disc of index one changes the sign of its
common point of two tori.  So signs at these vertices, which may depend on the rectangle, are
absorbed into the values of the rectangles, and the configurations at the middle vertices then
count with the products alone.

## Main definitions

* `FloerTheory.RectangleSigns.absorbedValue`: the values with the middle signs absorbed.

## Main results

* `FloerTheory.RectangleSigns.ne_of_disc`: a disc of index one moves its corner.
* `FloerTheory.RectangleSigns.absorbedValue_top`, `absorbedValue_second`, `absorbedValue_third`:
  the values beside the three kinds of corners.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.MaslovParity FloerAnalysis
open FloerAnalysis.Degeneration (Gen Disc)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **A disc of index one moves its corner.** -/
theorem ne_of_disc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x x' : Gen a b} (t : Disc a b J x x') : x ≠ x' := by
  rintro rfl
  have h := negOnePow_eq_torusSign ha hb hab t.1.2 x.2 x.2
  rw [Int.negOnePow_one, Int.units_mul_self] at h
  exact absurd h (by decide)

variable {A B C V : Type*} {Rc : A → B → C → V → Type*} (θ : B) (θ' : C)

open Classical in
/-- The values `r` at the two corners, `k₂` where the second corner is not `θ` and `k₃` where the
second one is and the third is not `θ'`. -/
def absorbedValue (k₂ k₃ r : ∀ x y z v, Rc x y z v → ℤ) (x : A) (y : B) (z : C) (v : V)
    (t : Rc x y z v) : ℤ :=
  if y = θ then if z = θ' then r x y z v t else k₃ x y z v t else k₂ x y z v t

variable {θ θ'} {k₂ k₃ r : ∀ x y z v, Rc x y z v → ℤ} {x : A} {v : V}

/-- At the two corners the values are those of the rectangles. -/
theorem absorbedValue_top (t : Rc x θ θ' v) :
    absorbedValue θ θ' k₂ k₃ r x θ θ' v t = r x θ θ' v t := by
  simp [absorbedValue]

/-- At another second corner they are those of the second corner. -/
theorem absorbedValue_second {y : B} {z : C} (hy : y ≠ θ) (t : Rc x y z v) :
    absorbedValue θ θ' k₂ k₃ r x y z v t = k₂ x y z v t := by
  simp [absorbedValue, hy]

/-- At another third corner they are those of the third corner. -/
theorem absorbedValue_third {z : C} (hz : z ≠ θ') (t : Rc x θ z v) :
    absorbedValue θ θ' k₂ k₃ r x θ z v t = k₃ x θ z v t := by
  simp [absorbedValue, hz]

end FloerTheory.RectangleSigns

end
