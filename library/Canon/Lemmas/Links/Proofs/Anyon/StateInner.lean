import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.TensorCat.Measurement.Reach

/-!
# The inner product on the morphisms out of a simple object

In a C*-category the morphisms from a simple object `S` to an object `Y` form an inner product
space, `TensorCat.homInnerProductSpace`, with a norm, `TensorCat.homNormedAddCommGroup`. For anyons
these morphisms are the states of `Y` with total charge `S`, with the inner product
`Anyon.stateInner` and the squared norm `Anyon.stateNormSq`. The inner products and the norms agree.
-/

universe v u

namespace Published.Links.StateInner

open CategoryTheory TensorCat

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [DaggerCategory D] [IsCStarCat D] {S Y : D} [Simple S]

/-- The inner product of `TensorCat.homInnerProductSpace` on the morphisms out of a simple object is
`Anyon.stateInner`. -/
theorem inner_eq_stateInner (u v : S ⟶ Y) :
    letI := homNormedAddCommGroup S Y
    (homInnerProductSpace S Y).inner u v = Anyon.stateInner u v := rfl

/-- The square of the norm of `TensorCat.homNormedAddCommGroup` on the morphisms out of a simple
object is `Anyon.stateNormSq`. -/
theorem norm_sq_eq_stateNormSq (v : S ⟶ Y) :
    (homNormedAddCommGroup S Y).norm v ^ 2 = Anyon.stateNormSq v := by
  let := homNormedAddCommGroup S Y
  let := homInnerProductSpace S Y
  exact norm_sq_eq_re_inner (𝕜 := ℂ) v

end Published.Links.StateInner
