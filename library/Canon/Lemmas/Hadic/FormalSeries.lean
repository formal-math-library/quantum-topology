/-
Lemmas on formal power series over a noncommutative algebra: coefficientwise maps, maps out of
completed tensor products.
-/
import Canon.Hadic.TensorSquare
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Hadic.FormalSeriesComplete

/-!
# Lemmas on the algebra `S[[h]]`

An algebra map `S → T` acts on the coefficients of the series of `Hadic.FormalSeries S`, and two
algebra maps `S → T`, `S₂ → T` with commuting values induce a map out of the completed tensor
product `S[[h]] ⊗̂ S₂[[h]]`: its value on a pure tensor.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace FormalSeries

variable {S : Type*} [Ring S] {k : Type*} [CommRing k] [Algebra k S]

variable {T : Type*} [Ring T] [Algebra k T]

variable {S₂ : Type*} [Ring S₂] [Algebra k S₂]

/-- The induced map on a pure tensor is the product of the coefficientwise images. -/
theorem tensorLift_tmul (f : S →ₐ[k] T) (g : S₂ →ₐ[k] T) (hfg : ∀ a b, Commute (f a) (g b))
    (a : FormalSeries S) (b : FormalSeries S₂) :
    tensorLift f g hfg (tmul k a b) = map f a * map g b := by
  rw [tensorLift, tmul, completionLift_toCompletion, Algebra.TensorProduct.lift_tmul]

end FormalSeries

end Hadic
