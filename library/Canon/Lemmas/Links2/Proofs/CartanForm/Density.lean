import Canon.Lemmas.Ptolemy.Hexagon.Family
import Canon.Published2.CartanForm.Pullback

/-!
# Densities of the invariant three-form

The proofs integrate the density `Ptolemy.Cubic.density T f f'` of three logarithmic derivatives of
a map `f` with inverse `f'`, and for a family `F` of three parameters in `SL(n, ℂ)` the density
`F.cubicDensity`. These are values of the official invariant three-form pulled back along the map,
`Published2.CartanForm.pullback P f`, where the bilinear form `P` is a linear form of the product.

## Main results

* `Published2.Links.CartanForm.density_eq`
* `Published2.Links.CartanForm.cubicDensity_eq`
-/

open Ptolemy
open scoped Matrix.Norms.L2Operator

namespace Published2.Links.CartanForm

/-- **The density of three logarithmic derivatives is minus the invariant three-form** of the
bilinear form `T (a * b)`, for every linear form `T`, at every point where `f'` is the inverse of
`f`. -/
theorem density_eq {𝔸 V E : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] (T : 𝔸 →L[ℝ] V) {f f' : E → 𝔸}
    {x : E}
    (h : f x * f' x = 1) (h' : f' x * f x = 1) (u v w : E) :
    Cubic.density T f f' u v w x =
      -CartanForm.pullback ((LinearMap.mul ℝ 𝔸).compr₂ T.toLinearMap) f x u v w := by
  have e : Ring.inverse (f x) = f' x := Ring.inverse_unit ⟨f x, f' x, h, h'⟩
  simp [CartanForm.pullback, Cubic.density, Cubic.leftD, e]

/-- **The density of a family of three parameters in `SL(n, ℂ)` is the invariant three-form** of
half the trace form on the three coordinate vectors. -/
theorem cubicDensity_eq {n : ℕ} (F : Family n 3) (x : Fin 3 → ℝ) :
    F.cubicDensity x = CartanForm.pullback ((LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).compr₂
      ((1 / 2 : ℝ) • Matrix.traceLinearMap (Fin n) ℝ ℂ)) F.val x (Pi.single 0 1) (Pi.single 1 1)
      (Pi.single 2 1) := by
  rw [Family.cubicDensity, density_eq _ (F.isInversePair.mul_inv x) (F.isInversePair.inv_mul x)]
  simp [CartanForm.pullback, Gauge.traceCLM_apply]

end Published2.Links.CartanForm
