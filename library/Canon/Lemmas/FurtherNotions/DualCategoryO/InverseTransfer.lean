/-
Transfer matrices at inverse parameters.
-/
import Canon.Lemmas.FurtherNotions.DualCategoryO.InverseModule
import Canon.Lemmas.FurtherNotions.DualCategoryO.RMatrixTwist

/-!
# Transfer matrices at inverse parameters

Let `q q' = 1`, let `V` be a module over the Borel algebra at `q` and `L` one at `q'` with the
traces of `V` on the opposite weights, and let `W'` be the type one module `W` at `q'` through the
antipode.  The transfer matrix of `V` on `W` at `u` is the one of `L` on `W'` at `u⁻¹`.

## Main statements

* `FurtherNotions.GradedDual.IsLoopTwist.transferCoefficient_apply`: the coefficients.
* `FurtherNotions.GradedDual.IsLoopTwist.transferSeriesMatrix_eq`: the matrices over the power series.
-/

open MulOpposite TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (invertBorel)
open scoped ModuleCat

namespace FurtherNotions.GradedDual.IsLoopTwist

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}
  {hqq : q * q' = 1} {hqq' : q' * q = 1} {e₀ : borel C q'} {f₀ : QuantumLoop C q'}
  {τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q} (hτ : IsLoopTwist hqq hqq' e₀ f₀ τ)
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  {h : ℂ} (hh : Complex.exp h = q) (hh' : Complex.exp (-h) = q')
  {V : ModuleCat.{0} (borel C q)} {L : ModuleCat.{0} (borel C q')}
  (hVL : ∀ (y : I → ℤ) (x : borel C q),
    weightTrace C q V y x = weightTrace C q' L (-y) (unop (invertBorel hqq hqq' x)))
  {W : TypeOneModule C q} {W' : TypeOneModule C q'} {e : W ≃ₗ[ℂ] W'}
  (he : ∀ u w, W'.loopEnd u (e w) = e (W.loopEnd (τ u) w))
include hτ hC hind hq hVL he

/-- **The coefficients of the transfer matrices at inverse parameters.** -/
theorem transferCoefficient_apply (m : ℕ) (y : I → ℤ) (w : W) :
    transferCoefficient C q' hh' L W' m (-y) (e w) =
      e (transferCoefficient C q hh V W m y w) := by
  have key : ∀ (t : borel C q' ⊗[ℂ] QuantumLoop C q') (w : W),
      TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W')).compl₁₂ (weightTrace C q' L (-y))
        W'.loopEnd.toLinearMap) t (e w) =
      e (TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y)
        W.loopEnd.toLinearMap) (invertTensor hqq hqq' τ t) w) := fun t w => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      have hb : unop (invertBorel hqq hqq' (unop (invertBorel hqq' hqq b))) = b :=
        Subtype.ext (GarsideBaxter.Borel.invertLoop_invertLoop hqq' hqq _)
      simp [invertTensor_tmul, he, hVL, hb]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [transferCoefficient, transferCoefficient, twistedTrace, twistedTrace, Module.End.mul_apply,
    Module.End.mul_apply, hτ.cartanFactor_apply he hq, key,
    hτ.invertTensor_quasiRMatrix hC hind hq]

/-- **The matrices of the transfer matrices at inverse parameters.** -/
theorem transferSeriesMatrix_eq
    (hV : ∀ ω, QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = QuantumAffine.Borel.weightCharacter C q fun j =>
        ((1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (hL : ∀ ω, QuantumAffine.Borel.weightSpace C q' L ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = QuantumAffine.Borel.weightCharacter C q' fun j =>
        ((-1 : ℤˣ) : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (m : ℕ) :
    transferSeriesMatrix C q hh 1 V hV W b m =
      transferSeriesMatrix C q' hh' (-1) L hL W' (b.map e) m := by
  refine Matrix.ext fun r c => funext fun n => ?_
  change b.repr (transferCoefficient C q hh V W m _ (b c)) r =
    b.repr (e.symm (transferCoefficient C q' hh' L W' m _ (e (b c)))) r
  rw [← e.symm_apply_apply (transferCoefficient C q hh V W m _ (b c)),
    ← hτ.transferCoefficient_apply hC hind hq hh hh' hVL he]
  congr 4
  exact congrArg _ (funext fun j => by simp)

end FurtherNotions.GradedDual.IsLoopTwist
