/-
The field of a series and its transport to the cyclic gradient.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.Forget
import Canon.Lemmas.GoldmanTuraev.Algebra.Transport
import Canon.Lemmas.GoldmanTuraev.Bridge.Necklace

/-!
# The field of a series

`fieldTuple b` is the tangential derivation of Goldman's bracket with `b` in exponential
coordinates.  An automorphism `F = exp u` with `F (x₁ + ⋯ + xₙ) = log (e^{x₁} ⋯ e^{xₙ})` carries it
to minus the cyclic gradient, so the bracket to the necklace bracket.

## Main definitions

* `GoldmanTuraev.fieldTuple b`.

## Main results

* `GoldmanTuraev.adTuple_fieldTuple`: the transport.
* `GoldmanTuraev.cyclicClass_tanExp_tupleDer_fieldTuple`: the transported bracket.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The derivation of the bracket with `b` in exponential coordinates. -/
def fieldTuple (b : Ass K (Fin n)) : Fin n → Ass K (Fin n) :=
  fun k => forgetExtra (expField (fun j => extraGradient j b) k.castSucc)

/-- Forgetting `T` kills the inner term. -/
theorem forgetExtra_innerTerm (b : Ass K (Fin n)) : forgetExtra (innerTerm b) = 0 := by
  rw [innerTerm, map_neg, forgetExtra_adSeries _ (by simp [Ass.coeff_gen]), map_sub,
    forgetExtra_extend_mul, forgetExtra_mul_extend, forgetExtra_extra, mul_one, one_mul, sub_self,
    map_zero, neg_zero]

/-- **The transported field is minus the cyclic gradient.** -/
theorem adTuple_fieldTuple {u : Fin n → Ass K (Fin n)} (hu : ∀ k, Ass.coeff [] (u k) = 0)
    (hX : tanExp u (∑ i, Ass.gen i) = bchList n) (b : Ass K (Fin n)) :
    adTuple (-u) (fieldTuple (tanExp u b)) = -cyclicGradient (Ass.cyclicClass b) := by
  funext k
  have hE : ∀ i, IsLinearExtra (expField (fun j => extraGradient j (tanExp u b)) i) := fun i =>
    (HasExtraDegree.expField (fun j => (isLinearExtra_extraGradient j _).hasExtraDegree)
      i).isLinearExtra
  rw [show adTuple (-u) (fieldTuple (tanExp u b)) k = _ from
    (forgetExtra_adTuple (fun i => by simp [hu]) hE k).symm,
    adTuple_expField_extraGradient hu hX, map_add, map_neg, forgetExtra_innerTerm, add_zero,
    Pi.neg_apply, cyclicGradient_cyclicClass]

/-- **The transported bracket is the necklace bracket.** -/
theorem cyclicClass_tanExp_tupleDer_fieldTuple {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, Ass.coeff [] (u k) = 0) (hX : tanExp u (∑ i, Ass.gen i) = bchList n)
    (b c : Ass K (Fin n)) :
    Ass.cyclicClass (tanExp (-u) (tupleDer (fieldTuple b) c)) =
      necklaceBracket (Ass.cyclicClass (tanExp (-u) b)) (Ass.cyclicClass (tanExp (-u) c)) := by
  have hb : tanExp u (tanExp (-u) b) = b := by
    rw [← Module.End.mul_apply, tanExp_mul_tanExp_neg]
    rfl
  rw [← tupleDer_adTuple_tanExp (fun i => by simp [hu]), ← hb, adTuple_fieldTuple hu hX, hb,
    tupleDer_neg, LinearMap.neg_apply, map_neg, necklaceBracket_cyclicClass]

end GoldmanTuraev

end
