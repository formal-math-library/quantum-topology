import Canon.Lemmas.Links3.Proofs.KashiwaraVergne.TangentialDerivation
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Divergence

/-!
# The Jacobian of a tangential automorphism

The Jacobian `j(exp u) = ((e^u - 1) / u) · div u` of the exponential of a tangential derivation `u`
is the class of the series `Canon.TangentialDerivation.jacobianSeries u` in the space of cyclic
words.  The class of this series in the official space of cyclic words is the official Jacobian
`KV.jac`.

## Main results

* `Published3.Links.KashiwaraVergne.mk_divergenceSeries`: the divergences agree.
* `Published3.Links.KashiwaraVergne.mk_jacobianSeries`: the Jacobians agree.
-/

namespace Published3.Links.KashiwaraVergne

variable {K : Type*} [Field K] {n : ℕ}

/-- The operators that cut off a last variable agree. -/
theorem seriesEquiv_rightDeriv (k : Fin n) (a : Canon.FreeSeries K (Fin n)) :
    seriesEquiv (Canon.FreeSeries.rightDeriv k a) = KV.Ass.partialDeriv k (seriesEquiv a) := by
  refine KV.Ass.ext fun w => ?_
  rw [coeff_seriesEquiv, KV.Ass.coeff_partialDeriv, coeff_seriesEquiv,
    Canon.FreeSeries.coeff_rightDeriv]

/-- The series whose class is the divergence. -/
theorem seriesEquiv_divergenceSeries (u : Canon.TangentialDerivation K n) :
    seriesEquiv u.divergenceSeries =
      ∑ k, KV.Ass.gen k * KV.Ass.partialDeriv k ((tderEquiv u).1 k) := by
  simp only [Canon.TangentialDerivation.divergenceSeries, map_sum, map_mul, seriesEquiv_var,
    seriesEquiv_rightDeriv, tderEquiv_apply]

/-- **The divergences agree.** -/
theorem mk_divergenceSeries (u : Canon.TangentialDerivation K n) :
    KV.tr.mk (seriesEquiv u.divergenceSeries) = KV.div (tderEquiv u).1 := by
  rw [seriesEquiv_divergenceSeries, map_sum, KV.div, LinearMap.sum_apply]
  rfl

/-- The powers of a tangential derivation act on series in the same way. -/
theorem seriesEquiv_toEnd_pow (u : Canon.TangentialDerivation K n) (k : ℕ)
    (s : Canon.FreeSeries K (Fin n)) : seriesEquiv ((u.toEnd ^ k) s) =
      (KV.tupleDer (tderEquiv u).1 ^ k) (seriesEquiv s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, seriesEquiv_toEnd, ih]

/-- **The Jacobians agree**: the class of the series `jacobianSeries u` is the official Jacobian of
the exponential of the tangential derivation `u`. -/
theorem mk_jacobianSeries [CharZero K] [Algebra ℚ K] (u : Canon.TangentialDerivation K n) :
    KV.tr.mk (seriesEquiv u.jacobianSeries) = KV.jac (tderEquiv u).1 := by
  rw [Canon.TangentialDerivation.jacobianSeries, Canon.evalOperator_apply,
    seriesEquiv_seriesSum, KV.jac]
  refine congrArg (fun f => KV.tr.mk (KV.Ass.sum f)) (funext fun k => ?_)
  rw [map_smul, seriesEquiv_toEnd_pow, seriesEquiv_divergenceSeries]
  simp [Canon.TangentialDerivation.jacobianKernel]

end Published3.Links.KashiwaraVergne
