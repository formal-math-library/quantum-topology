/-
Noncommutative series, the Campbell–Hausdorff series and the operators `∂_k`: the version of the
proofs and the official one.
-/
import Canon.KashiwaraVergne.FreeLie
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Other.Proofs.Lemmas.FiniteType.KashiwaraVergne.Divergence

/-!
# Noncommutative formal series of the Kashiwara–Vergne problem

The proofs and the official definitions both take formal series in noncommuting variables as the
degree completion of the free algebra.  The two algebras are isomorphic by an isomorphism that
keeps the coefficients of all words, and it carries the exponential, the logarithm, the
Campbell–Hausdorff series and the operators `∂_k` of the proofs to the official ones.

## Main results

* `Published2.Links.KashiwaraVergne.completionEquiv`: the degree completions of a graded algebra.
* `Published2.Links.KashiwaraVergne.seriesEquiv`: the algebras of noncommutative series.
* `Published2.Links.KashiwaraVergne.seriesEquiv_rightDeriv`: the operators `∂_k`.
* `Published2.Links.KashiwaraVergne.seriesEquiv_bch`: the Campbell–Hausdorff series.
-/

noncomputable section

namespace Published2.Links.KashiwaraVergne

section Completion

/-- The degree completion of a graded algebra in the proofs is the official one: both consist of
the power series whose coefficient of degree `n` is homogeneous of degree `n`. -/
def completionEquiv {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜] :
    Canon.gradedCompletion 𝒜 ≃ₐ[R] GradedCompletion 𝒜 :=
  Subalgebra.equivOfEq _ _ (SetLike.ext fun _ => Iff.rfl)

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜]

/-- The exponentials of a series without constant term agree. -/
theorem completionEquiv_exp (x : Canon.gradedCompletion 𝒜)
    (hx : Canon.GradedCompletion.component 0 x = 0) :
    completionEquiv 𝒜 (Canon.GradedCompletion.exp x hx) =
      GradedCompletion.exp (completionEquiv 𝒜 x) := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  refine (Canon.GradedCompletion.component_evalSeries x hx (PowerSeries.exp R) d).trans ?_
  rw [GradedCompletion.exp, PowerSeries.coeff_mk]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_exp, one_div]
  rfl

/-- The logarithms of a series with constant term one agree. -/
theorem completionEquiv_log (x : Canon.gradedCompletion 𝒜)
    (hx : Canon.GradedCompletion.component 0 x = 1) :
    completionEquiv 𝒜 (Canon.GradedCompletion.log x hx) =
      GradedCompletion.log (completionEquiv 𝒜 x) := by
  have h0 : Canon.GradedCompletion.component 0 (x - 1) = 0 := by
    rw [map_sub, hx, Canon.GradedCompletion.component_one, if_pos rfl, sub_self]
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  refine (Canon.GradedCompletion.component_evalSeries (x - 1) h0 _ d).trans ?_
  rw [GradedCompletion.log, PowerSeries.coeff_mk, Finset.sum_range_succ', PowerSeries.coeff_mk,
    if_pos rfl, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mk, if_neg k.succ_ne_zero, pow_succ, pow_succ, mul_assoc, neg_one_mul,
    neg_neg, mul_one, Nat.cast_succ]
  rfl

end Completion

section Series

variable {K : Type*} [Field K] {X : Type*}

variable (K X) in
/-- The algebra of noncommutative formal series of the proofs is the official one. -/
def seriesEquiv : Canon.FreeSeries K X ≃ₐ[K] KV.Ass K X :=
  completionEquiv (Canon.freeGrading K X)

/-- The isomorphism keeps the coefficients of all words. -/
theorem coeff_seriesEquiv (w : List X) (a : Canon.FreeSeries K X) :
    KV.Ass.coeff w (seriesEquiv K X a) = Canon.FreeSeries.coeff w a :=
  rfl

/-- The isomorphism keeps the variables. -/
theorem seriesEquiv_var (i : X) : seriesEquiv K X (Canon.FreeSeries.var i) = KV.Ass.gen i := by
  classical
  refine KV.Ass.ext fun w => ?_
  rw [coeff_seriesEquiv, Canon.FreeSeries.coeff_var, KV.Ass.coeff_gen]

/-- **The operators `∂_k` agree.**  The isomorphism of the algebras of series carries the part of a
series to the left of a final letter `k`, in the sense of the proofs, to the official one. -/
theorem seriesEquiv_rightDeriv [Fintype X] [DecidableEq X] (k : X) (a : Canon.FreeSeries K X) :
    seriesEquiv K X (Canon.FreeSeries.rightDeriv k a) =
      KV.Ass.partialDeriv k (seriesEquiv K X a) := by
  refine KV.Ass.ext fun w => ?_
  rw [coeff_seriesEquiv, Canon.FreeSeries.coeff_rightDeriv, KV.Ass.coeff_partialDeriv,
    coeff_seriesEquiv]

/-- The operators `∂_k` agree as linear maps: the isomorphism of the algebras of series conjugates
one into the other. -/
theorem conj_rightDerivHom [Fintype X] [DecidableEq X] (k : X) :
    (seriesEquiv K X).toLinearEquiv.conj (Canon.FreeSeries.rightDerivHom k) =
      KV.Ass.partialDeriv k := by
  refine LinearMap.ext fun a => ?_
  exact (seriesEquiv_rightDeriv k _).trans
    (congrArg (KV.Ass.partialDeriv k) ((seriesEquiv K X).apply_symm_apply a))

/-- **The Campbell–Hausdorff series agree.**  The series of the proofs is the official
`log (exp x * exp y)` of the two variables. -/
theorem seriesEquiv_bch [CharZero K] :
    seriesEquiv K (Fin 2) (Canon.FreeSeries.bch K) =
      KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1) := by
  rw [Canon.FreeSeries.bch, KV.ch, ← seriesEquiv_var, ← seriesEquiv_var]
  refine (completionEquiv_log _ _).trans (congrArg GradedCompletion.log ?_)
  rw [map_mul, completionEquiv_exp, completionEquiv_exp]
  rfl

end Series

end Published2.Links.KashiwaraVergne
