import Canon.Lemmas.SharedLemmas.Bridges.ClusterIntertwiner.Proofs
import Canon.Published.Cluster.MonomialOperator

/-!
# The monomial part of a quantum mutation in two realisations

Fock and Goncharov represent the Heisenberg algebra of a feed on the square-integrable functions of
the logarithms `a_p` of the positive coordinates in two ways, which they number (68) and (78).  The
monomial part of the intertwiner of a mutation is the operator
`ClusterAlgebra.Feed.mutationIntertwinerPrime` in the first realisation and
`Published.Cluster.monomialOperator` in the second.  The second is the plain pull-back along a
linear map, the first is the pull-back along the same map between two quadratic phases.

## Main definitions

* `Published.Links.MonomialOperator.quadraticPhase`: the multiplication by the quadratic phase of a
  feed.

## Main results

* `Published.Links.MonomialOperator.mutationIntertwinerPrime_eq`: the first operator is the second
  one between the quadratic phases of the two feeds.
* `Published.Links.MonomialOperator.exists_mutationIntertwinerPrime_ne`: the two operators are not
  always equal.
-/

noncomputable section

open MeasureTheory ClusterAlgebra ClusterAlgebra.Feed ClusterAlgebra.Feed.ClusterFeedAgreement
open SharedLemmas.ClusterIntertwiner Published.Cluster

namespace Published.Links.MonomialOperator

variable {I : Type} [Fintype I]

/-- The multiplication by the function `exp (i ∑ d_p |ε_pr| a_p a_r / 8πħ)` of a feed. -/
def quadraticPhase (i : Feed I) (ħ : ℝ) : logFeedL2 I ≃ₗᵢ[ℂ] logFeedL2 I :=
  Lp.circleMul (Circle.exp.comp (gaugeExponent i ħ))

variable [DecidableEq I]

/-- **The operators `ClusterAlgebra.Feed.mutationIntertwinerPrime` and
`Published.Cluster.monomialOperator` agree up to the quadratic phases of the feeds**: for every feed
`i` with integral multipliers, every real `ħ` and every direction `k`, the first operator is the
phase of the mutated feed, followed by the second operator for the identity bijection of the index
sets, followed by the inverse of the phase of `i`. -/
theorem mutationIntertwinerPrime_eq (i : Feed I) (ħ : ℝ) (k : I) :
    i.mutationIntertwinerPrime ħ k = (quadraticPhase (i.mutate k) ħ).trans
      ((monomialOperator (toRational i) k (.refl I)).trans (quadraticPhase i ħ).symm) := by
  ext1 h
  refine (quadraticPhase i ħ).injective ?_
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_circleMul_apply (Circle.exp.comp (gaugeExponent i ħ))
      (i.mutationIntertwinerPrime ħ k h),
    coeFn_mutationIntertwinerPrime i ħ k h,
    (toRational i).coeFn_mutationPullback k (quadraticPhase (i.mutate k) ħ h),
    (LinearMap.measurePreserving_volume_of_involutive
      ((toRational i).logMutationPrime_involutive k)).quasiMeasurePreserving.ae
        (Lp.coeFn_circleMul_apply (Circle.exp.comp (gaugeExponent (i.mutate k) ħ)) h)]
    with a h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ (h3.trans h4).symm)
  rw [h2, ← mul_assoc, ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← Circle.coe_mul,
    ← Circle.exp_add, add_sub_cancel, logMutationPrime_toRational]

/-- The feed of type `A₂`. -/
def feedA₂ : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d _ := 1
  d_pos _ := one_pos
  skew := by decide

/-- The two operators differ for a mutation of the feed of type `A₂`: there the quotient of the
quadratic phases is the function `exp (-i a₀ a₁ / 2πħ)`. -/
theorem exists_mutationIntertwinerPrime_ne :
    ∃ (i : Feed (Fin 2)) (ħ : ℝ) (k : Fin 2),
      i.mutationIntertwinerPrime ħ k ≠ monomialOperator (toRational i) k (.refl (Fin 2)) := by
  refine ⟨feedA₂, 1, 0, fun heq => ?_⟩
  set μ := feedA₂.logMutatePrime 0
  have hμ : Continuous μ := μ.continuous_of_finiteDimensional
  set φ : (Fin 2 → ℝ) → ℝ := fun a =>
    gaugeExponent (feedA₂.mutate 0) 1 (μ a) - gaugeExponent feedA₂ 1 a
  have hφ (a) : φ a = -(a 0 * a 1) / (2 * Real.pi) := by
    simp [φ, μ, gaugeExponent, feedA₂, Feed.mutate, logMutatePrime, alphaMinus, Fin.sum_univ_two]
    ring
  let b : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
  let U : Set (Fin 2 → ℝ) := {a | μ a ∈ Metric.ball (μ b) 1 ∧ Circle.exp (φ a) ≠ 1}
  have hU : IsOpen U := (Metric.isOpen_ball.preimage hμ).inter
    (isOpen_ne_fun (Circle.exp.continuous.comp (by fun_prop)) continuous_const)
  have hU0 : volume U = 0 := by
    let f : logFeedL2 (Fin 2) :=
      indicatorConstLp 2 (measurableSet_ball (x := μ b) (ε := 1)) measure_ball_lt_top.ne 1
    have hf : f =ᵐ[volume] (Metric.ball (μ b) 1).indicator fun _ => (1 : ℂ) :=
      indicatorConstLp_coeFn
    have h := (coeFn_mutationIntertwinerPrime feedA₂ 1 0 f).symm.trans
      ((DFunLike.congr_fun heq f ▸ .rfl : _ =ᵐ[volume] _).trans
        ((toRational feedA₂).coeFn_mutationPullback 0 f))
    refine measure_mono_null (fun a ha => ?_) (ae_iff.1 (h.and
      ((LinearMap.measurePreserving_volume_of_involutive
        ((toRational feedA₂).logMutationPrime_involutive 0)).quasiMeasurePreserving.ae hf)))
    rintro ⟨h1, h2⟩
    have hμa : (toRational feedA₂).logMutationPrime 0 a = μ a := logMutationPrime_toRational ..
    rw [hμa, Set.indicator_of_mem ha.1] at h2
    have h3 : (Circle.exp (φ a) : ℂ) * f (μ a) = f (μ a) := h1.trans (congrArg f hμa)
    rw [h2, mul_one] at h3
    exact ha.2 (Circle.ext h3)
  have hb : b ∈ U := by
    refine ⟨Metric.mem_ball_self one_pos, fun h => ?_⟩
    have hb : φ b = -Real.pi := by
      rw [hφ]
      simp [b]
      field_simp
    rw [hb, Circle.exp_neg, inv_eq_one] at h
    have : (-1 : ℂ) = 1 := by simpa using congrArg Subtype.val h
    norm_num at this
  rw [hU.eq_empty_of_measure_zero hU0] at hb
  exact hb

end Published.Links.MonomialOperator
