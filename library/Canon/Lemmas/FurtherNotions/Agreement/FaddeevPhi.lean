/-
Faddeev's quantum dilogarithm as the extension of a quotient of infinite products.
-/
import Canon.Lemmas.FurtherNotions.Agreement.DilogarithmHolomorphic
import Canon.Lemmas.FurtherNotions.Agreement.DilogarithmProducts
import Canon.FurtherNotions.Agreement.QuantumDilogarithm

/-!
# The two definitions of the quantum dilogarithm

The quantum dilogarithm is defined as a quotient of infinite products, which extends to further
parameters.  The function `Complex.faddeevPhiC`, which is given by an integral, is this extension.

## Main results

* `FurtherNotions.quantumDilogarithm_eq_faddeevPhiC`: the two functions agree for `Im b² > 0`.
* `FurtherNotions.tendsto_quantumDilogarithm`: for real `b` the limit is `Complex.faddeevPhi`.
-/

open Complex Filter Topology
open FurtherTheorems.StateIntegral (infProd differentiable_infProd exists_norm_inv_infProd_le
  im_nome_pos)

open scoped Real

namespace FurtherNotions

/-- The function given by the integral is meromorphic, with the value `0` at the poles. -/
theorem meromorphicNFAt_faddeevPhiC {b : ℂ} (hb : 0 < b.re) (x : ℂ) :
    MeromorphicNFAt (faddeevPhiC b) x := by
  have hw := AndersenKashaev.width_pos hb
  have key {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hx : x ∈ U)
      (hf : ∀ y ∈ U, DifferentiableAt ℂ f y) : MeromorphicNFAt f x :=
    (DifferentiableOn.analyticAt (fun y hy => (hf y hy).differentiableWithinAt)
      (hU.mem_nhds hx)).meromorphicNFAt
  rcases lt_or_ge x.im (AndersenKashaev.width b / 2) with h | h
  · exact key (isOpen_lt continuous_im continuous_const) h fun y hy =>
      (FaddeevPhi.differentiableAt_of_im_lt hb hy).comp (f := fun x : ℂ => (b, x)) y (by fun_prop)
  · refine meromorphicNFAt_inv.1 (key (isOpen_lt continuous_const continuous_im)
      (show -(AndersenKashaev.width b / 2) < x.im by linarith) fun y hy => ?_)
    exact (FaddeevPhi.differentiableAt_inv hb hy).comp (f := fun x : ℂ => (b, x)) y (by fun_prop)

/-- **The quotient of the infinite products is the function given by the integral.** -/
theorem quantumDilogarithm_eq_faddeevPhiC {b : dilogParameters} (hb : 0 < b.1.re) :
    quantumDilogarithm b = faddeevPhiC b := by
  have h0 : b.1 ≠ 0 := ne_zero_of_re_pos hb
  have him : 0 < b.1.im := by
    have h : 0 < (b.1 ^ 2).im := b.2
    rw [sq, mul_im, mul_comm b.1.im, ← two_mul] at h
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h two_pos.le) hb.le
  have hq := (im_nome_pos hb him).2
  have hd := differentiable_infProd hq
  obtain ⟨C, hC⟩ := exists_norm_inv_infProd_le (c := 0) hq (by simpa using hq)
  refine toMeromorphicNFOn_univ_eq (meromorphicNFAt_faddeevPhiC hb) fun x => ?_
  have h : ∀ᶠ y in 𝓝[≠] x, infProd (-1) b.1⁻¹ y ≠ 0 := by
    refine (hd.analyticAt x).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
    exact (hC 0 (by simp)).1 (((differentiableOn_univ.2 hd).analyticOnNhd isOpen_univ
      ).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x) h
        (Set.mem_univ 0))
  filter_upwards [h] with y hy
  exact (faddeevPhiC_eq_tprod_div hb b.2 (by rwa [tprod_denominator h0])).symm

/-- **For real `b` the quantum dilogarithm is the limit of the quotients**, away from the poles. -/
theorem tendsto_quantumDilogarithm {b : ℝ} (hb : 0 < b) {x : ℂ}
    (hx : ∀ m n : ℕ, x ≠ dilogPole b + m * (I * b) + n * (I * (b : ℂ)⁻¹)) :
    Tendsto (fun a => quantumDilogarithm a x) (comap Subtype.val (𝓝 (b : ℂ)))
      (𝓝 (faddeevPhi b x)) := by
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have h : Tendsto (fun a => faddeevPhiC a x) (𝓝 (b : ℂ)) (𝓝 (faddeevPhi b x)) := by
    rw [← AndersenKashaev.faddeevPhiC_ofReal hb x]
    exact ContinuousAt.comp (f := fun a : ℂ => (a, x)) (g := fun p : ℂ × ℂ => faddeevPhiC p.1 p.2)
      (differentiableAt_faddeevPhiC hb' hx).continuousAt (by fun_prop)
  refine (h.comp tendsto_comap).congr' ?_
  filter_upwards [tendsto_comap.eventually
    (continuous_re.continuousAt.eventually_const_lt hb')] with a ha
  exact (congrFun (quantumDilogarithm_eq_faddeevPhiC ha) x).symm

end FurtherNotions
