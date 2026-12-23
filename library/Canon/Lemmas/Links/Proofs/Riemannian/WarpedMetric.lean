import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.Riemannian.WarpedMetric
import Canon.Riemannian.Christoffel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Doubly warped metrics and their Christoffel symbols

The official metric `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³` is `Published3.Riemannian.warpedMetric`;
the proofs call it `Riemannian.warpedMetric`. Its Christoffel symbols are `Riemannian.christoffel`
of this metric, and `Riemannian.warpedChristoffel` is a closed form for them. The closed form is
right at the points where `f` and `h` are differentiable and do not vanish. Where the metric
degenerates the two can differ, and also where `f` or `h` is not differentiable: the metric knows
only the squares of `f` and `h`.

## Main results

* `Published.Links.WarpedMetric.warpedMetric_eq`: the two metrics are equal.
* `Published.Links.WarpedMetric.warpedChristoffel_eq`: the closed form gives the symbols.
* `Published.Links.WarpedMetric.exists_warpedChristoffel_ne`: a degenerate point where it does not.
* `Published.Links.WarpedMetric.exists_warpedChristoffel_ne_of_ne_zero`: a point where the metric is
  smooth and nondegenerate, `f` is not continuous, and the closed form is wrong.
-/

namespace Published.Links.WarpedMetric

open _root_.Riemannian

/-- The metric `Riemannian.warpedMetric` is the official metric
`Published3.Riemannian.warpedMetric`, for all functions `f` and `h` and at every point. -/
theorem warpedMetric_eq (f h : ℝ → ℝ) : warpedMetric f h = Published3.Riemannian.warpedMetric f h :=
  rfl

/-- The closed form `Riemannian.warpedChristoffel` gives the Christoffel symbols
`Riemannian.christoffel` of the metric `dr² + f(r)² dμ² + h(r)² dλ²`, at every point where `f` and
`h` are differentiable and do not vanish. -/
theorem warpedChristoffel_eq {f h : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : EuclideanSpace ℝ (Fin 3)) :
    warpedChristoffel f h y u v = christoffel (Published3.Riemannian.warpedMetric f h) y u v := by
  have h := inverse_warpedMetric_koszul hf hh hf0 hh0 (1 / 2) u v
  rw [mul_one_div_cancel two_ne_zero, one_smul] at h
  exact h.symm

/-- Where the metric degenerates, the closed form `Riemannian.warpedChristoffel` and the Christoffel
symbols `Riemannian.christoffel` can differ: for `dr² + r² dμ² + (r + 1)² dλ²` at the origin the
former is not zero and the latter is. -/
theorem exists_warpedChristoffel_ne :
    ∃ (f h : ℝ → ℝ) (y u v : EuclideanSpace ℝ (Fin 3)),
      Differentiable ℝ f ∧ Differentiable ℝ h ∧
        warpedChristoffel f h y u v ≠
          christoffel (Published3.Riemannian.warpedMetric f h) y u v := by
  refine ⟨fun r => r, fun r => r + 1, 0, EuclideanSpace.single 2 1, EuclideanSpace.single 2 1,
    differentiable_id, differentiable_id.add_const 1, fun h => ?_⟩
  have h0 : ¬ (warpedMetric (fun r => r) (fun r => r + 1) 0).IsInvertible := by
    rintro ⟨e, he⟩
    have h1 : e (EuclideanSpace.single 1 1) = 0 := by
      refine (DFunLike.congr_fun he (EuclideanSpace.single 1 1)).trans ?_
      ext w
      rw [warpedMetric_apply]
      simp
    simpa using e.injective (h1.trans (map_zero e).symm)
  rw [← warpedMetric_eq, christoffel, ContinuousLinearMap.inverse_of_not_isInvertible h0] at h
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  simp [warpedChristoffel] at h2

/-- Where `f` is not differentiable, the closed form `Riemannian.warpedChristoffel` and the
Christoffel symbols `Riemannian.christoffel` can differ although neither `f` nor `h` vanishes: take
`f = -exp` on the negative numbers, `f = exp` on the others, and `h = 1`. The metric is
`dr² + exp(r)² dμ² + dλ²`, with a symbol `-1` at the origin where the closed form gives `0`. -/
theorem exists_warpedChristoffel_ne_of_ne_zero :
    ∃ (f h : ℝ → ℝ) (y u v : EuclideanSpace ℝ (Fin 3)), (∀ r, f r ≠ 0) ∧ (∀ r, h r ≠ 0) ∧
      warpedChristoffel f h y u v ≠ christoffel (Published3.Riemannian.warpedMetric f h) y u v := by
  let f (r : ℝ) : ℝ := if r < 0 then -Real.exp r else Real.exp r
  have hf : Published3.Riemannian.warpedMetric f (fun _ => 1) =
      Published3.Riemannian.warpedMetric Real.exp fun _ => 1 := by
    have h (r : ℝ) : f r ^ 2 = Real.exp r ^ 2 := by
      simp only [f]
      split_ifs
      · exact neg_sq _
      · rfl
    funext y
    simp only [Published3.Riemannian.warpedMetric, h]
  have hd : deriv f 0 = 0 := by
    refine deriv_zero_of_not_differentiableAt fun hd => ?_
    have h1 : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds (f 0)) :=
      hd.continuousAt.continuousWithinAt
    have h2 : Filter.Tendsto f (nhdsWithin 0 (Set.Iio 0)) (nhds (-Real.exp 0)) := by
      refine Filter.Tendsto.congr' ?_ (Real.continuous_exp.neg.continuousWithinAt (x := 0))
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (if_pos hr).symm
    have h3 := tendsto_nhds_unique h1 h2
    norm_num [f] at h3
  refine ⟨f, fun _ => 1, 0, EuclideanSpace.single 1 1, EuclideanSpace.single 1 1, fun r => ?_,
    fun _ => one_ne_zero, fun h => ?_⟩
  · simp only [f]
    split_ifs
    · exact neg_ne_zero.2 (Real.exp_ne_zero r)
    · exact Real.exp_ne_zero r
  · rw [hf, ← warpedChristoffel_eq Real.differentiableAt_exp (differentiableAt_const 1)
      (Real.exp_ne_zero _) one_ne_zero] at h
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    simp [warpedChristoffel, hd] at h2

end Published.Links.WarpedMetric
