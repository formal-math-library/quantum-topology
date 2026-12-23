/-
Families of flat branes.
-/
import Canon.Lemmas.Manifold.Sum
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatBrane

/-!
# Families of flat branes

Chains of flat branes that depend smoothly on a parameter, that bend with a corner, and that come
back from infinity.

## Main results

* `SkeinCount.Flat.contMDiff_chainMap_family`: chains whose profiles depend smoothly on a parameter.
* `SkeinCount.Flat.false_of_corner`: no reparametrisation smoothes a corner.
* `SkeinCount.Flat.not_isClosed_return`: the chains that come back from infinity.
-/

open Filter Set Topology
open SkeinsOnBranes.Flat (Chain)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.Flat

/-- Chains whose profiles depend smoothly on a parameter depend smoothly on it. -/
theorem contMDiff_chainMap_family {a b : ℝ → ℝ → ℝ}
    (ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 q.2)
    (hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => b q.1 q.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : ℝ × Chain => chainMap (a q.1) (b q.1) q.2 := by
  have key : ∀ e : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : ℝ × EuclideanHalfSpace 4 => halfMap e (a q.1) (b q.1) q.2.val := fun e =>
    (contDiff_halfMap e ha hb).contMDiff.comp
      (contMDiff_fst.prodMk_space ((ModelWithCorners.contMDiff (I := 𝓡∂ 4)).comp contMDiff_snd))
  have h1 : (fun q : ℝ × Chain => chainMap (a q.1) (b q.1) q.2) =
      Sum.elim (fun q : ℝ × EuclideanHalfSpace 4 => halfMap 1 (a q.1) (b q.1) q.2.val)
        (fun q : ℝ × EuclideanHalfSpace 4 => halfMap (-1) (a q.1) (b q.1) q.2.val) ∘
        Equiv.prodSumDistrib ℝ (EuclideanHalfSpace 4) (EuclideanHalfSpace 4) := by
    funext ⟨s, w⟩
    rcases w with v | v <;> rfl
  have h2 := ((key 1).sumElim (key (-1))).comp (Diffeomorph.contMDiff_prodSumDistrib _ _ _ _ _ _)
  exact h1 ▸ h2

/-- The profiles `(s t², t)`. -/
theorem isProfile_bend (s : ℝ) : IsProfile (fun t => s * t ^ 2) id where
  contDiff_fst := by fun_prop
  contDiff_snd := contDiff_id
  fst_zero := by simp
  snd_zero := rfl
  deriv_fst := by simp
  deriv_snd := by simp
  ne_zero _ ht := Or.inr ht.ne'
  tendsto := tendsto_atTop_mono
    (fun t => (le_abs_self t).trans (le_add_of_nonneg_left (abs_nonneg _))) tendsto_id

/-- On the bent chain the second imaginary part is determined by the third. -/
theorem im_chainMap_bend (s : ℝ) (w : Chain) : (chainMap (fun t => s * t ^ 2) id w 1).im =
    s * (chainMap (fun t => s * t ^ 2) id w 2).im ^ 2 := by
  rcases w with v | v <;> simp [chainMap, im_halfMap_one, im_halfMap_two]

/-- A smooth family of maps onto chains does not bend with a corner. -/
theorem false_of_corner {φ : ℝ → Chain → Chain} (h0 : Function.Surjective (φ 0))
    (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun q : ℝ × Chain => chainMap (fun t => |q.1| * t ^ 2) id (φ q.1 q.2)) : False := by
  obtain ⟨w, hw⟩ := h0 (Sum.inl ⟨EuclideanSpace.single 0 1, by simp⟩)
  have hs : ContDiff ℝ ∞ fun s : ℝ => chainMap (fun t => |s| * t ^ 2) id (φ s w) :=
    (h.comp (contMDiff_id.prodMk (contMDiff_const (c := w)))).contDiff
  have hd : ∀ k, DifferentiableAt ℝ
      (fun s : ℝ => (chainMap (fun t => |s| * t ^ 2) id (φ s w) k).im) 0 := fun k =>
    (Complex.imCLM.contDiff.comp (contDiff_pi.1 hs k)).differentiable (by simp) 0
  have h2 : (chainMap (fun t => |(0 : ℝ)| * t ^ 2) id (φ 0 w) 2).im = 1 := by
    simp [hw, chainMap, halfMap]
  refine not_differentiableAt_abs_zero (((hd 1).div ((hd 2).pow 2)
    (pow_ne_zero 2 (h2.trans_ne one_ne_zero))).congr_of_eventuallyEq ?_)
  filter_upwards [(hd 2).continuousAt.eventually_ne (h2.trans_ne one_ne_zero)] with s hs
  simp only [Pi.div_apply, Pi.pow_apply, im_chainMap_bend]
  field_simp

/-- The profiles `(t² / (1 + t²), t (1 - s t)²)`, which come back at `t = 1 / s`. -/
theorem isProfile_return (s : ℝ) :
    IsProfile (fun t => t ^ 2 / (1 + t ^ 2)) fun t => t * (1 - s * t) ^ 2 where
  contDiff_fst := by
    refine ContDiff.div (by fun_prop) (by fun_prop) fun t => by positivity
  contDiff_snd := by fun_prop
  fst_zero := by simp
  snd_zero := by simp
  deriv_fst := by
    have h := ((hasDerivAt_id (0 : ℝ)).pow 2).div (((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1)
      (by simp)
    exact h.deriv.trans (by simp)
  deriv_snd := by
    have h := (hasDerivAt_id (0 : ℝ)).mul
      ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_sub 1).pow 2)
    exact h.deriv.trans (by simp)
  ne_zero t ht := Or.inl (by positivity)
  tendsto := by
    refine tendsto_atTop_mono' atTop (f₁ := id) ?_ tendsto_id
    rcases eq_or_ne s 0 with rfl | hs
    · filter_upwards with t
      simpa using (le_abs_self t).trans (le_add_of_nonneg_left (abs_nonneg _))
    · filter_upwards [eventually_ge_atTop (2 / |s|), eventually_ge_atTop 0] with t ht ht0
      have h1 : 2 ≤ |s * t| := by
        rw [abs_mul, abs_of_nonneg ht0]
        rwa [div_le_iff₀' (abs_pos.2 hs)] at ht
      have h2 : 1 ≤ (1 - s * t) ^ 2 := by
        rw [one_le_sq_iff_one_le_abs, abs_sub_comm]
        have := abs_sub_abs_le_abs_sub (s * t) 1
        rw [abs_one] at this
        linarith
      refine le_add_of_nonneg_of_le (abs_nonneg _) ?_
      rw [abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_right ht0 h2

/-- The chains that come back from infinity do not sweep out a closed set of times and points. -/
theorem not_isClosed_return : ¬ IsClosed {q : ℝ × (Fin 3 → ℂ) | q.2 ∈
    range (chainMap (fun t => t ^ 2 / (1 + t ^ 2)) fun t => t * (1 - q.1 * t) ^ 2)} := by
  intro h
  let x : ℕ → ℝ := fun n => n + 1
  have hx : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n => (x n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hx
  have h1 : Tendsto (fun n => x n ^ 2 / (1 + x n ^ 2)) atTop (𝓝 1) := by
    have h2 := ((h0.pow 2).const_add 1).inv₀ (by simp)
    refine (by simpa using h2 : Tendsto _ _ (𝓝 (1 : ℝ))).congr fun n => ?_
    have h3 : x n ≠ 0 := by positivity
    field_simp
    ring
  have h2 := h.mem_of_tendsto (b := atTop) (f := fun n => ((x n)⁻¹,
    (![0, ((x n ^ 2 / (1 + x n ^ 2) : ℝ) : ℂ) * Complex.I, 0] : Fin 3 → ℂ)))
    (x := (0, ![0, Complex.I, 0])) (h0.prodMk_nhds (tendsto_pi_nhds.2 fun k => ?_))
    (.of_forall fun n => ?_)
  · obtain ⟨w, hw⟩ := h2
    have h3 : (chainMap (fun t => t ^ 2 / (1 + t ^ 2)) (fun t => t * (1 - 0 * t) ^ 2) w 1).im = 1 :=
      (congrArg (fun z : Fin 3 → ℂ => (z 1).im) hw).trans (by simp)
    have h4 : ∀ t : ℝ, t ^ 2 / (1 + t ^ 2) ≠ 1 := fun t ht => by
      rw [div_eq_one_iff_eq (by positivity)] at ht
      linarith
    rcases w with v | v
    · exact h4 (v.val 0) ((im_halfMap_one 1 (fun t => t ^ 2 / (1 + t ^ 2))
        (fun t => t * (1 - 0 * t) ^ 2) v.val).symm.trans h3)
    · exact h4 (v.val 0) ((im_halfMap_one (-1) (fun t => t ^ 2 / (1 + t ^ 2))
        (fun t => t * (1 - 0 * t) ^ 2) v.val).symm.trans h3)
  · fin_cases k
    · exact tendsto_const_nhds
    · simpa using ((Complex.continuous_ofReal.tendsto 1).comp h1).mul_const Complex.I
    · exact tendsto_const_nhds
  · have h3 : x n ≠ 0 := by positivity
    refine ⟨(Sum.inl ⟨EuclideanSpace.single 0 (x n), by simp [x]; positivity⟩ : Chain), ?_⟩
    funext k
    change halfMap 1 (fun t => t ^ 2 / (1 + t ^ 2)) (fun t => t * (1 - (x n)⁻¹ * t) ^ 2)
      (EuclideanSpace.single 0 (x n)) k = _
    fin_cases k <;> simp [halfMap, h3]

end SkeinCount.Flat
