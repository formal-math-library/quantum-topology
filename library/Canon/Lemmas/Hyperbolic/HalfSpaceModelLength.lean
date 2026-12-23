/-
Lengths of curves in the upper half-space model of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpaceCoord
import Canon.Lemmas.Hyperbolic.Rigidity.HyperboloidLength

/-!
# The distance of the upper half-space model is the Riemannian distance

The hyperbolic distance of the upper half-space, `cosh d(x, y) = 1 + |x - y|² / (2 xₙ yₙ)`, is the
least length of a curve from `x` to `y` for the metric `Hyperbolic.HalfSpaceModel.metric`.  The
proof reads the half-space in the coordinates of the hyperboloid, where the shortest curves are
known.

## Main results

* `Hyperbolic.HalfSpaceModel.metric_coord`: the coordinates carry one metric to the other.
* `Hyperbolic.HalfSpaceModel.isLeast_length`: the distance is the least length.
-/

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HalfSpaceModel

open HyperboloidCoord (time)

variable {n : ℕ}

/-- The coordinates of the hyperboloid as a combination of the point and the vertical vector. -/
theorem coord_eq (x : HalfSpaceModel n) : coord x = x.height⁻¹ • x.1 +
    ((‖x.1‖ ^ 2 - 1) / (2 * x.height) - 1) • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  have hx : x.height ≠ 0 := x.2.ne'
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have h : x.1 (Fin.last n) = x.height := rfl
    simp [coord, h, hx]
  · simp [coord, div_eq_inv_mul]

/-- The difference of the last coordinates of the hyperboloid is the inverse of the height. -/
theorem time_coord_sub (x : HalfSpaceModel n) :
    time (coord x) - coord x (Fin.last n) = x.height⁻¹ := by
  have hx : x.height ≠ 0 := x.2.ne'
  have h : coord x (Fin.last n) = (‖x.1‖ ^ 2 - 1) / (2 * x.height) := by simp [coord]
  rw [h, time_coord]
  field_simp
  ring

/-- A point as a combination of its coordinates of the hyperboloid and the vertical vector. -/
theorem eq_smul_coord (x : HalfSpaceModel n) :
    x.1 = (time (coord x) - coord x (Fin.last n))⁻¹ •
      (coord x + (1 - coord x (Fin.last n)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
  have hx : x.height ≠ 0 := x.2.ne'
  have h : coord x (Fin.last n) = (‖x.1‖ ^ 2 - 1) / (2 * x.height) := by simp [coord]
  rw [time_coord_sub, inv_inv, h, coord_eq, add_assoc, ← add_smul, sub_add_sub_cancel', sub_self,
    zero_smul, add_zero, smul_smul, mul_inv_cancel₀ hx, one_smul]

/-- **The coordinates of the hyperboloid carry the metric of the half-space to that of the
hyperboloid**, in the form for the velocity of a curve. -/
theorem metric_coord {γ : ℝ → HalfSpaceModel n} {u : EuclideanSpace ℝ (Fin (n + 1))} {S : Set ℝ}
    {t : ℝ} (h : HasDerivWithinAt (fun t => (γ t).1) u S t) :
    ∃ w, HasDerivWithinAt (fun t => coord (γ t)) w S t ∧
      HyperboloidCoord.metric (coord (γ t)) w w = metric (γ t) u u := by
  set e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) 1
  have hee : ⟪e, e⟫ = 1 := by simp [e]
  have hco : ∀ x : HalfSpaceModel n, coord x = x.height⁻¹ • x.1 +
    ((‖x.1‖ ^ 2 - 1) / (2 * x.height) - 1) • e := coord_eq
  have hxe : ∀ s, ⟪(γ s).1, e⟫ = (γ s).height := fun s => inner_single_last _
  have h0 : (γ t).height ≠ 0 := (γ t).2.ne'
  have h1 : HasDerivWithinAt (fun t => (γ t).height) ⟪u, e⟫ S t := by
    simpa [hxe] using h.inner ℝ (hasDerivWithinAt_const t S e)
  have h2 : HasDerivWithinAt (fun t => ‖(γ t).1‖ ^ 2) (2 * ⟪(γ t).1, u⟫) S t := by
    have := h.inner ℝ h
    simp only [real_inner_self_eq_norm_sq, real_inner_comm (γ t).1 u] at this
    rwa [← two_mul] at this
  refine ⟨_, (((h1.inv h0).smul h).add ((((h2.sub_const 1).div (h1.const_mul 2)
    (mul_ne_zero two_ne_zero h0)).sub_const 1).smul_const e)).congr (fun s _ => hco (γ s))
      (hco (γ t)), ?_⟩
  have hm : metric (γ t) u u = ((γ t).height ^ 2)⁻¹ * ⟪u, u⟫ := rfl
  rw [hm, HyperboloidCoord.metric_apply, ← HyperboloidCoord.time_sq, time_coord, hco]
  simp only [Pi.inv_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hee, real_inner_comm (γ t).1 e, hxe, real_inner_comm u e,
    real_inner_comm (γ t).1 u, real_inner_self_eq_norm_sq (γ t).1]
  have hpos : ‖(γ t).1‖ ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- **The distance of the half-space model is the Riemannian distance**: among the `C¹` curves from
`x` to `y` there is a shortest one, and its length is the distance. -/
theorem isLeast_length (x y : HalfSpaceModel n) :
    IsLeast {L : ℝ | ∃ γ : ℝ → HalfSpaceModel n, γ 0 = x ∧ γ 1 = y ∧
        ContDiffOn ℝ 1 (fun t => (γ t).1) (Icc 0 1) ∧
        L = ∫ t in (0 : ℝ)..1, √(metric (γ t) (deriv (fun t => (γ t).1) t)
          (deriv (fun t => (γ t).1) t))} (dist x y) := by
  have hdist : ∀ x y : HalfSpaceModel n, Real.arcosh (HyperboloidCoord.lorentzProd
      (HyperboloidCoord.lift (coord x)) (HyperboloidCoord.lift (coord y))) = dist x y :=
    fun x y => by
      rw [← Real.arcosh_cosh (dist_nonneg (x := x) (y := y)), cosh_dist_coord]
      rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ, h0, h1, hspeed⟩ := HyperboloidCoord.exists_geodesic (coord x) (coord y)
    choose γ hγ using fun t => coord_surjective (σ t)
    have hinj : Function.Injective (coord (n := n)) := fun x y h =>
      Subtype.ext (by rw [eq_smul_coord x, eq_smul_coord y, h])
    have hσn : ContDiff ℝ ∞ fun t => σ t (Fin.last n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff.comp hσ
    have hsm : ContDiff ℝ ∞ fun t => (γ t).1 := by
      simp only [fun t => eq_smul_coord (γ t), hγ]
      refine (((HyperboloidCoord.contDiff_time.comp hσ).sub hσn).inv fun t => ?_).smul
        (hσ.add ((contDiff_const.sub hσn).smul contDiff_const))
      have h := time_coord_sub (γ t)
      rw [hγ] at h
      exact h.trans_ne (inv_ne_zero (γ t).2.ne')
    refine ⟨γ, hinj ((hγ 0).trans h0), hinj ((hγ 1).trans h1), (hsm.of_le (by simp)).contDiffOn, ?_⟩
    rw [intervalIntegral.integral_congr (g := fun _ => dist x y)]
    · simp
    · intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      obtain ⟨w, hw, hm⟩ := metric_coord
        ((hsm.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := univ))
      simp only [hγ] at hw hm
      rw [← (hasDerivWithinAt_univ.1 hw).deriv] at hm
      show √(metric (γ t) _ _) = _
      rw [← hm, (hspeed t ht).1, hdist, Real.sqrt_sq dist_nonneg]
  · rintro _ ⟨γ, rfl, rfl, hγ, rfl⟩
    have hh : ContDiffOn ℝ 1 (fun t => (γ t).height) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).contDiff.comp_contDiffOn hγ
    have hσ : ContDiffOn ℝ 1 (fun t => coord (γ t)) (Icc 0 1) :=
      (((hh.inv fun t _ => (γ t).2.ne').smul hγ).add
        (((((hγ.norm_sq ℝ).sub contDiffOn_const).div (contDiffOn_const.mul hh) fun t _ =>
          mul_ne_zero two_ne_zero (γ t).2.ne').sub contDiffOn_const).smul contDiffOn_const)).congr
            fun t _ => coord_eq (γ t)
    have hcont : ContinuousOn (fun t => √(HyperboloidCoord.metric (coord (γ t))
        (derivWithin (fun t => coord (γ t)) (Icc 0 1) t)
        (derivWithin (fun t => coord (γ t)) (Icc 0 1) t))) (Icc 0 1) := by
      have h1 := hσ.continuousOn
      have h2 := hσ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      simp only [HyperboloidCoord.metric_apply]
      exact ((h2.inner h2).sub (((continuousOn_const.add (h1.norm.pow 2)).inv₀ fun t _ =>
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
          ((h1.inner h2).mul (h1.inner h2)))).sqrt
    have h := HyperboloidCoord.ofReal_arcosh_le_lintegral zero_le_one hσ
    rw [hdist, ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (.of_forall fun t => Real.sqrt_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun t => Real.sqrt_nonneg _)] at h
    refine h.trans_eq ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hd := ((hγ t (Ioo_subset_Icc_self ht)).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    obtain ⟨w, hw, hm⟩ := metric_coord (hd.hasDerivAt.hasDerivWithinAt (s := Icc 0 1))
    simp only [← hm, hw.derivWithin (uniqueDiffOn_Icc zero_lt_one t (Ioo_subset_Icc_self ht))]

end Hyperbolic.HalfSpaceModel

end
