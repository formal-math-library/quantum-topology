/-
Maps of the pair of pants to the circle with prescribed powers on the boundary circles.
-/
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FurtherProofs.GraphManifold.Uniqueness
import Mathlib.Analysis.Complex.Tietze

/-!
# Circle maps of the pair of pants

The pair of pants is the domain `holedAnnulus 1` of the plane.  A product of powers of `z` and of
`z - 3/4` has any exponents with sum zero on the three boundary circles; it becomes equal to the
powers there after multiplication with the exponential of a continuous function.

## Main result

* `GraphManifold.exists_pantsMap`: maps to the circle with given exponents on the boundary circles.
-/

open Topology Manifold3 Complex

noncomputable section

namespace FurtherProofs.GraphManifold

/-- The centre of the hole of the pair of pants. -/
theorem holeCentre_one : holeCentre 1 0 = (3 / 4 : ℝ) := by
  have h : √(1 / 2 + (1 / (4 * ((1 : ℕ) : ℝ))) ^ 2) = 3 / 4 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
    norm_num
  rw [holeCentre, h]
  simp

/-- Functions on the boundary circles of the pair of pants extend. -/
theorem exists_pantsFunction (ℓ : Fin 3 → C(Circle, ℂ)) :
    ∃ L : C(holedAnnulus 1, ℂ), ∀ i u, L (boundaryCircle 1 i u) = ℓ i u := by
  have he : IsClosedEmbedding fun p : Fin 3 × Circle => boundaryCircle 1 p.1 p.2 := by
    refine Continuous.isClosedEmbedding ?_ ?_
    · exact continuous_prod_of_discrete_left.2 continuous_pantsCircle
    · rintro ⟨i, u⟩ ⟨j, v⟩ h
      obtain rfl : i = j := by
        by_contra hij
        exact pantsCircle_ne hij u v h
      exact congrArg (i, ·) (injective_pantsCircle i h)
  obtain ⟨L, hL⟩ := ContinuousMap.exists_extension he
    ⟨fun p => ℓ p.1 p.2, continuous_prod_of_discrete_left.2 fun i => (ℓ i).continuous⟩
  exact ⟨L, fun i u => DFunLike.congr_fun hL (i, u)⟩

/-- The differences between powers of the coordinate of a boundary circle and the values of a
function on the pair of pants have logarithms. -/
theorem exists_logs (a b : ℤ) : ∃ ℓ : Fin 3 → C(Circle, ℂ), ∀ i (u : Circle),
    exp (ℓ i u) * ((boundaryCircle 1 i u : ℂ) ^ a *
      ((boundaryCircle 1 i u : ℂ) - (3 / 4 : ℝ)) ^ b) = (u : ℂ) ^ ![a + b, -a, -b] i := by
  have hexp (z : ℂ) (hz : z ≠ 0) (n : ℤ) : exp (-(n * log z)) * z ^ n = 1 := by
    rw [exp_neg, exp_int_mul, exp_log hz, inv_mul_cancel₀ (zpow_ne_zero _ hz)]
  have hre (r s : ℝ) (hr : |r| < s) (u : Circle) : (s : ℂ) + r * (u : ℂ)⁻¹ ∈ slitPlane := by
    refine Or.inl ?_
    rw [add_re, ofReal_re, re_ofReal_mul, ← Circle.coe_inv]
    have h := (abs_re_le_norm ((u⁻¹ : Circle) : ℂ)).trans_eq (Circle.norm_coe _)
    have h1 := neg_abs_le (r * ((u⁻¹ : Circle) : ℂ).re)
    rw [abs_mul] at h1
    nlinarith [abs_nonneg r]
  have hcont (r s : ℝ) (hr : |r| < s) :
      Continuous fun u : Circle => log ((s : ℂ) + r * (u : ℂ)⁻¹) := by
    refine Continuous.clog ?_ (hre r s hr)
    exact continuous_const.add (continuous_const.mul
      (continuous_subtype_val.inv₀ Circle.coe_ne_zero))
  have h0 : |(-(3 / 4) : ℝ)| < 2 := by norm_num [abs_lt]
  have h1 : |(1 / -4 : ℝ)| < 3 / 4 := by norm_num [abs_lt]
  have h2 : |(1 / 4 : ℝ)| < 3 / 4 := by norm_num [abs_lt]
  refine ⟨![⟨fun u => -(a * log (2 : ℝ)) + -(b * log ((2 : ℝ) + (-(3 / 4) : ℝ) * (u : ℂ)⁻¹)), ?_⟩,
    ⟨fun u => -(a * log (1 / 4 : ℝ)) + -(b * log (-1)) +
      -(b * log ((3 / 4 : ℝ) + (1 / -4 : ℝ) * (u : ℂ)⁻¹)), ?_⟩,
    ⟨fun u => -(a * log ((3 / 4 : ℝ) + (1 / 4 : ℝ) * (u : ℂ)⁻¹)) + -(b * log (1 / 4 : ℝ)), ?_⟩],
    fun i u => ?_⟩
  · exact continuous_const.add (continuous_const.mul (hcont _ _ h0)).neg
  · exact continuous_const.add (continuous_const.mul (hcont _ _ h1)).neg
  · exact (continuous_const.mul (hcont _ _ h2)).neg.add continuous_const
  have hu := Circle.coe_ne_zero u
  have h4 := hexp (1 / 4 : ℝ) (by norm_num)
  have h0u := hexp _ (slitPlane_ne_zero (hre _ _ h0 u)) b
  have h1u := hexp _ (slitPlane_ne_zero (hre _ _ h1 u)) b
  have h2u := hexp _ (slitPlane_ne_zero (hre _ _ h2 u)) a
  fin_cases i
  · change exp (-(a * log _) + -(b * log _)) * ((((2 : ℝ) : ℂ) * u) ^ a *
      (((2 : ℝ) : ℂ) * u - (3 / 4 : ℝ)) ^ b) = (u : ℂ) ^ (a + b)
    have e : ((2 : ℝ) : ℂ) * u - (3 / 4 : ℝ) = ((2 : ℝ) + (-(3 / 4) : ℝ) * (u : ℂ)⁻¹) * u := by
      field_simp
      push_cast
      ring
    rw [e, exp_add, mul_zpow, mul_zpow, zpow_add₀ hu]
    generalize ((2 : ℝ) : ℂ) + (-(3 / 4) : ℝ) * (u : ℂ)⁻¹ = w at h0u ⊢
    linear_combination (exp (-(b * log w)) * w ^ b * (u : ℂ) ^ a * (u : ℂ) ^ b) *
      hexp (2 : ℝ) (by norm_num) a + (u : ℂ) ^ a * (u : ℂ) ^ b * h0u
  · change exp (-(a * log _) + -(b * log (-1)) + -(b * log _)) *
      ((((1 / 4 : ℝ) : ℂ) * (u : ℂ)⁻¹) ^ a *
        (((1 / 4 : ℝ) : ℂ) * (u : ℂ)⁻¹ - (3 / 4 : ℝ)) ^ b) = (u : ℂ) ^ (-a)
    have e : ((1 / 4 : ℝ) : ℂ) * (u : ℂ)⁻¹ - (3 / 4 : ℝ) =
        -1 * ((3 / 4 : ℝ) + (1 / -4 : ℝ) * (u : ℂ)⁻¹) := by
      push_cast
      ring
    rw [e, exp_add, exp_add, mul_zpow, mul_zpow, inv_zpow']
    generalize ((3 / 4 : ℝ) : ℂ) + (1 / -4 : ℝ) * (u : ℂ)⁻¹ = w at h1u ⊢
    linear_combination (exp (-(b * log w)) * w ^ b * (u : ℂ) ^ (-a) *
      (exp (-(b * log (-1))) * (-1) ^ b)) * h4 a + (exp (-(b * log w)) * w ^ b * (u : ℂ) ^ (-a)) *
        hexp (-1) (by norm_num) b + (u : ℂ) ^ (-a) * h1u
  · change exp (-(a * log _) + -(b * log (1 / 4 : ℝ))) *
      ((holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u : ℂ)⁻¹) ^ a *
        (holeCentre 1 0 + ((1 / (4 * (1 : ℕ)) : ℝ) : ℂ) * (u : ℂ)⁻¹ -
          (3 / 4 : ℝ)) ^ b) = (u : ℂ) ^ (-b)
    rw [holeCentre_one, add_sub_cancel_left, Nat.cast_one, mul_one, exp_add, mul_zpow,
      inv_zpow' (u : ℂ) b]
    generalize ((3 / 4 : ℝ) : ℂ) + (1 / 4 : ℝ) * (u : ℂ)⁻¹ = w at h2u ⊢
    linear_combination (exp (-(b * log (1 / 4 : ℝ))) * (1 / 4 : ℝ) ^ b * (u : ℂ) ^ (-b)) * h2u +
      (u : ℂ) ^ (-b) * h4 b

/-- **Circle maps of the pair of pants.**  For integers with sum zero there is a map of the pair of
pants to the circle which is the power with these exponents on the boundary circles. -/
theorem exists_pantsMap (m : Fin 3 → ℤ) (hm : ∑ i, m i = 0) :
    ∃ F : C(holedAnnulus 1, Circle), ∀ i u, F (boundaryCircle 1 i u) = u ^ m i := by
  obtain ⟨ℓ, hℓ⟩ := exists_logs (-m 1) (-m 2)
  obtain ⟨L, hL⟩ := exists_pantsFunction ℓ
  have h0 (z : holedAnnulus 1) : (z : ℂ) ≠ 0 := fun h => z.2.1.2 (by simp [h])
  have h1 (z : holedAnnulus 1) : (z : ℂ) - (3 / 4 : ℝ) ≠ 0 := fun h => by
    refine z.2.2 (Set.mem_iUnion.2 ⟨0, ?_⟩)
    rw [Metric.mem_ball, holeCentre_one, dist_eq_norm, h, norm_zero]
    norm_num
  refine ⟨Circle.unitVectorMap (fun z => exp (L z) * ((z : ℂ) ^ (-m 1) *
    ((z : ℂ) - (3 / 4 : ℝ)) ^ (-m 2))) ?_ fun z => mul_ne_zero (exp_ne_zero _) (mul_ne_zero
      (zpow_ne_zero _ (h0 z)) (zpow_ne_zero _ (h1 z))), fun i u => ?_⟩
  · exact L.continuous.cexp.mul ((continuous_subtype_val.zpow₀ _ fun z => .inl (h0 z)).mul
      ((continuous_subtype_val.sub continuous_const).zpow₀ _ fun z => .inl (h1 z)))
  · refine Circle.ext ?_
    have hi : ![-m 1 + -m 2, - -m 1, - -m 2] i = m i := by
      rw [Fin.sum_univ_three] at hm
      fin_cases i
      · change -m 1 + -m 2 = m 0
        linarith
      · exact neg_neg _
      · exact neg_neg _
    rw [Circle.unitVectorMap_apply, Circle.coe_unitVector, hL, hℓ, hi, norm_zpow, Circle.norm_coe,
      one_zpow, ofReal_one, div_one, Circle.coe_zpow]

end FurtherProofs.GraphManifold
