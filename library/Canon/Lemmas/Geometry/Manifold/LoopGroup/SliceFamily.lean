/-
A family of smooth connections with explicit transport.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Transport
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The family through a constant connection

For a constant connection `ξ` on the circle of length `T` and a vector `X` there is a smooth
periodic function `β(t) exp (-tξ) X exp (tξ)`, `β` the derivative of a step from zero to one inside
the period; adding it to `ξ` changes the transport to `exp (step t • X) exp (tξ)`.

## Main definitions

* `LoopGauge.step`: the step.

## Main results

* `LoopGauge.exists_family`: the functions, linearly in `X`.
* `LoopGauge.transport_family`: the transport.
-/

open Filter Function Topology NormedSpace SobolevCircle Set
open scoped ContDiff

noncomputable section

namespace LoopGauge

/-- The step from zero to one inside the period. -/
def step (T t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t / T - 1 / 2)

variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ (step T) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)

/-- The step vanishes in the first quarter of the period and before. -/
theorem step_eq_zero {t : ℝ} (ht : t ≤ T / 4) : step T t = 0 :=
  Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_nonpos, div_le_iff₀ hT.out]
    linarith

/-- The step is one in the last quarter of the period and after. -/
theorem step_eq_one {t : ℝ} (ht : 3 * T / 4 ≤ t) : step T t = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ hT.out]
    linarith

/-- The derivative of the step vanishes outside the middle half of the period. -/
theorem deriv_step_eq_zero {t : ℝ} (ht : t < T / 4 ∨ 3 * T / 4 < t) : deriv (step T) t = 0 := by
  rcases ht with ht | ht
  · have h : step T =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu using step_eq_zero hu.le
    rw [h.deriv_eq, deriv_const]
  · have h : step T =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds ht] with u hu using step_eq_one hu.le
    rw [h.deriv_eq, deriv_const]

/-- A smooth map that vanishes near the ends of the period extends periodically. -/
theorem exists_periodic_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : ℝ → V}
    (hc : ContDiff ℝ ∞ c) (h0 : ∀ t, t < T / 4 ∨ 3 * T / 4 < t → c t = 0) :
    ∃ q : ℝ → V, ContDiff ℝ ∞ q ∧ Periodic q T ∧ EqOn q c (Icc 0 T) := by
  have hT' := hT.out
  set q : ℝ → V := fun t => c (toIcoMod hT' 0 t) with hq
  have hper : Periodic q T := fun t => congrArg c (toIcoMod_add_right hT' 0 t)
  have heq : ∀ t ∈ Icc 0 T, q t = c t := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [show q t = q 0 by simpa using hper 0, h0 t (Or.inr (by linarith)),
        show q 0 = c 0 by simp [hq],
        h0 0 (Or.inl (by linarith))]
    · show c _ = c t
      rw [(toIcoMod_eq_self hT').2 ⟨ht.1, by linarith⟩]
  refine ⟨q, contDiff_iff_contDiffAt.2 fun t₀ => ?_, hper, heq⟩
  have hshift : ∀ (k : ℤ) t, q t = q (t - k * T) := fun k t => (hper.sub_int_mul_eq k).symm
  set k := toIcoDiv hT' 0 t₀ with hk
  have ht₀ : t₀ - k * T ∈ Ico 0 T := by
    rw [show t₀ - k * T = toIcoMod hT' 0 t₀ from by
      linarith [self_sub_toIcoMod_eq_mul hT' 0 t₀]]
    exact toIcoMod_mem_Ico' hT' t₀
  by_cases hlow : t₀ - k * T < T / 4
  · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show k * T - T / 4 < t₀ by linarith [ht₀.1])
      (show t₀ < k * T + T / 4 by linarith)] with t ht
    rcases le_total (k * T) t with h | h
    · rw [hshift k t, heq _ ⟨by linarith, by linarith [ht.2]⟩,
        h0 _ (Or.inl (by linarith [ht.2]))]
    · rw [hshift (k - 1) t, heq _ ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩,
        h0 _ (Or.inr (by push_cast; linarith [ht.1]))]
  · refine (hc.contDiffAt.comp t₀ (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
      (f := c ∘ fun t => t - k * T) ?_
    filter_upwards [Ioo_mem_nhds (show k * T < t₀ by linarith)
      (show t₀ < k * T + T by linarith [ht₀.2])] with t ht
    rw [hshift k t, Function.comp_apply, heq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A] {r s : ℝ}

variable (T) in
/-- **The family.** -/
theorem exists_family (hr : 1 / 2 < r) (ξ : A) :
    ∃ F : A →L[ℝ] Vec A r, (∀ X, ContDiff ℝ ∞ fun t : ℝ => Vec.vals (T := T) hr (F X) t) ∧
      ∀ X, ∀ t ∈ Icc 0 T, Vec.vals hr (F X) (t : AddCircle T) =
        deriv (step T) t • (exp ((-t) • ξ) * X * exp (t • ξ)) := by
  let c : A → ℝ → A := fun X t => deriv (step T) t • (exp ((-t) • ξ) * X * exp (t • ξ))
  have hexp : ContDiff ℝ ∞ (exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hc : ∀ X, ContDiff ℝ ∞ (c X) := fun X => ((contDiff_step (T := T)).deriv' (n := ∞)).smul
    (((hexp.comp (contDiff_id.neg.smul contDiff_const)).mul contDiff_const).mul
      (hexp.comp (contDiff_id.smul contDiff_const)))
  have hex : ∀ i, ∃ a : Vec A r, (ContDiff ℝ ∞ fun t : ℝ => Vec.vals (T := T) hr a t) ∧
      ∀ t ∈ Icc 0 T, Vec.vals hr a (t : AddCircle T) = c (Module.finBasis ℝ A i) t := fun i => by
    obtain ⟨q, hq, hqp, hqe⟩ := exists_periodic_eqOn (T := T) (hc (Module.finBasis ℝ A i))
      fun t ht => by simp [c, deriv_step_eq_zero ht]
    obtain ⟨a, ha⟩ := Vec.exists_vals_eq hq hqp hr
    exact ⟨a, by simpa [ha] using hq, fun t ht => (ha t).trans (hqe ht)⟩
  choose a had ha using hex
  refine ⟨∑ i, ((ContinuousLinearMap.proj i).comp (Vec.coordEquiv A).toContinuousLinearMap
    ).smulRight (a i), fun X => ?_, fun X t ht => ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, ContinuousMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, map_smul, ContinuousMap.smul_apply]
    exact ContDiff.sum fun i _ => (had i).const_smul _
  conv_rhs => rw [← Vec.sum_coord_smul X]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum, ContinuousMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply, map_smul,
    ContinuousMap.smul_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ha i t ht, smul_comm]

/-- **The transport of the family.** -/
theorem transport_family (hs : 1 / 2 < s) (hsr : s ≤ r) (h1 : 1 / 2 < r - 1) {ξ X : A}
    (hξ : star ξ = -ξ) (hX : star X = -X) (b : Vec A (r - 1))
    (hbd : ContDiff ℝ ∞ fun t : ℝ => Vec.vals (T := T) h1 b t)
    (hb : ∀ t ∈ Icc 0 T, Vec.vals h1 b (t : AddCircle T) =
      ξ + deriv (step T) t • (exp ((-t) • ξ) * X * exp (t • ξ))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    transport T hs (Vec.incl (sub_le_sub_right hsr 1) b) t = exp (step T t • X) * exp (t • ξ) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hskew : ∀ x : AddCircle T, star (Vec.vals h1 b x) = -Vec.vals h1 b x := fun x => by
    obtain ⟨u, hu, rfl⟩ := AddCircle.coe_image_Ico_eq T 0 ▸ Set.mem_univ x
    rw [hb u ⟨hu.1, by linarith [hu.2]⟩, star_add, star_smul, star_trivial (deriv (step T) u),
      star_mul, star_mul,
      hξ, hX, UnitaryEquation.star_exp_mul_exp hξ, UnitaryEquation.star_exp_mul_exp hξ, neg_neg,
      neg_add, ← smul_neg, neg_mul, mul_neg, mul_assoc]
  have hskew' : Vec.map (starMap A) (Vec.incl (sub_le_sub_right hsr 1) b) =
      -Vec.incl (sub_le_sub_right hsr 1) b := by
    rw [← Vec.incl_map, ← map_neg]
    exact congrArg _ (Vec.ext_vals (T := T) h1 fun x => by simp [hskew])
  obtain ⟨H, hH0, hHu, hHd⟩ := UnitaryEquation.exists_solution hbd.continuous
    (fun u => hskew (u : AddCircle T))
  obtain ⟨g, η, hη, -, hu, hg0, heq, hval⟩ :=
    exists_isConstantGauge_of_solution hs hsr h1 b hbd hskew hH0 hHu hHd
  rw [transport_eq_of_isConstantGauge hskew' hη hu heq, hg0, one_mul, hval]
  set E : ℝ → A := fun u => exp (step T u • X) * exp (u • ξ) with hE
  have hEd : ∀ u ∈ Icc 0 T, HasDerivAt E
      (E u * Vec.vals h1 b (u : AddCircle T)) u := fun u hu' => by
    have h₁ : HasDerivAt (fun v => exp (step T v • X)) (deriv (step T) u •
        (exp (step T u • X) * X)) u :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (step T u)).scomp u
        ((contDiff_step (T := T)).differentiable (by simp) u).hasDerivAt
    have hc : exp (u • ξ) * exp ((-u) • ξ) = 1 := by
      rw [← exp_add_of_commute (((Commute.refl ξ).smul_left u).smul_right (-u)), ← add_smul,
        add_neg_cancel, zero_smul, exp_zero]
    refine (h₁.mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) ξ u)).congr_deriv ?_
    rw [hb u hu', mul_add, mul_smul_comm, hE]
    simp only [smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (exp (u • ξ)) (exp ((-u) • ξ)), hc, one_mul, add_comm]
  have hz : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun v => E v * star (H v)) 0 (Icc 0 T) u :=
    fun u hu' => by
      refine (((hEd u hu').hasDerivWithinAt).mul (hHd u).star.hasDerivWithinAt).congr_deriv ?_
      simp [hskew, mul_assoc]
  have hconst := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hz
    (fun u _ => norm_zero.le) (left_mem_Icc.2 hT.out.le) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have h0 : E 0 * star (H 0) = 1 := by
    simp [hE, hH0, step_eq_zero (T := T) (t := 0) (by linarith [hT.out])]
  rw [h0] at hconst
  calc H t = E t * star (H t) * H t := by rw [hconst, one_mul]
    _ = E t := by rw [mul_assoc, (Unitary.mem_iff.1 (hHu t)).1, mul_one]

end LoopGauge
