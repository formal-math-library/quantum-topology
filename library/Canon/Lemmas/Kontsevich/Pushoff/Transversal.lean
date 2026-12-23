/-
The distance between a knot and its push-off is at least a constant times the size of the push.
-/
import Canon.Knot.FramedPushoff
import Canon.Lemmas.Knot.Shift
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The distance of a knot to its push-off

Every point of the push-off of a framed knot `K` at the small distance `u` is at least at the
distance `c * |u|` from every point of `K`, with a constant `c > 0` that does not depend on `u`.
For points with almost the same parameter this holds because the field is not tangent to `K`, for
the other points because `K` is embedded.

## Main results

* `Kontsevich.Pushoff.exists_mul_abs_le_norm_sub`: the estimate for a closed curve in a family of
  curves.
* `Kontsevich.Pushoff.exists_mul_abs_le_norm_shiftPoint_sub`: the estimate for a framed knot.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Pushoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function of class `C¹` of two real variables expands distances by at least a positive
constant near a point at which its differential is injective. -/
theorem exists_mul_norm_sub_le {Φ : ℝ × ℝ → E} (hΦ : ContDiff ℝ 1 Φ) {p : ℝ × ℝ}
    (hp : Function.Injective (fderiv ℝ Φ p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (p, p),
      c * ‖q.1 - q.2‖ ≤ ‖Φ q.1 - Φ q.2‖ := by
  obtain ⟨C, hC, hanti⟩ := LinearMap.exists_antilipschitzWith
    (fderiv ℝ Φ p : ℝ × ℝ →ₗ[ℝ] E) (LinearMap.ker_eq_bot.2 hp)
  have hC' : (0 : ℝ) < C := hC
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ p) p :=
    hΦ.contDiffAt.hasStrictFDerivAt one_ne_zero
  have hc : (0 : ℝ) < (2 * (C : ℝ))⁻¹ := by positivity
  refine ⟨(2 * (C : ℝ))⁻¹, hc, ?_⟩
  filter_upwards [hstrict.isLittleO.def hc] with q hq
  have h1 : ‖q.1 - q.2‖ ≤ C * ‖fderiv ℝ Φ p (q.1 - q.2)‖ := by
    have h := hanti.le_mul_dist (q.1 - q.2) 0
    simpa only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] using h
  have h2 : (C : ℝ)⁻¹ * ‖q.1 - q.2‖ ≤ ‖fderiv ℝ Φ p (q.1 - q.2)‖ := by
    rw [inv_mul_le_iff₀ hC']
    exact h1
  have h3 := norm_sub_norm_le (fderiv ℝ Φ p (q.1 - q.2)) (Φ q.1 - Φ q.2)
  rw [norm_sub_rev (fderiv ℝ Φ p (q.1 - q.2))] at h3
  have h4 : (2 * (C : ℝ))⁻¹ * ‖q.1 - q.2‖ + (2 * (C : ℝ))⁻¹ * ‖q.1 - q.2‖ =
      (C : ℝ)⁻¹ * ‖q.1 - q.2‖ := by
    field_simp
    ring
  linarith

/-- **A closed curve and the nearby curves of a family.**  Let `Φ (u, ·)` be a family of closed
curves such that the curve for `u = 0` is embedded and the family is an immersion of the plane
along this curve.  Then for small `u` every point of the curve number `u` has at least the distance
`c * |u|` from every point of the curve number `0`. -/
theorem exists_mul_abs_le_norm_sub {Φ : ℝ × ℝ → E} {T : ℝ} (hT : 0 < T) (hΦ : ContDiff ℝ 1 Φ)
    (hper : ∀ u, Function.Periodic (fun x => Φ (u, x)) T)
    (hinj : ∀ x y, Φ (0, x) = Φ (0, y) → ∃ k : ℤ, x - y = k * T)
    (himm : ∀ x, Function.Injective (fderiv ℝ Φ (0, x))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x y, c * |u| ≤ ‖Φ (u, y) - Φ (0, x)‖ := by
  -- the estimate near two parameters
  have hloc : ∀ q : ℝ × ℝ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : ℝ × (ℝ × ℝ) in 𝓝 (0, q),
      c * |z.1| ≤ ‖Φ (z.1, z.2.2) - Φ (0, z.2.1)‖ := by
    rintro ⟨x, y⟩
    by_cases hxy : Φ (0, x) = Φ (0, y)
    · obtain ⟨k, hk⟩ := hinj x y hxy
      obtain ⟨c, hc, hev⟩ := exists_mul_norm_sub_le hΦ (himm y)
      have hcont : Continuous fun z : ℝ × (ℝ × ℝ) =>
          (((z.1, z.2.2), ((0 : ℝ), z.2.1 - k * T)) : (ℝ × ℝ) × (ℝ × ℝ)) := by fun_prop
      have hlim := hcont.tendsto (0, (x, y))
      rw [show x - k * T = y by linarith] at hlim
      refine ⟨c, hc, ?_⟩
      filter_upwards [hlim.eventually hev] with z hz
      have h1 : Φ (0, z.2.1 - k * T) = Φ (0, z.2.1) := (hper 0).sub_int_mul_eq k
      have h2 : |z.1| ≤ ‖((z.1, z.2.2) : ℝ × ℝ) - (0, z.2.1 - k * T)‖ := by
        refine le_trans (le_of_eq ?_) (norm_fst_le _)
        simp
      rw [h1] at hz
      exact (mul_le_mul_of_nonneg_left h2 hc.le).trans hz
    · have hpos : 0 < ‖Φ (0, y) - Φ (0, x)‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
      have hc1 : Continuous fun z : ℝ × (ℝ × ℝ) => ‖Φ (z.1, z.2.2) - Φ (0, z.2.1)‖ :=
        ((hΦ.continuous.comp (by fun_prop)).sub (hΦ.continuous.comp (by fun_prop))).norm
      have hc2 : Continuous fun z : ℝ × (ℝ × ℝ) => |z.1| := by fun_prop
      refine ⟨‖Φ (0, y) - Φ (0, x)‖ / 2, half_pos hpos, ?_⟩
      filter_upwards [(hc1.tendsto (0, (x, y))).eventually_const_lt (half_lt_self hpos),
        (hc2.tendsto (0, (x, y))).eventually_lt_const (u := 1) (by simp)] with z hz1 hz2
      nlinarith [abs_nonneg z.1]
  -- compactness of the square of one period
  have hsq : ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T,
      c * |u| ≤ ‖Φ (u, q.2) - Φ (0, q.1)‖ := by
    refine (isCompact_Icc.prod isCompact_Icc).induction_on
      (p := fun S : Set (ℝ × ℝ) => ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 (0 : ℝ), ∀ q ∈ S,
        c * |u| ≤ ‖Φ (u, q.2) - Φ (0, q.1)‖)
      ⟨1, one_pos, Eventually.of_forall fun u q hq => absurd hq (notMem_empty q)⟩ ?_ ?_ ?_
    · rintro S S' hS ⟨c, hc, hev⟩
      exact ⟨c, hc, hev.mono fun u hu q hq => hu q (hS hq)⟩
    · rintro S S' ⟨c₁, hc₁, hev₁⟩ ⟨c₂, hc₂, hev₂⟩
      refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
      filter_upwards [hev₁, hev₂] with u h1 h2 q hq
      rcases hq with hq | hq
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg u)).trans (h1 q hq)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg u)).trans (h2 q hq)
    · intro q _
      obtain ⟨c, hc, hev⟩ := hloc q
      rw [nhds_prod_eq] at hev
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hev
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, c, hc,
        Filter.mem_of_superset hA fun u hu q' hq' => hAB (mk_mem_prod hu hq')⟩
  obtain ⟨c, hc, hev⟩ := hsq
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with u hu x y
  obtain ⟨x', hx', hx⟩ := (hper 0).exists_mem_Ico₀ hT x
  obtain ⟨y', hy', hy⟩ := (hper u).exists_mem_Ico₀ hT y
  rw [hx, hy]
  exact hu (x', y') ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩

/-- **The distance of a framed knot to its push-offs**: for small `u` every point of the push-off
of the framed knot `K` at the distance `u` has at least the distance `c * |u|` from every point
of `K`. -/
theorem exists_mul_abs_le_norm_shiftPoint_sub
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x y, c * |u| ≤ ‖K.shiftPoint u y - K.toFun 0 x‖ := by
  have hΦ : ContDiff ℝ 1 fun p : ℝ × ℝ => K.shift 0 p.1 p.2 :=
    (K.contDiff_shift_prod 0).of_le (by exact_mod_cast le_top)
  have hzero : ∀ x, K.shift 0 0 x = K.toFun 0 x := fun x => congrFun (K.shift_zero 0) x
  have himm : ∀ x, Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => K.shift 0 p.1 p.2) (0, x)) := by
    intro x
    have hK : HasFDerivAt (fun p : ℝ × ℝ => K.toFun 0 p.2) _ (0, x) :=
      (((K.toLink.contDiff 0).differentiable (by simp)).differentiableAt
        (x := x)).hasDerivAt.hasFDerivAt.comp (0, x) hasFDerivAt_snd
    have hn : HasFDerivAt (fun p : ℝ × ℝ => K.unitFramed.framing 0 p.2) _ (0, x) :=
      (((K.unitFramed.contDiff_framing 0).differentiable (by simp)).differentiableAt
        (x := x)).hasDerivAt.hasFDerivAt.comp (0, x) hasFDerivAt_snd
    have hfun : (fun p : ℝ × ℝ => K.shift 0 p.1 p.2) =
        fun p : ℝ × ℝ => K.toFun 0 p.2 + p.1 • K.unitFramed.framing 0 p.2 := by
      funext p
      rw [K.shift_eq]
    have hder : HasFDerivAt (fun p : ℝ × ℝ => K.toFun 0 p.2 + p.1 • K.unitFramed.framing 0 p.2) _
        (0, x) := hK.add (hasFDerivAt_fst.smul hn)
    rw [hfun, hder.fderiv, injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h : b • deriv (K.toFun 0) x + a • K.unitFramed.framing 0 x = 0 := by
      simpa using hab
    have ha : a = 0 := by
      by_contra ha
      refine K.unitFramed.not_tangent 0 x (-(a⁻¹ * b)) ?_
      have h1 := congrArg (fun z => a⁻¹ • z) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] at h1
      rw [neg_smul]
      exact (neg_eq_of_add_eq_zero_right h1).symm
    subst ha
    rw [zero_smul, add_zero] at h
    rw [(smul_eq_zero.1 h).resolve_right (K.toLink.deriv_ne_zero 0 x)]
    rfl
  obtain ⟨c, hc, hev⟩ := exists_mul_abs_le_norm_sub Real.two_pi_pos hΦ
    (fun u => K.periodic_shift 0 u)
    (fun x y h => (K.toLink.injective (i := 0) (j := 0) (by simpa only [hzero] using h)).2) himm
  refine ⟨c, hc, hev.mono fun u hu x y => ?_⟩
  have h := hu x y
  rw [hzero] at h
  exact h

end Pushoff

end Kontsevich

end
