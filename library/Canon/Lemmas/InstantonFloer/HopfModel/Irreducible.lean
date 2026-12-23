/-
The configuration space of the flat model of the Hopf link with its arc has no reducibles.
-/
import Canon.Lemmas.InstantonFloer.HopfModel.Meridian
import Canon.Lemmas.InstantonFloer.HopfModel.Stabiliser
import Canon.Lemmas.InstantonFloer.SingularModel
import Mathlib.Algebra.Order.Star.Real

/-!
# No reducible connections on the Hopf link with its arc

Kronheimer and Mrowka's Proposition 3.2, for the Hopf link of two great circles with its arc, the
cone metric and the flat model connection: every connection `B` of the configuration space has
stabiliser `±1`.  Around a short meridian of the first circle the holonomy of `B` is close to that
of the model, so a gauge transformation that fixes `B` and is not `±1` has an imaginary part
with a non-zero component along the model's holonomy at every angle.  That holonomy changes its
sign over one turn of the angle, as the arc ends on the circle, which is impossible.
-/

open scoped Quaternion ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Metric Filter

noncomputable section

namespace SingularInstanton

/-- The cone metric of a function has a positive definite Gram matrix. -/
theorem posDef_coneMetric (ζ : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) : (coneMetric ζ x).PosDef := by
  set p : Fin 3 → ℝ := fun a => (frameDeriv a ζ x).re
  set q : Fin 3 → ℝ := fun a => (frameDeriv a ζ x).im
  have e : coneMetric ζ x = 1 + (4 * ‖ζ x‖)⁻¹ • (Matrix.vecMulVec p p + Matrix.vecMulVec q q) := by
    ext a b
    simp [coneMetric, p, q, Matrix.vecMulVec_apply, div_eq_inv_mul]
    ring
  rw [e]
  refine Matrix.PosDef.one.add_posSemidef (Matrix.PosSemidef.smul (.add ?_ ?_) (by positivity))
  · simpa using Matrix.posSemidef_vecMulVec_self_star p
  · simpa using Matrix.posSemidef_vecMulVec_self_star q

/-- The diagonal entries of the cone metric of `z₁ z₂` at a point of a small meridian. -/
theorem coneMetric_hopfFn_diag_le {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (ψ τ : ℝ) (a : Fin 3) :
    coneMetric hopfFn (meridianLoop s ψ τ) a a ≤ 2 / s := by
  set x := meridianLoop s ψ τ
  have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs, by linarith⟩
  have hx : ‖x‖ = 1 := norm_meridianLoop hmem ψ τ
  set R := Real.sqrt (1 - s ^ 2)
  have hR2 : R ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hR : 1 / 2 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
  have hc := coordPair_meridianLoop s ψ τ
  rw [coordPair_apply, Prod.mk.injEq] at hc
  have h1 : ‖coordOne x‖ = R := by
    rw [hc.1, Complex.norm_eq_sqrt_sq_add_sq,
      show (R * Real.cos ψ) ^ 2 + (R * Real.sin ψ) ^ 2 = R ^ 2 by
        linear_combination R ^ 2 * Real.sin_sq_add_cos_sq ψ, Real.sqrt_sq (by linarith)]
  have h2 : ‖coordTwo x‖ = s := by
    rw [hc.2, Complex.norm_eq_sqrt_sq_add_sq,
      show (-s * Real.cos τ) ^ 2 + (-s * Real.sin τ) ^ 2 = s ^ 2 by
        linear_combination s ^ 2 * Real.sin_sq_add_cos_sq τ, Real.sqrt_sq hs.le]
  have hd : ‖frameDeriv a hopfFn x‖ ≤ 1 := by
    have hb : ∀ w : ℂ, ‖w‖ ≤ ‖coordOne x ^ 2‖ + ‖coordTwo x ^ 2‖ → ‖w‖ ≤ 1 := fun w hw => by
      rw [norm_pow, norm_pow, h1, h2, hR2] at hw
      linarith
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [frameDeriv_hopfFn_zero, norm_zero]
      norm_num
    · rw [frameDeriv_hopfFn_one]
      exact hb _ (norm_sub_le _ _)
    · rw [frameDeriv_hopfFn_two, norm_mul, Complex.norm_I, one_mul]
      exact hb _ (norm_add_le _ _)
  have hz : s / 2 ≤ ‖hopfFn x‖ := by
    rw [hopfFn, norm_mul, h1, h2]
    nlinarith
  have hval : coneMetric hopfFn x a a = 1 + ‖frameDeriv a hopfFn x‖ ^ 2 / (4 * ‖hopfFn x‖) := by
    simp only [coneMetric, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hval]
  have h3 : ‖frameDeriv a hopfFn x‖ ^ 2 / (4 * ‖hopfFn x‖) ≤ 1 / (2 * s) := by
    refine div_le_div₀ zero_le_one ?_ (by positivity) (by linarith)
    exact pow_le_one₀ (norm_nonneg _) hd
  have h4 : (1 : ℝ) ≤ 1 / (2 * s) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h5 : 1 / (2 * s) + 1 / (2 * s) ≤ 2 / s := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hs]
    linarith
  linarith

/-- The velocity of a meridian circle has length at most its radius. -/
theorem norm_deriv_meridianLoop_le {s : ℝ} (hs : 0 ≤ s) (ψ τ : ℝ) :
    ‖deriv (meridianLoop s ψ) τ‖ ≤ s := by
  have h : HasDerivAt (meridianLoop s ψ)
      ((-s * -Real.sin τ) • imUnit 1 + (-s * Real.cos τ) • imUnit 2) τ := by
    have h1 := (((Real.hasDerivAt_cos τ).const_mul (-s)).smul_const (imUnit 1)).const_add
      ((Real.sqrt (1 - s ^ 2) * Real.cos ψ) • (1 : ℍ[ℝ]) +
        (Real.sqrt (1 - s ^ 2) * Real.sin ψ) • imUnit 0)
    exact h1.add (((Real.hasDerivAt_sin τ).const_mul (-s)).smul_const (imUnit 2))
  rw [h.deriv]
  have e : ‖(-s * -Real.sin τ) • imUnit 1 + (-s * Real.cos τ) • imUnit 2‖ ^ 2 = s ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [imUnit_coords, re_imUnit]
    linear_combination s ^ 2 * Real.sin_sq_add_cos_sq τ
  exact ((sq_eq_sq₀ (norm_nonneg _) hs).1 e).le

/-- Two solutions of the transport equations of imaginary `α` and `β` that start at `1` differ
at the time `2π` by at most `2π` times a bound on `β - α`. -/
theorem norm_solution_sub_le {α β u v : ℝ → ℍ[ℝ]} {L : ℝ} (hα : ∀ t, (α t).re = 0)
    (hβ : ∀ t, (β t).re = 0) (hu0 : u 0 = 1) (hu : ∀ t, HasDerivAt u (-(α t) * u t) t)
    (hv0 : v 0 = 1) (hv : ∀ t, HasDerivAt v (-(β t) * v t) t)
    (hL : ∀ t, ‖β t - α t‖ ≤ L) : ‖v (2 * π) - u (2 * π)‖ ≤ L * (2 * π) := by
  have hunit : ∀ {γ w : ℝ → ℍ[ℝ]}, (∀ t, (γ t).re = 0) → w 0 = 1 →
      (∀ t, HasDerivAt w (-(γ t) * w t) t) → ∀ t, star (w t) * w t = 1 ∧ ‖w t‖ = 1 := by
    intro γ w hγ hw0 hw t
    have hd : ∀ t, HasDerivAt (fun t => star (w t) * w t) 0 t := fun t => by
      refine ((hasDerivAt_star (hw t)).mul (hw t)).congr_deriv ?_
      rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hγ t), neg_neg, mul_assoc, neg_mul,
        mul_neg, add_neg_cancel]
    have h1 : star (w t) * w t = 1 := by
      rw [is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0,
        hw0, star_one, one_mul]
    refine ⟨h1, ?_⟩
    have h2 := congrArg norm h1
    rw [norm_mul, norm_star, norm_one] at h2
    exact (mul_self_eq_one_iff.1 h2).resolve_right fun h => by linarith [norm_nonneg (w t)]
  have hu1 := hunit hα hu0 hu
  have hv1 := hunit hβ hv0 hv
  have hd : ∀ t ∈ Set.Icc 0 (2 * π), HasDerivWithinAt (fun t => star (u t) * v t)
      (star (u t) * (α t - β t) * v t) (Set.Icc 0 (2 * π)) t := fun t _ => by
    refine (((hasDerivAt_star (hu t)).mul (hv t)).congr_deriv ?_).hasDerivWithinAt
    rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hα t), neg_neg]
    noncomm_ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd (C := L) (fun t _ => by
    rw [norm_mul, norm_mul, norm_star, (hu1 t).2, (hv1 t).2, one_mul, mul_one, norm_sub_rev]
    exact hL t) (2 * π) ⟨by positivity, le_rfl⟩
  rw [sub_zero, hu0, hv0, star_one, one_mul] at h
  have e : v (2 * π) - u (2 * π) = u (2 * π) * (star (u (2 * π)) * v (2 * π) - 1) := by
    rw [mul_sub, ← mul_assoc, mul_eq_one_symm (hu1 _).1, one_mul, mul_one]
  rw [e, norm_mul, (hu1 _).2, one_mul]
  exact h

/-- Continuity of the value of a connection form smooth on the complement along a loop. -/
theorem IsHopfLoop.continuous_alongCurve {c : ℝ → ℍ[ℝ]} (hc : IsHopfLoop c) {A : Form}
    (hA : ∀ a, SmoothOn (A a) greatHopf.complement) : Continuous (alongCurve A c) := by
  have hA' : ∀ a, Continuous fun τ => A a (c τ) := fun a => by
    have h : ∀ τ, ContinuousAt (fun τ => A a (‖c τ‖⁻¹ • c τ)) τ := fun τ =>
      ((hA a).contDiffAt_radial isOpen_hopfCone complement_greatHopf_eq (hc.mem τ)).continuousAt.comp
        (f := c) hc.contDiff.continuous.continuousAt
    refine (continuous_iff_continuousAt.2 h).congr fun τ => ?_
    simp [(hc.mem τ).1]
  have hw : Continuous fun τ => star (c τ) * deriv c τ :=
    hc.contDiff.continuous.star.mul (hc.contDiff.continuous_deriv le_rfl)
  unfold alongCurve
  exact (((Quaternion.continuous_imI.comp hw).smul (hA' 0)).add
    ((Quaternion.continuous_imJ.comp hw).smul (hA' 1))).add
    ((Quaternion.continuous_imK.comp hw).smul (hA' 2))

/-- The transport equation of a continuous imaginary form along a loop has a solution, whose end
is the holonomy. -/
theorem IsHopfLoop.exists_solution {c : ℝ → ℍ[ℝ]} (hc : IsHopfLoop c) {A : Form}
    (hA : Continuous (alongCurve A c)) :
    ∃ u : ℝ → ℍ[ℝ], u 0 = 1 ∧ (∀ t, HasDerivAt u (-(alongCurve A c t) * u t) t) ∧
      holonomyAround A c = u (2 * π) := by
  have hp : Function.Periodic (alongCurve A c) (2 * π) := fun τ => by
    have hpd : deriv c (τ + 2 * π) = deriv c τ := by
      conv_rhs => rw [show c = fun t => c (t + 2 * π) from (funext hc.periodic).symm]
      rw [deriv_comp_add_const]
    simp only [alongCurve, hpd, hc.periodic τ]
  obtain ⟨M, hM⟩ := (hp.compact_of_continuous (by positivity) hA).exists_bound_of_continuousOn
    continuousOn_id
  have hγ : Continuous (Function.uncurry fun t (_ : Unit) => alongCurve A c t) :=
    hA.comp continuous_fst
  have hM' : ∀ t, ‖alongCurve A c t‖ ≤ M := fun t => hM _ (Set.mem_range_self t)
  let u : ℝ → ℍ[ℝ] := fun t => seriesTransport (fun t (_ : Unit) => alongCurve A c t) 1 t ()
  have hu0 : u 0 = 1 := seriesTransport_zero _ _
  have hud : ∀ t, HasDerivAt u (-(alongCurve A c t) * u t) t := fun t => by
    have h := hasDerivAt_seriesTransport hγ (y := ()) hM' 1 t
    rwa [one_smul] at h
  exact ⟨u, hu0, hud, holonomyAround_eq_of_solution (fun t _ => hM' t) hu0 hud⟩

/-- For short meridians of the first circle the holonomy of a connection of the configuration
space is within `1/4` of that of the model. -/
theorem exists_norm_holonomyAround_sub_le {B : Form}
    (hB : B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∀ ψ, Real.cos ψ ≠ 1 →
      ‖holonomyAround B (meridianLoop s ψ)‖ = 1 ∧
      ‖holonomyAround B (meridianLoop s ψ) - holonomyAround hopfModel (meridianLoop s ψ)‖ ≤
        1 / 4 := by
  obtain ⟨-, hb, hbre, hbd⟩ := hB
  obtain ⟨C, hC⟩ := hbd 0
  set K := 2 * π * (3 * (|C| * Real.sqrt 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨s, hs, hs2, hKs⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 / 2 ∧ K * Real.sqrt s ≤ 1 / 4 := by
    refine ⟨min (1 / 2) ((1 / (4 * (K + 1))) ^ 2), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    calc K * Real.sqrt (min (1 / 2) ((1 / (4 * (K + 1))) ^ 2)) ≤
        K * (1 / (4 * (K + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          exact (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
      _ ≤ 1 / 4 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs, by linarith⟩
  refine ⟨s, hmem, fun ψ hψ => ?_⟩
  set c := meridianLoop s ψ with hcdef
  have hc : IsHopfLoop c := isHopfLoop_meridianLoop hmem hψ
  have hsplit : ∀ τ, alongCurve B c τ =
      alongCurve hopfModel c τ + alongCurve (B - hopfModel) c τ := fun τ => by
    simp only [alongCurve, Pi.sub_apply, smul_sub]
    abel
  have hre : ∀ τ, (alongCurve hopfModel c τ).re = 0 := fun τ => by
    simp [alongCurve, re_hopfModel]
  have hre' : ∀ τ, (alongCurve B c τ).re = 0 := fun τ => by
    have hz : ∀ a, ((B - hopfModel) a (c τ)).re = 0 := fun a => (hbre _ (hc.mem τ)).2 a
    rw [hsplit, Quaternion.re_add, hre, zero_add]
    simp only [alongCurve, Quaternion.re_add, Quaternion.re_smul, hz, smul_zero, add_zero]
  have hbound : ∀ τ, ‖alongCurve B c τ - alongCurve hopfModel c τ‖ ≤
      3 * (|C| * Real.sqrt 2) * Real.sqrt s := fun τ => by
    rw [hsplit, add_sub_cancel_left]
    refine (norm_alongCurve_le (norm_meridianLoop hmem ψ τ) (C := |C| * Real.sqrt (2 / s))
      fun a => ?_).trans ?_
    · refine (norm_snd_le_pairNorm (posDef_coneMetric hopfFn _) (0, B - hopfModel) a).trans ?_
      rw [mul_comm |C|]
      exact mul_le_mul (Real.sqrt_le_sqrt (coneMetric_hopfFn_diag_le hs hs2 ψ τ a))
        ((hC _ (hc.mem τ)).trans (le_abs_self C)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · calc 3 * (|C| * Real.sqrt (2 / s) * ‖deriv c τ‖) ≤
          3 * (|C| * Real.sqrt (2 / s) * s) := by
            gcongr
            exact norm_deriv_meridianLoop_le hs.le ψ τ
        _ = 3 * (|C| * Real.sqrt 2) * Real.sqrt s := by
            rw [Real.sqrt_div (by norm_num)]
            have := Real.mul_self_sqrt hs.le
            field_simp
            linear_combination -|C| * this
  have hcont : Continuous (alongCurve B c) := by
    rw [funext hsplit]
    exact (hc.alongCurve_bounded.1).add (hc.continuous_alongCurve hb)
  obtain ⟨u, hu0, hu, hhu⟩ := hc.exists_solution hc.alongCurve_bounded.1
  obtain ⟨v, hv0, hv, hhv⟩ := hc.exists_solution hcont
  refine ⟨norm_holonomyAround_of_re_eq_zero fun τ _ => hre' τ, ?_⟩
  rw [hhu, hhv]
  refine (norm_solution_sub_le hre hre' hu0 hu hv0 hv hbound).trans ?_
  rw [hK] at hKs
  linarith

/-- A continuous function without zeros on an interval has one sign at its two ends. -/
theorem mul_pos_of_ne_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Icc a b, f t ≠ 0) : 0 < f a * f b := by
  by_contra hle
  rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab hf ⟨h2, h1⟩
    exact h t ht e
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hf ⟨h1, h2⟩
    exact h t ht e

/-- Every connection of the configuration space of the flat model of the Hopf link with its arc,
for the cone metric, is irreducible: the only gauge transformations that fix it are `±1`. -/
theorem isIrreducible_of_mem_configurationSpace_hopfModel {B : Form}
    (hB : B ∈ configurationSpace greatHopf.complement (coneMetric hopfFn) hopfModel) :
    IsIrreducible greatHopf.complement B := by
  intro g hg hfix
  obtain ⟨s, hs, hclose⟩ := exists_norm_holonomyAround_sub_le hB
  set x₀ := meridianLoop s π 0 with hx₀def
  have hbase : ∀ ψ, meridianLoop s ψ 0 ∈ greatHopf.complement := fun ψ =>
    meridianLoop_mem hs (Or.inr (by rw [Real.cos_zero]; norm_num))
  have hre : ∀ x ∈ greatHopf.complement, (g x).re = (g x₀).re := fun x hx =>
    re_eq_of_gaugeTransform_eq hg hfix hx (hbase π)
  set m := Real.sqrt (1 - (g x₀).re ^ 2)
  have him : ∀ x ∈ greatHopf.complement, ‖(g x).im‖ = m := fun x hx => by
    have h1 : (g x).re ^ 2 + (g x).imI ^ 2 + (g x).imJ ^ 2 + (g x).imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hg.2 x hx, mul_one]
    have h2 : ‖(g x).im‖ ^ 2 = 1 - (g x₀).re ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← hre x hx]
      simp
      linarith
    rw [show m = Real.sqrt (‖(g x).im‖ ^ 2) by rw [h2], Real.sqrt_sq (norm_nonneg _)]
  by_cases hm : m = 0
  · have hreal : ∀ x ∈ greatHopf.complement, g x = ((g x₀).re : ℍ[ℝ]) := fun x hx => by
      have h := norm_eq_zero.1 ((him x hx).trans hm)
      rw [← Quaternion.re_add_im (g x), h, add_zero, hre x hx]
    have hone := hg.2 _ (hbase π)
    rw [hreal _ (hbase π), Quaternion.norm_coe] at hone
    rcases abs_eq zero_le_one |>.1 hone with h | h
    · exact Or.inl fun x hx => by simp [hreal x hx, h]
    · exact Or.inr fun x hx => by simp [hreal x hx, h]
  exfalso
  have hm0 : 0 < m := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hm)
  set w : ℝ → ℍ[ℝ] := fun ψ => (g (meridianLoop s ψ 0)).im with hwdef
  have hwc : Continuous w := by
    refine Quaternion.continuous_im.comp (continuous_iff_continuousAt.2 fun ψ => ?_)
    have h := (hg.1.contDiffAt_radial isOpen_hopfCone complement_greatHopf_eq
      (hbase ψ)).continuousAt.comp (f := fun ψ => meridianLoop s ψ 0)
      (continuous_meridianLoop_base s).continuousAt
    simpa [Function.comp_def, norm_meridianLoop hs] using h
  -- the component along the model's holonomy is at least half the length
  have hkey : ∀ ψ, Real.cos ψ ≠ 1 → ∀ u, u.re = 0 →
      (holonomyAround hopfModel (meridianLoop s ψ) = u ∨
        holonomyAround hopfModel (meridianLoop s ψ) = -u) → m / 2 ≤ |inner ℝ (w ψ) u| := by
    intro ψ hψ u hu0 hu
    obtain ⟨hq, hqh⟩ := hclose ψ hψ
    have hc := isHopfLoop_meridianLoop hs hψ
    have hcomm := commute_holonomyAround_of_gaugeTransform_eq isOpen_hopfCone
      complement_greatHopf_eq hg hfix hc.mem (fun τ => (hc.contDiff.differentiable (by simp)) τ)
      (hc.periodic.eq)
    have h := abs_inner_im_of_commute hcomm hq (h := holonomyAround hopfModel (meridianLoop s ψ))
      (by rcases hu with e | e <;> simp [e, hu0]) hqh
    rw [him _ (hbase ψ)] at h
    rcases hu with e | e <;> rw [e] at h
    · exact h
    · rwa [inner_neg_right, abs_neg] at h
  have hval : ∀ ψ, Real.cos ψ ≠ 1 →
      (0 ≤ Real.cos ψ → holonomyAround hopfModel (meridianLoop s ψ) = meridianAxis ψ ∨
        holonomyAround hopfModel (meridianLoop s ψ) = -meridianAxis ψ) ∧
      (Real.cos ψ ≤ 0 → holonomyAround hopfModel (meridianLoop s ψ) = -imUnit 1) := fun ψ hψ => by
    obtain ⟨v, hv0, hv, hhv⟩ := (isHopfLoop_meridianLoop hs hψ).exists_solution
      (isHopfLoop_meridianLoop hs hψ).alongCurve_bounded.1
    rw [hhv]
    exact transport_meridianLoop hs hψ hv0 hv
  -- the long interval, away from the arc
  have hlong : 0 < inner ℝ (w (π / 2)) (imUnit 1) * inner ℝ (w (3 * π / 2)) (imUnit 1) := by
    refine mul_pos_of_ne_zero_on_Icc (f := fun ψ => inner ℝ (w ψ) (imUnit 1))
      (by linarith [Real.pi_pos]) (hwc.inner continuous_const).continuousOn fun ψ hψ h0 => ?_
    have hcos : Real.cos ψ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hψ.1 (by linarith [hψ.2])
    have h := hkey ψ (by linarith) (imUnit 1) (re_imUnit 1)
      (Or.inr ((hval ψ (by linarith)).2 hcos))
    simp [h0] at h
    linarith
  -- the short interval, across the arc
  set F : ℝ → ℝ := fun ψ => inner ℝ (w ψ) (meridianAxis ψ) with hFdef
  have hFc : Continuous F := hwc.inner continuous_meridianAxis
  have hne : ∀ ψ ∈ Set.Icc (-(π / 2)) (π / 2), F ψ ≠ 0 := fun ψ hψ => by
    have hgen : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), t ≠ 0 → m / 2 ≤ |F t| := fun t ht ht0 => by
      have hcos : Real.cos t ≠ 1 := fun e => ht0 <| by
        exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [ht.1, Real.pi_pos])
          (by linarith [ht.2, Real.pi_pos])).1 e
      exact hkey t hcos _ (re_meridianAxis t)
        ((hval t hcos).1 (Real.cos_nonneg_of_mem_Icc ht))
    have hle : m / 2 ≤ |F ψ| := by
      by_cases h0 : ψ = 0
      · subst h0
        refine ge_of_tendsto (b := m / 2) (hFc.abs.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))) ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (Icc_mem_nhds (show -(π / 2) < (0 : ℝ) by linarith [Real.pi_pos])
            (show (0 : ℝ) < π / 2 by positivity))]
          with t ht0 ht using hgen t ht ht0
      · exact hgen ψ hψ h0
    intro e
    rw [e, abs_zero] at hle
    linarith
  have hshort := mul_pos_of_ne_zero_on_Icc (by linarith [Real.pi_pos]) hFc.continuousOn hne
  have hper : w (-(π / 2)) = w (3 * π / 2) := by
    have e1 : Real.cos (3 * π / 2) = Real.cos (-(π / 2)) := by
      rw [show -(π / 2) = 3 * π / 2 - 2 * π by ring, Real.cos_sub_two_pi]
    have e2 : Real.sin (3 * π / 2) = Real.sin (-(π / 2)) := by
      rw [show -(π / 2) = 3 * π / 2 - 2 * π by ring, Real.sin_sub_two_pi]
    simp only [hwdef, meridianLoop, e1, e2]
  have hplus : meridianAxis (π / 2) = -imUnit 1 := by
    rw [meridianAxis, Real.sin_pi_div_two, Real.smoothTransition.one_of_one_le (by norm_num)]
    simp
  have hminus : meridianAxis (-(π / 2)) = imUnit 1 := by
    rw [meridianAxis, Real.sin_neg, Real.sin_pi_div_two,
      Real.smoothTransition.zero_of_nonpos (by norm_num)]
    simp
  simp only [hFdef, hplus, hminus, hper, inner_neg_right, mul_neg] at hshort
  linarith

end SingularInstanton
