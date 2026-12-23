/-
Coclosed forms over an orbifold with ends which are exact.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinCoclosed

/-!
# Exact coclosed forms over orbifolds with ends

Over an orbifold with an exhaustion of bounded slope let an integrable one-form, with values in a
bundle, have no covariant divergence, and let it be the covariant derivative of a section.  The
section may be unbounded on the ends, but its product with a function of its length is bounded.  So
the form vanishes.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.eq_zero_of_integrable`: the form vanishes.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set MeasureTheory Manifold Filter

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {τ : X → ℝ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **Integrable coclosed forms which are exact vanish.** -/
theorem eq_zero_of_integrable (hτ : T.IsExhaustion τ) {a : X → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) (hi : Integrable a T.volume) (h0 : ∀ x, F.divergence a x = 0)
    {f : X → V} (hf : F.IsSmooth f) (hd : F.gradient f = a) : a = 0 := by
  obtain ⟨r, hr0, hr1, hr⟩ := F.exists_damping f
  obtain ⟨ψ, C, hC0, -, -, hψs, hψ, hψ0, hψ1⟩ := hτ.exists_cutoffs
  have hrs : IsSmoothFunction I r := isSmoothFunction_iff.2 fun x => (hr x (hf.isSmoothAt x)).1
  have hs : F.IsSmooth fun y => r y • f y := hf.smul hrs
  set g : X → ℝ := fun y => r y ^ 3 * ‖a y‖ ^ 2
  have hg : Continuous g := (hrs.continuous.pow 3).mul (ha.continuous_norm.pow 2)
  have hg0 (y : X) : 0 ≤ g y := mul_nonneg (pow_pos (hr0 y) 3).le (sq_nonneg _)
  have hc (k : ℕ) : HasCompactSupport fun y => ψ k (τ y) := hτ.hasCompactSupport_comp (hψ0 k)
  have hig (k : ℕ) : Integrable (fun y => ψ k (τ y) ^ 2 * g y) T.volume :=
    (((hψs k).contMDiff.continuous.pow 2).mul hg).integrable_of_hasCompactSupport
      (((hc k).comp_left (zero_pow two_ne_zero)).mul_right)
  have key (k : ℕ) : ∫ y, ψ k (τ y) ^ 2 * g y ∂T.volume ≤
      2 * C * n * (∫ y, ‖a y‖ ∂T.volume) / (k + 1) := by
    have hφ := (hψs k).contMDiff
    have h1 : F.IsSmooth fun y => ψ k (τ y) • r y • f y := hs.smul hφ
    have h2 : F.IsSmooth fun y => ψ k (τ y) • ψ k (τ y) • r y • f y := h1.smul hφ
    have h3 : HasCompactSupport fun y => ψ k (τ y) • ψ k (τ y) • r y • f y := (hc k).smul_right
    set P : X → ℝ := fun y => ⟪F.gradient (fun y => ψ k (τ y) • ψ k (τ y) • r y • f y) y, a y⟫
    have hP : Integrable P T.volume := ((isSmooth_gradient h2).contMDiff_inner
      ha).continuous.integrable_of_hasCompactSupport (HasCompactSupport.intro h3 fun y hy => by
        rw [gradient_eq_zero_of_notMem_tsupport hy, inner_zero_left])
    have hP0 : ∫ y, P y ∂T.volume = 0 := by
      have h := F.integral_inner_divergence h2 ha (.inl h3)
      simp only [h0, inner_zero_right, integral_zero] at h
      exact neg_eq_zero.1 h.symm
    have hle (y : X) : ψ k (τ y) ^ 2 * g y ≤ P y + 2 * C * n / (k + 1) * ‖a y‖ := by
      obtain ⟨hp, hq⟩ := hψ k y
      have h4 (i : Fin n) : ψ k (τ y) ^ 2 * ⟪F.deriv i (fun y => r y • f y) y, a y i⟫ -
          2 * (C / (k + 1) * ‖a y‖) ≤
            ⟪F.deriv i (fun y => ψ k (τ y) • ψ k (τ y) • r y • f y) y, a y i⟫ := by
        rw [deriv_smul (hφ.isDiffFunctionAt y) (h1.isDiffAt y),
          deriv_smul (hφ.isDiffFunctionAt y) (hs.isDiffAt y)]
        simp only [inner_add_left, real_inner_smul_left, smul_add]
        have h5 : |r y * ⟪f y, a y i⟫| ≤ ‖a y‖ := by
          rw [← real_inner_smul_left]
          exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hr1 y) (PiLp.norm_apply_le _ i)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        have h6 : |ψ k (τ y) * (T.frameDeriv i (fun y => ψ k (τ y)) y * (r y * ⟪f y, a y i⟫))| ≤
            C / (k + 1) * ‖a y‖ := by
          rw [abs_mul, abs_mul]
          exact (mul_le_of_le_one_left (by positivity) hp).trans
            (mul_le_mul (hq i) h5 (abs_nonneg _) (by positivity))
        linear_combination 2 * h6 + 2 * neg_abs_le
          (ψ k (τ y) * (T.frameDeriv i (fun y => ψ k (τ y)) y * (r y * ⟪f y, a y i⟫)))
      have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h4 i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h5
      have h6 := mul_le_mul_of_nonneg_left (hr y (hf.isSmoothAt y)).2 (sq_nonneg (ψ k (τ y)))
      rw [hd, PiLp.inner_apply] at h6
      have h7 : P y = ∑ i, ⟪F.deriv i (fun y => ψ k (τ y) • ψ k (τ y) • r y • f y) y, a y i⟫ :=
        PiLp.inner_apply _ _
      rw [h7]
      exact (h6.trans (sub_le_iff_le_add.1 h5)).trans_eq (by ring)
    refine (integral_mono (hig k) (hP.add (hi.norm.const_mul _)) hle).trans_eq ?_
    rw [integral_add' hP (hi.norm.const_mul _), hP0, zero_add, integral_const_mul,
      div_mul_eq_mul_div]
  by_contra hne
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  obtain ⟨j, hj⟩ := exists_nat_ge (τ x)
  have hpos : 0 < ∫ y, ψ j (τ y) ^ 2 * g y ∂T.volume := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
      (((hψs j).contMDiff.continuous.pow 2).mul hg)
      (((hc j).comp_left (zero_pow two_ne_zero)).mul_right)
      (fun y => mul_nonneg (sq_nonneg _) (hg0 y)) ?_
    rw [hψ1 j _ (hj.trans (by simp)), one_pow, one_mul]
    exact (mul_pos (pow_pos (hr0 x) 3) (pow_pos (norm_pos_iff.2 hx) 2)).ne'
  refine hpos.not_ge (ge_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat
    (2 * C * n * ∫ y, ‖a y‖ ∂T.volume)).comp (tendsto_add_atTop_nat 1))
      ((eventually_ge_atTop (2 * j + 1)).mono fun k hk => ?_))
  refine ((integral_mono (hig j) (hig k) fun y => ?_).trans (key k)).trans_eq (by simp)
  have hk' : 2 * (j + 1 : ℝ) ≤ k + 1 := by exact_mod_cast (by lia : 2 * (j + 1) ≤ k + 1)
  refine mul_le_mul_of_nonneg_right ?_ (hg0 y)
  rcases le_total (τ y) (k + 1) with hy | hy
  · rw [hψ1 k _ hy, one_pow]
    exact (sq_le_one_iff_abs_le_one _).2 (hψ j y).1
  · rw [hψ0 j _ (hk'.trans hy)]
    exact (zero_pow two_ne_zero).trans_le (sq_nonneg _)

end FurtherProofs.Orbifold.MetricBundle
