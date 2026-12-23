/-
The wound longitude of a tube frame is the framing curve.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# The framing curve

In a tube frame the longitude that winds along the meridian and back is isotopic to the parallel of
the tube: an annulus in the wider tube of the frame, off the open tube, joins them.  So it is the
framing curve of the knot.

## Main result

* `FloerAnalysis.Surgery.IsTubeFrame.isFramingCurve`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T T' : Knot.Tube K} {φ : Fin t → E3 → Y}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ δ : ℝ} {σ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}

/-- A continuous function of a parameter and an angle that is zero at angles of absolute value at
least one is continuous on the circle. -/
theorem continuous_comp_arg {P : Type*} [TopologicalSpace P] {g : P × ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ p x, 1 ≤ |x| → g (p, x) = 0) :
    Continuous fun q : P × Circle => g (q.1, Complex.arg (q.2 : ℂ)) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : (q.2 : ℂ) ∈ Complex.slitPlane
  · exact hg.continuousAt.comp (continuousAt_fst.prodMk (ContinuousAt.comp
      (f := fun r : P × Circle => (r.2 : ℂ)) (x := q) (Complex.continuousAt_arg hq)
      (continuous_subtype_val.comp continuous_snd).continuousAt))
  · have h : ∀ᶠ r : P × Circle in 𝓝 q, g (r.1, Complex.arg (r.2 : ℂ)) = 0 := by
      have hre : ((q.2 : Circle) : ℂ).re < 0 := by
        rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hq
        refine hq.1.lt_of_ne fun h => ?_
        exact q.2.coe_ne_zero (Complex.ext h hq.2)
      filter_upwards [((Complex.continuous_re.comp (continuous_subtype_val.comp
        continuous_snd)).continuousAt.eventually_lt_const hre :
          ∀ᶠ r : P × Circle in 𝓝 q, ((r.2 : Circle) : ℂ).re < 0)] with r hr
      refine h0 _ _ (le_of_not_gt fun h => hr.not_ge ?_)
      exact (Complex.abs_arg_le_pi_div_two_iff.1 (h.le.trans (by linarith [Real.pi_gt_three])))
    exact (continuousAt_const (y := (0 : ℝ))).congr (h.mono fun _ h => h.symm)

/-- **The framing curve**: in a wider tube, mirrored, an annulus off the open tube joins the
parallel of the tube to the shifted longitude. -/
theorem IsTubeFrame.isFramingCurve (W : IsTubeFrame T' φ ι F a₀ δ₀ σ) (hι : Injective ι) {v : ℂ}
    (hv : 1 < ‖v‖) (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w))
    (hf : IsShift δ f) (hf0 : ∀ x, δ ≤ |x| → f x = 0) :
    ∃ A : unitInterval × Circle → Y, Continuous A ∧ Injective A ∧
      Set.range A ⊆ tunnelBody T' φ \ T.openTube ∧
      (Set.range fun u : Circle => A (0, u)) = (Set.range fun s : ℝ => T 0 (s, 1)) ∧
      (Set.range fun u : Circle => A (1, u)) = Set.range (ι ∘ F.wound f F.μ) := by
  have hv0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans hv)
  have hδ := W.pos
  set c₀ : ℂ := starRingEnd ℂ v⁻¹ with hc₀
  have hn : ‖c₀‖ = ‖v‖⁻¹ := by rw [hc₀, RCLike.norm_conj, norm_inv]
  have hn0 : 0 < ‖c₀‖ := by rw [hn]; exact inv_pos.2 (one_pos.trans hv)
  have hn1 : ‖c₀‖ < 1 := by rw [hn]; exact inv_lt_one_of_one_lt₀ hv
  -- the angle of the longitude along the shift
  let g : unitInterval × ℝ → ℝ := fun p =>
    σ (F.s₀ + p.1 * f (-p.2 / δ₀), -p.2 / δ₀) - σ (F.s₀, -p.2 / δ₀)
  have hg : Continuous g := by
    have h1 := W.contDiff_angle.continuous
    have h2 := hf.contDiff.continuous
    fun_prop
  have hg0 : ∀ p x, 1 ≤ |x| → g (p, x) = 0 := fun p x hx => by
    have : f (-x / δ₀) = 0 := hf0 _ (hf.lt_one.le.trans (hx.trans (by
      rw [abs_div, abs_neg, abs_of_pos hδ]
      exact le_div_self (abs_nonneg x) hδ W.le_one)))
    simp [g, this]
  let r : unitInterval → ℝ := fun p => (1 - p) * ‖c₀‖ + p
  have hr : ∀ p, 0 < r p := fun p => by
    have h1 := p.2.1
    have h2 := p.2.2
    show 0 < (1 - (p : ℝ)) * ‖c₀‖ + p
    nlinarith
  have hrm : ∀ p p' : unitInterval, r p = r p' → p = p' := fun p p' h => by
    have : (1 - (p : ℝ)) * ‖c₀‖ + p = (1 - (p' : ℝ)) * ‖c₀‖ + p' := h
    exact Subtype.ext (by nlinarith)
  let ψ : unitInterval × Circle → ℝ := fun p => (1 - p.1) * Complex.arg c₀ + p.1 * F.s₀ +
    g (p.1, Complex.arg ((p.2 * (Circle.exp a₀)⁻¹ : Circle) : ℂ))
  have hψ : Continuous ψ := by
    have h1 : Continuous fun p : unitInterval × Circle =>
        g (p.1, Complex.arg ((p.2 * (Circle.exp a₀)⁻¹ : Circle) : ℂ)) :=
      (continuous_comp_arg hg hg0).comp (continuous_fst.prodMk (continuous_snd.mul_const _))
    exact Continuous.add (by fun_prop) h1
  let w : unitInterval × Circle → ℂ := fun p => r p.1 * (Circle.exp (ψ p) : ℂ)
  have hw : ∀ p, ‖w p‖ = r p.1 := fun p => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr _).le]
  have hwc : Continuous w := by
    have h1 : Continuous r := by fun_prop
    exact (Complex.continuous_ofReal.comp (h1.comp continuous_fst)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp hψ))
  refine ⟨fun p => T' 0 (Complex.arg (p.2 : ℂ), w p),
    T'.isOpenEmbedding_apply_arg.continuous.comp (continuous_snd.prodMk hwc), fun p p' h => ?_, ?_,
    ?_, ?_⟩
  · have h' : (p.2, w p) = (p'.2, w p') := T'.isOpenEmbedding_apply_arg.injective h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (hrm _ _ ((hw p).symm.trans ((congrArg norm h2).trans (hw p')))) h1
  · rintro _ ⟨p, rfl⟩
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    refine ⟨Or.inl (T'.apply_mem_closedTube_iff.2 ?_), ?_⟩
    · rw [hw]
      show (1 - (p.1 : ℝ)) * ‖c₀‖ + p.1 ≤ 1
      nlinarith
    · show T' 0 (Complex.arg (p.2 : ℂ), w p) ∉ T.openTube
      rw [hT, T.apply_mem_openTube_iff, norm_mul, RCLike.norm_conj, hw, not_lt]
      have : ‖c₀‖ ≤ r p.1 := by
        show ‖c₀‖ ≤ (1 - (p.1 : ℝ)) * ‖c₀‖ + p.1
        nlinarith
      calc (1 : ℝ) = ‖v‖ * ‖c₀‖ := by rw [hn, mul_inv_cancel₀ (one_pos.trans hv).ne']
        _ ≤ ‖v‖ * r p.1 := mul_le_mul_of_nonneg_left this (norm_nonneg v)
  · have h0 : ∀ u : Circle,
        T' 0 (Complex.arg (u : ℂ), w (0, u)) = T 0 (Complex.arg (u : ℂ), 1) := by
      intro u
      have : w (0, u) = c₀ := by
        simp only [w, r, ψ, g, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, sub_self]
        rw [Circle.coe_exp]
        exact Complex.norm_mul_exp_arg_mul_I c₀
      rw [this, hT, hc₀, Complex.conj_conj, mul_inv_cancel₀ hv0]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, (h0 u).symm⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨Circle.exp s, (h0 _).trans (T.apply_arg_exp 0 s 1)⟩
  · -- the shifted longitude in the band and off it
    have hlong : ∀ x : ℝ, |x| < 1 → Circle.exp (σ (F.s₀, x)) = Circle.exp F.s₀ := fun x hx => by
      obtain ⟨a, ha⟩ := W.level_long.subset ⟨Circle.exp x, rfl⟩
      have h1 : T' 0 (a, (Circle.exp F.s₀ : ℂ)) =
          T' 0 (a₀ - δ₀ * x, (Circle.exp (σ (F.s₀, x)) : ℂ)) :=
        ha.trans ((congrArg ι (F.isRadius.apply_exp x hx)).trans (W.level_band (F.s₀, x) hx))
      exact Circle.ext (T'.disc_eq_of_apply_eq h1).symm
    have hw1 : ∀ u : Circle, w (1, u) =
        (Circle.exp (F.s₀ + g (1, Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ))) : ℂ) := by
      intro u
      simp only [w, r, ψ, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
        Complex.ofReal_one]
    have harg : ∀ x : ℝ, |x| < 1 →
        Complex.arg ((Circle.exp (a₀ - δ₀ * x) * (Circle.exp a₀)⁻¹ : Circle) : ℂ) =
          -(δ₀ * x) := fun x hx => by
      have h1 : |δ₀ * x| < 1 := by
        rw [abs_mul, abs_of_pos hδ]
        exact (mul_le_of_le_one_left (abs_nonneg x) W.le_one).trans_lt hx
      have h2 := abs_lt.1 h1
      rw [← Circle.exp_neg, ← Circle.exp_add, show a₀ - δ₀ * x + -a₀ = -(δ₀ * x) by ring]
      exact Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
    have hin : ∀ x : ℝ, |x| < 1 → T' 0 (Complex.arg (Circle.exp (a₀ - δ₀ * x) : ℂ),
        w (1, Circle.exp (a₀ - δ₀ * x))) = ι (F.wound f F.μ (Circle.exp x)) := fun x hx => by
      rw [hw1, harg x hx, T'.apply_arg_exp, F.wound_self_exp f hx, W.level_band _ hx]
      have : -(-(δ₀ * x)) / δ₀ = x := by field_simp
      simp only [g, this, Set.Icc.coe_one, one_mul]
      rw [Circle.exp_add, Circle.exp_sub, hlong x hx, mul_div_cancel]
    have hout : ∀ u : Circle, δ₀ ≤ |Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ)| →
        w (1, u) = (Circle.exp F.s₀ : ℂ) := fun u hu => by
      have : f (-Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ) / δ₀) = 0 :=
        hf0 _ (hf.lt_one.le.trans (by rwa [abs_div, abs_neg, abs_of_pos hδ, one_le_div hδ]))
      have h1 : g (1, Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ)) = 0 := by
        simp only [g, this, mul_zero, add_zero, sub_self]
      rw [hw1, h1, add_zero]
    -- the angle from the band and the points of the longitude
    have hexp : ∀ u : Circle,
        u = Circle.exp (a₀ + Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ)) := fun u => by
      rw [Circle.exp_add, Circle.exp_arg, mul_comm, inv_mul_cancel_right]
    have hband : ∀ x : ℝ, |x| < 1 → ι (F.long (Circle.exp x)) =
        T' 0 (a₀ - δ₀ * x, (Circle.exp F.s₀ : ℂ)) := fun x hx => by
      rw [← hlong x hx, F.isRadius.apply_exp x hx, W.level_band (F.s₀, x) hx]
    have hoff : ∀ u v' : Circle, ι (F.long v') = T' 0 (Complex.arg (u : ℂ), (Circle.exp F.s₀ : ℂ)) →
        ((∀ x : ℝ, |x| < 1 → v' ≠ Circle.exp x) ↔
          δ₀ ≤ |Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ)|) := by
      refine fun u v' h => ⟨fun hv => ?_, ?_⟩
      · by_contra! hu
        have hx : |-Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ) / δ₀| < 1 := by
          rwa [abs_div, abs_neg, abs_of_pos hδ, div_lt_one hδ]
        have h1 := hband _ hx
        rw [mul_div_cancel₀ _ hδ.ne', sub_neg_eq_add, ← T'.apply_arg_exp, ← hexp u, ← h] at h1
        exact hv _ hx (F.isRadius.isSmoothEmbedding.isEmbedding.injective (hι h1)).symm
      · rintro hu x hx rfl
        obtain ⟨-, -, k, hk⟩ := T'.injective ((hband x hx).symm.trans h)
        have h1 : u = Circle.exp (a₀ - δ₀ * x) := by
          rw [← Circle.exp_arg u]
          exact Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩
        rw [h1, harg x hx, abs_neg, abs_mul, abs_of_pos hδ] at hu
        exact hu.not_gt (mul_lt_of_lt_one_right hδ hx)
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      by_cases hu : δ₀ ≤ |Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ)|
      · obtain ⟨v', hv'⟩ := W.level_long.superset ⟨Complex.arg (u : ℂ), rfl⟩
        refine ⟨v', ?_⟩
        have h1 := (hoff u v' hv').2 hu
        show ι (F.wound f F.μ v') = T' 0 (Complex.arg (u : ℂ), w (1, u))
        rw [F.wound_self_eq_long hf fun x hx => h1 x (hx.trans hf.lt_one), hout u hu]
        exact hv'
      · have h1 := hin (-Complex.arg ((u * (Circle.exp a₀)⁻¹ : Circle) : ℂ) / δ₀)
          (by rwa [abs_div, abs_neg, abs_of_pos hδ, div_lt_one hδ, ← not_le])
        rw [mul_div_cancel₀ _ hδ.ne', sub_neg_eq_add, ← hexp u] at h1
        exact ⟨_, h1.symm⟩
    · rintro _ ⟨v', rfl⟩
      rcases F.wound_cases hf F.μ v' with ⟨h, -⟩ | ⟨-, x, hx, rfl, -⟩ | ⟨-, hne, h⟩
      · exact absurd rfl h
      · exact ⟨_, hin x hx⟩
      · obtain ⟨a, ha⟩ := W.level_long.subset ⟨v', rfl⟩
        have h1 : ι (F.long v') =
            T' 0 (Complex.arg (Circle.exp a : ℂ), (Circle.exp F.s₀ : ℂ)) := by
          rw [T'.apply_arg_exp]
          exact ha.symm
        refine ⟨Circle.exp a, ?_⟩
        show T' 0 (Complex.arg (Circle.exp a : ℂ), w (1, Circle.exp a)) = ι (F.wound f F.μ v')
        rw [hout _ ((hoff _ _ h1).1 hne), h, h1]

end FloerAnalysis.Surgery

end
