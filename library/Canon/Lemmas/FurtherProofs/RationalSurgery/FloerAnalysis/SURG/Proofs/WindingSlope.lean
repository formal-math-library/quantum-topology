/-
The winding curve is a circle of slope one more than the turns on the boundary torus.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.CircleLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SlopeLoop

/-!
# The slope of the winding curve

Let the surface lie in a three-manifold so that the band is a band about a meridian of a tube,
read at the angles `σ`, and the longitude is a parallel. The winding curve is then the circle of
slope `a + b + 1` on the boundary torus, the graph of a smooth function.

## Main results

* `FloerAnalysis.Surgery.exists_circleFunction`: smooth functions on the circle from one period;
* `FloerAnalysis.Surgery.exists_windingSlope`: the winding curve is a circle of the slope.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery

/-- A smooth function that agrees with itself one period later near `-π` is a smooth function on
the circle over the period about `0`. -/
theorem exists_circleFunction {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {η : ℝ} (hη : 0 < η)
    (hper : ∀ x, |x + π| < η → g (x + 2 * π) = g x) :
    ∃ f : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f ∧ ∀ x ∈ Icc (-π) π, f (Circle.exp x) = g x := by
  set P : ℝ → ℝ := fun x => g (toIcoMod Real.two_pi_pos (-π) x) with hPd
  have hP : Periodic P (2 * π) := fun x => by
    simp only [hPd, toIcoMod_add_right]
  have hloc : ∀ y x : ℝ, toIcoMod Real.two_pi_pos (-π) x = y → ∀ᶠ z in 𝓝 x,
      P z = g (z - (x - y)) := by
    intro y x hy
    have hxy : ∃ m : ℤ, x - y = m * (2 * π) := by
      refine ⟨toIcoDiv Real.two_pi_pos (-π) x, ?_⟩
      rw [← hy, self_sub_toIcoMod, zsmul_eq_mul]
    obtain ⟨m, hm⟩ := hxy
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-π) x
    rw [hy] at hmem
    have hπ := Real.pi_pos
    have hcont : Tendsto (fun z => z - (x - y)) (𝓝 x) (𝓝 y) := by
      simpa using ((continuous_id.sub continuous_const).tendsto
        (f := fun z : ℝ => z - (x - y)) x)
    have hmin := lt_min hη (sub_pos.2 (show y < π by linarith [hmem.2]))
    filter_upwards [hcont (Ioo_mem_nhds (by linarith : y - min η (π - y) < y)
      (by linarith : y < y + min η (π - y)))] with z hz
    obtain ⟨h1, h2⟩ := hz
    set w := z - (x - y) with hw
    have hmin1 := min_le_left η (π - y)
    have hmin2 := min_le_right η (π - y)
    have hzw : z = w + m • (2 * π) := by rw [zsmul_eq_mul, hw]; linarith
    simp only [hPd, hzw, toIcoMod_add_zsmul]
    rcases le_or_gt (-π) w with hge | hlt
    · rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨hge, by linarith⟩]
    · rw [← toIcoMod_add_right Real.two_pi_pos, (toIcoMod_eq_self Real.two_pi_pos).2
        ⟨by linarith [hmem.1], by linarith⟩]
      exact hper w (abs_lt.2 ⟨by linarith [hmem.1], by linarith⟩)
  have hPs : ContDiff ℝ ∞ P := contDiff_iff_contDiffAt.2 fun x =>
    (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq
      (hloc _ x rfl)
  refine ⟨Manifold.circleDescent P,
    Manifold.contMDiff_circleDescent hPs.contMDiff hP, fun x hx => ?_⟩
  rw [Manifold.circleDescent_exp hP]
  simp only [hPd]
  rcases hx.2.lt_or_eq with hlt | heq
  · rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨hx.1, by linarith⟩]
  · have hmod : toIcoMod Real.two_pi_pos (-π) π = -π := (toIcoMod_eq_iff Real.two_pi_pos).2
      ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, 1, by rw [one_zsmul]; ring⟩
    rw [heq, hmod, ← hper (-π) (by simpa using hη)]
    congr 1
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {L : S → Y} {G : ℝ × ℝ → S} {c : Circle → S} {σ : ℝ × ℝ → ℝ} {a₀ δ₀ θ₀ : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A parallel through the band at `θ₀` keeps the angle `θ₀` across the band, up to periods. -/
theorem angle_eq_of_parallel (hσ : Continuous σ) (hper : ∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π)
    (h0 : ∀ s, σ (s, 0) = s)
    (hG : ∀ p : ℝ × ℝ, |p.2| < 1 → L (G p) = T 0 (a₀ - δ₀ * p.2, (Circle.exp (σ p) : ℂ)))
    (hc : ∀ θ : ℝ, |θ| < 1 → c (Circle.exp θ) = G (θ₀, θ))
    (hrange : range (fun u => L (c u)) = range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)))
    (k : ℤ) {θ : ℝ} (hθ : |θ| < 1) : σ (θ₀ + k * (2 * π), θ) = θ₀ + k * (2 * π) := by
  have hexp : ∀ u ∈ Ioo (-1 : ℝ) 1, Circle.exp (σ (θ₀, u)) = Circle.exp θ₀ := fun u hu => by
    have hu' : |u| < 1 := abs_lt.2 hu
    obtain ⟨a, ha⟩ := hrange ▸ mem_range_self (f := fun v => L (c v)) (Circle.exp u)
    simp only [hc u hu', hG (θ₀, u) hu'] at ha
    exact (Subtype.coe_injective (T.disc_eq_of_apply_eq ha)).symm
  have h := sub_eq_sub_of_exp_eq isPreconnected_Ioo (P := fun u => σ (θ₀, u)) (Q := fun _ => θ₀)
    (hσ.comp (by fun_prop)).continuousOn continuousOn_const hexp
    (a := (0 : ℝ)) (b := θ) (by norm_num) (abs_lt.1 hθ)
  have hp : Periodic (fun u => σ (u, θ) - u) (2 * π) := fun u => by
    simp only [hper]
    ring
  have hk : σ (θ₀ + k * (2 * π), θ) - (θ₀ + k * (2 * π)) = σ (θ₀, θ) - θ₀ := hp.int_mul k θ₀
  rw [h0] at h
  linarith

/-- **The winding curve is a circle of slope `a + b + 1`.** -/
theorem exists_windingSlope (hL : Injective L) (hGb : IsBand G) (hcr : IsBandRadius G c θ₀)
    (hσ : ContDiff ℝ ∞ σ) (hper : ∀ s t, σ (s + 2 * π, t) = σ (s, t) + 2 * π)
    (h0 : ∀ s, σ (s, 0) = s) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1)
    (hG : ∀ p : ℝ × ℝ, |p.2| < 1 → L (G p) = T 0 (a₀ - δ₀ * p.2, (Circle.exp (σ p) : ℂ)))
    (hrange : range (fun u => L (c u)) = range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)))
    {δ ε : ℝ} (a b : ℕ) (h : IsMiddle δ ε) (hδ : δ < 1) :
    ∃ f : Circle → ℝ, ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f ∧
      range (fun u => L (windingCurve G c δ ε a b u)) =
        range (slopeLoop T ((a + b + 1 : ℕ) : ℤ) 1 (-1) 0 f) := by
  set p : ℤ := ((a + b + 1 : ℕ) : ℤ) with hp
  have hδpos : 0 < δ := h.pos.trans h.lt
  have hangle := fun (k : ℤ) (θ : ℝ) => angle_eq_of_parallel (θ := θ) hσ.continuous hper h0 hG
    hcr.apply_exp hrange k
  -- a cutoff of the height, equal to it on the middle and inside the band
  set ρ : ℝ := (1 + δ) / 2 with hρ
  set χ : ℝ → ℝ := fun x => x * Real.smoothTransition ((ρ ^ 2 - x ^ 2) / (ρ ^ 2 - δ ^ 2)) with hχd
  have hden : 0 < ρ ^ 2 - δ ^ 2 := by rw [hρ]; nlinarith
  have hχ : ContDiff ℝ ∞ χ := contDiff_id.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))
  have hχeq : ∀ x, |x| ≤ δ → χ x = x := fun x hx => by
    simp only [hχd]
    rw [Real.smoothTransition.one_of_one_le ?_, mul_one]
    rw [one_le_div hden]
    nlinarith [abs_nonneg x, sq_abs x]
  have hχlt : ∀ x, |χ x| < 1 := fun x => by
    rcases lt_or_ge |x| ρ with hx | hx
    · rw [hχd, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      calc |x| * _ ≤ |x| * 1 :=
            mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (abs_nonneg x)
        _ < 1 := by rw [mul_one]; linarith [hρ]
    · simp only [hχd]
      rw [Real.smoothTransition.zero_of_nonpos ?_, mul_zero, abs_zero]
      · exact one_pos
      · refine div_nonpos_of_nonpos_of_nonneg ?_ hden.le
        nlinarith [abs_nonneg x, sq_abs x]
  -- the angle along the winding curve
  set H : ℝ → ℝ := fun x => σ (θ₀ + windingShift δ ε a b x, χ x) - θ₀ with hHd
  have hHs : ContDiff ℝ ∞ H :=
    (hσ.comp ((contDiff_const.add (h.isShift hδ a b).contDiff).prodMk hχ)).sub contDiff_const
  have hleft : ∀ x, x ≤ -δ → H x = 0 := fun x hx => by
    have := hangle 0 (χ x) (hχlt x)
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    simp [hHd, windingShift, h.windingTurns_of_le a b hx, this]
  have hright : ∀ x, δ ≤ x → H x = -(p * (2 * π)) := fun x hx => by
    have := hangle (-p) (χ x) (hχlt x)
    simp only [hHd, windingShift, h.windingTurns_of_ge a b hx]
    rw [show θ₀ + -(2 * π * ((a : ℝ) + b + 1)) = θ₀ + ((-p : ℤ) : ℝ) * (2 * π) by
      rw [hp]; push_cast; ring, this]
    push_cast
    ring
  have hout : ∀ x, δ ≤ |x| → Circle.exp (θ₀ + H x) = Circle.exp θ₀ := fun x hx => by
    refine Circle.exp_eq_exp.2 ?_
    rcases le_abs'.1 hx with h' | h'
    · exact ⟨0, by simp [hleft x h']⟩
    · exact ⟨-p, by rw [hright x h']; push_cast; ring⟩
  have hband : ∀ x, |x| < 1 →
      Circle.exp (σ (θ₀ + windingShift δ ε a b x, x)) = Circle.exp (θ₀ + H x) := fun x hx => by
    by_cases hxδ : |x| ≤ δ
    · simp [hHd, hχeq x hxδ]
    · rw [hout x (not_le.1 hxδ).le]
      obtain ⟨k, hk⟩ := (h.isShift hδ a b).period x (not_le.1 hxδ).le
      rw [hk, hangle k x hx]
      exact Circle.exp_eq_exp.2 ⟨k, by ring⟩
  -- the function of the slope
  set g : ℝ → ℝ := fun x => p * (x + a₀) - θ₀ - H (-x / δ₀) with hgd
  have hgs : ContDiff ℝ ∞ g :=
    ((contDiff_const.mul (contDiff_id.add contDiff_const)).sub contDiff_const).sub
      (hHs.comp (contDiff_id.neg.div_const _))
  obtain ⟨f₀, hf₀, hf₀g⟩ := exists_circleFunction hgs one_pos fun x hx => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have hπ := Real.pi_gt_three
    simp only [hgd]
    rw [hleft (-(x + 2 * π) / δ₀) (by rw [div_le_iff₀ hδ₀]; nlinarith),
      hright (-x / δ₀) (by rw [le_div_iff₀ hδ₀]; nlinarith)]
    ring
  set f : Circle → ℝ := fun u => f₀ (u * Circle.exp (-a₀)) with hfd
  have hmul : ContMDiff (𝓡 1) (𝓡 1) ∞ fun u : Circle => u * Circle.exp (-a₀) :=
    contMDiff_id.mul contMDiff_const
  refine ⟨f, hf₀.comp hmul, ?_⟩
  have hdet : (0 : ℤ) * p - 1 * (-1) = 1 := by ring
  have hslope : ∀ x ∈ Icc (-π) π, slopeLoop T p 1 (-1) 0 f (Circle.exp (a₀ + x)) =
      T 0 (a₀ + x, (Circle.exp (θ₀ + H (-x / δ₀)) : ℂ)) := fun x hx => by
    rw [slopeLoop_exp hdet, slopePoint]
    have hfx : f (Circle.exp (a₀ + x)) = g x := by
      rw [← hf₀g x hx, hfd]
      simp only [← Circle.exp_add]
      rw [add_neg_cancel_comm]
    rw [hfx, show ((1 : ℤ) : ℝ) * (a₀ + x) + ((0 : ℤ) : ℝ) * g x = a₀ + x by push_cast; ring,
      show (p : ℝ) * (a₀ + x) + ((-1 : ℤ) : ℝ) * g x = θ₀ + H (-x / δ₀) by
        simp only [hgd]; push_cast; ring]
  have hperiod : ∀ (y : ℝ) (w : ℂ), ∃ x ∈ Icc (-π) π, ∃ m : ℤ, y = a₀ + x + m * (2 * π) ∧
      T 0 (y, w) = T 0 (a₀ + x, w) := fun y w => by
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-π) (y - a₀)
    have hsum := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) (y - a₀)
    rw [zsmul_eq_mul] at hsum
    refine ⟨_, ⟨hmem.1, by linarith [hmem.2]⟩, toIcoDiv Real.two_pi_pos (-π) (y - a₀),
      by linarith, ?_⟩
    have hTp : Periodic (fun z => T 0 (z, w)) (2 * π) := fun z => T.periodic 0 z w
    conv_lhs => rw [show y = a₀ + toIcoMod Real.two_pi_pos (-π) (y - a₀) +
      toIcoDiv Real.two_pi_pos (-π) (y - a₀) * (2 * π) by linarith]
    exact hTp.int_mul _ _
  -- the longitude in the band
  have hlong : ∀ x, |x| < δ₀ →
      L (c (Circle.exp (-x / δ₀))) = T 0 (a₀ + x, (Circle.exp θ₀ : ℂ)) := fun x hx => by
    have hx1 : |-x / δ₀| < 1 := by rwa [abs_div, abs_neg, abs_of_pos hδ₀, div_lt_one hδ₀]
    rw [hcr.apply_exp _ hx1, hG (θ₀, -x / δ₀) hx1]
    have := hangle 0 (-x / δ₀) hx1
    simp only [Int.cast_zero, zero_mul, add_zero] at this
    simp only [this, mul_div_cancel₀ _ hδ₀.ne', sub_neg_eq_add]
  refine subset_antisymm (range_subset_iff.2 fun u => ?_) (range_subset_iff.2 fun u => ?_)
  · by_cases hu : ∀ x : ℝ, |x| < δ → u ≠ Circle.exp x
    · obtain ⟨y, hy⟩ := hrange ▸ mem_range_self (f := fun v => L (c v)) u
      obtain ⟨x, hx, m, -, hyx⟩ := hperiod y (Circle.exp θ₀ : ℂ)
      refine ⟨Circle.exp (a₀ + x), ?_⟩
      simp only at hy
      show _ = L _
      rw [hslope x hx, hcr.windingCurve_eq hGb a b h hδ hu, ← hy, hyx,
        hout _ ?_]
      by_contra hlt
      rw [not_le, abs_div, abs_neg, abs_of_pos hδ₀, div_lt_iff₀ hδ₀] at hlt
      refine hu (-x / δ₀) ?_ (hcr.isSmoothEmbedding.isEmbedding.injective (hL ?_))
      · rwa [abs_div, abs_neg, abs_of_pos hδ₀, div_lt_iff₀ hδ₀]
      · rw [hlong x (hlt.trans_le (by nlinarith)), ← hy, hyx]
    · push Not at hu
      obtain ⟨τ, hτ, rfl⟩ := hu
      refine ⟨Circle.exp (a₀ + -(δ₀ * τ)), ?_⟩
      obtain ⟨hτ1, hτ2⟩ := abs_lt.1 (hτ.trans hδ)
      show _ = L _
      rw [hslope _ ⟨by nlinarith [Real.pi_gt_three], by nlinarith [Real.pi_gt_three]⟩,
        hcr.windingCurve_exp hGb a b (hτ.trans hδ), hG _ (hτ.trans hδ),
        show -(-(δ₀ * τ)) / δ₀ = τ by field_simp, hband τ (hτ.trans hδ), ← sub_eq_add_neg]
  · obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    obtain ⟨x, hx, m, hm, -⟩ := hperiod y 0
    rw [show Circle.exp y = Circle.exp (a₀ + x) from Circle.exp_eq_exp.2 ⟨m, hm⟩, hslope x hx]
    by_cases hxδ : |-x / δ₀| < δ
    · refine ⟨Circle.exp (-x / δ₀), ?_⟩
      show L _ = _
      rw [hcr.windingCurve_exp hGb a b (hxδ.trans hδ), hG _ (hxδ.trans hδ),
        hband _ (hxδ.trans hδ)]
      simp only [mul_div_cancel₀ _ hδ₀.ne', sub_neg_eq_add]
    · rw [hout _ (not_lt.1 hxδ)]
      obtain ⟨v, hv⟩ : T 0 (a₀ + x, (Circle.exp θ₀ : ℂ)) ∈ range fun u => L (c u) := by
        rw [hrange]
        exact ⟨a₀ + x, rfl⟩
      refine ⟨v, ?_⟩
      show L _ = _
      rw [hcr.windingCurve_eq hGb a b h hδ fun τ hτ hve => hxδ ?_]
      · exact hv
      subst hve
      simp only at hv
      rw [hcr.apply_exp τ (hτ.trans hδ), hG _ (hτ.trans hδ)] at hv
      obtain ⟨j, hj⟩ := T.exists_int_of_apply_eq hv
      obtain ⟨hτ1, hτ2⟩ := abs_lt.1 (hτ.trans hδ)
      have hπ := Real.pi_gt_three
      have hb : |δ₀ * τ| < 1 := by
        rw [abs_mul, abs_of_pos hδ₀]
        nlinarith [abs_nonneg τ, hτ.trans hδ]
      obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
      have hj0 : j = 0 := by
        have h1 : (-1 : ℝ) < j := by nlinarith [hx.1, hx.2]
        have h2 : (j : ℝ) < 1 := by nlinarith [hx.1, hx.2]
        have : (-1 : ℤ) < j := by exact_mod_cast h1
        have : j < 1 := by exact_mod_cast h2
        omega
      subst hj0
      rw [show x = -(δ₀ * τ) by push_cast at hj; linarith, neg_neg,
        mul_div_cancel_left₀ _ hδ₀.ne']
      exact hτ

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
