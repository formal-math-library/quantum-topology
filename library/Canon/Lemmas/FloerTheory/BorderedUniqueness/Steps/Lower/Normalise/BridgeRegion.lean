/-
The thin rectangle of a bridge lies in the region of the slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Normalise.Bridge

/-!
# The rectangle in the region

The two ends of a bridge are the band coordinates of the slid curve and of the circle, and a thin
rectangle along it lies in the region between the three curves, its interior off both of them.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.IsBridge.bridge_end`: the end at the circle.
* `FloerTheory.BorderedUniqueness.Lower.IsBridge.exists_rect_mem_region`: the rectangle.
-/

open Set Filter Complex
open scoped Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {a q F : ℝ → ℝ} {m r r₁ k κ c γ ζ : ℝ}

namespace IsBridge

variable (h : IsBridge a F m r r₁ k κ c γ ζ)
include h

/-- At the end the bridge is the level coordinates about the circle, turned round. -/
theorem bridge_end {x y : ℝ} (hx : |x| ≤ π / 2) (hy : y ≤ 1 / 3) :
    bridge F c m r κ k (x, 1 - y) = roundLevel m r κ (π - x, y) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  set ρ := √(r ^ 2 + κ * Real.arctan y)
  have hρ : ρ ^ 2 = r ^ 2 + κ * Real.arctan y :=
    Real.sq_sqrt (by linarith [(h.radius_sq y).1, sq_nonneg r])
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
  have hX : r ^ 2 + κ * Real.arctan y - (ρ * Real.sin x) ^ 2 = (ρ * Real.cos x) ^ 2 := by
    rw [← hρ]
    linear_combination (-ρ ^ 2) * Real.sin_sq_add_cos_sq x
  unfold bridge
  simp only [bridgeScale, blend_eq_one (show 2 / 3 ≤ 1 - y by linarith), sub_self, zero_mul,
    zero_add, one_mul, bridgeRadius, sub_sub_cancel]
  rw [bridgeX_of_ge _ (by linarith), sub_sub_cancel, hX,
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hcos)]
  apply Complex.ext <;>
    simp [roundLevel, Complex.exp_re, Complex.exp_im]
  ring

/-- At the start the bridge is on the slid curve. -/
theorem bridge_start {δ : ℝ} (hwidth : ∀ x y : ℝ, |x| ≤ δ →
      (bridgeScale k r κ y * Real.sin x) ^ 2 < ζ) {x : ℝ} (hx : |x| ≤ δ) :
    (bridge F c m r κ k (x, 0)).im ^ 2 = a (bridge F c m r κ k (x, 0)).re := by
  have hZ := height_mem hwidth (p := (x, (0 : ℝ))) hx
  simp only [bridge, Complex.equivRealProdCLM_symm_apply_re,
    Complex.equivRealProdCLM_symm_apply_im]
  rw [bridgeX_of_le _ (by norm_num), mul_zero, add_zero,
    h.apply_inv _ ⟨by linarith [hZ.1, h.height_pos], hZ.2⟩]
  ring

/-- **A thin rectangle along the bridge is in the region**, its interior off the two curves. -/
theorem exists_rect_mem_region {O C : Set ℂ} (hP : IsSlidePlane a q m r r₁ O C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (∀ x y : ℝ, |x| ≤ δ → (bridgeScale k r κ y * Real.sin x) ^ 2 < ζ) ∧
      ∀ x y : ℝ, |x| ≤ δ → y ∈ Icc 0 1 → bridge F c m r κ k (x, y) ∈ C ∧
        (0 < y → a (bridge F c m r κ k (x, y)).re < (bridge F c m r κ k (x, y)).im ^ 2) ∧
        (y < 1 → r ^ 2 - ((bridge F c m r κ k (x, y)).re - m) ^ 2 <
          (bridge F c m r κ k (x, y)).im ^ 2) := by
  have hr := h.radius_pos
  -- over the gap the new curve is above the other two
  obtain ⟨ν, hν, hνq⟩ : ∃ ν > 0, ν < γ ∧
      ∀ X ∈ Icc (r₁ - ν) r₁, 0 < q X ∧ a X < q X := by
    have h0 : ∀ᶠ X in 𝓝 r₁, 0 < q X ∧ a X < q X := by
      refine ((hP.contDiff_new.continuous.continuousAt.eventually
        (eventually_gt_nhds (hP.new_pos r₁ ⟨le_rfl, by linarith [hP.lt]⟩)))).and
        (hP.contDiff_left.continuous.continuousAt.eventually_lt
          hP.contDiff_new.continuous.continuousAt ?_)
      rw [hP.left_root]
      exact hP.new_pos r₁ ⟨le_rfl, by linarith [hP.lt]⟩
    obtain ⟨ν, hν, hνq⟩ := Metric.mem_nhds_iff.1 h0
    have hmin : 0 < min (ν / 2) (γ / 2) := lt_min (by linarith) (by linarith [h.window_pos])
    exact ⟨min (ν / 2) (γ / 2), hmin, (min_le_right _ _).trans_lt (by linarith [h.window_pos]),
      fun X hX => hνq (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hX.1, hX.2, min_le_left (ν / 2) (γ / 2)])⟩
  obtain ⟨hνγ, hνq⟩ := hνq
  -- a lower bound for the new curve there
  obtain ⟨μ, hμ, hμq⟩ : ∃ μ > 0, ∀ X ∈ Icc (r₁ - ν) (m - r / 2), μ ≤ q X := by
    obtain ⟨X₀, hX₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.2 (by linarith [hP.lt] : r₁ - ν ≤ m - r / 2))
      hP.contDiff_new.continuous.continuousOn
    refine ⟨q X₀, ?_, fun X hX => hmin hX⟩
    rcases le_or_gt X₀ r₁ with hc | hc
    · exact (hνq X₀ ⟨hX₀.1, hc⟩).1
    · exact hP.new_pos X₀ ⟨hc.le, by linarith [hX₀.2]⟩
  have hnear : Ioo (-ζ) ζ ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [h.height_pos]) h.height_pos
  obtain ⟨ζ', hζ', hFν⟩ : ∃ ζ' > 0, ∀ Z ∈ Ico (0 : ℝ) ζ', r₁ - ν < F Z := by
    have h0 : ∀ᶠ Z in 𝓝 (0 : ℝ), r₁ - ν < F Z :=
      (h.contDiffOn_inv.continuousOn.continuousAt hnear).eventually
        (eventually_gt_nhds (by rw [h.inv_zero]; linarith))
    obtain ⟨ζ', hζ', hs⟩ := Metric.mem_nhds_iff.1 h0
    exact ⟨ζ', hζ', fun Z hZ => hs (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hZ.1]
      exact hZ.2)⟩
  obtain ⟨δ₀, hδ₀, hδ₁, hwidth⟩ := h.exists_width
  set K := max k (r + c)
  have hK : 0 < K := lt_of_lt_of_le h.speed_pos (le_max_left _ _)
  set Z₁ := min (min ζ' μ) (r ^ 2 / 4)
  have hZ₁ : 0 < Z₁ := lt_min (lt_min hζ' hμ) (by positivity)
  refine ⟨min δ₀ (√Z₁ / (2 * K)), lt_min hδ₀ (div_pos (Real.sqrt_pos.2 hZ₁) (by positivity)),
    (min_le_left _ _).trans_lt hδ₁, fun x y hx => hwidth x y (hx.trans (min_le_left _ _)),
    fun x y hx hy => ?_⟩
  set Z := (bridgeScale k r κ y * Real.sin x) ^ 2
  have hZ : Z ∈ Ico 0 ζ := ⟨sq_nonneg _, hwidth x y (hx.trans (min_le_left _ _))⟩
  have hZ' : Z ∈ Ioo (-ζ) ζ := ⟨by linarith [hZ.1, h.height_pos], hZ.2⟩
  have hZ1 : Z < Z₁ := by
    have h1 : |bridgeScale k r κ y * Real.sin x| ≤ √Z₁ / 2 := by
      rw [abs_mul, abs_of_pos (h.bridgeScale_pos y)]
      calc bridgeScale k r κ y * |Real.sin x| ≤ K * (√Z₁ / (2 * K)) :=
            mul_le_mul (h.bridgeScale_mem y).2 (Real.abs_sin_le_abs.trans
              (hx.trans (min_le_right _ _))) (abs_nonneg _) hK.le
        _ = √Z₁ / 2 := by field_simp
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, div_pow, Real.sq_sqrt hZ₁.le] at h2
    linarith
  have hZμ : Z < μ := hZ1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hZν : r₁ - ν < F Z :=
    hFν Z ⟨hZ.1, hZ1.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hZr : Z < r ^ 2 / 4 := hZ1.trans_le (min_le_right _ _)
  set X := bridgeX F c m r κ (Z, y)
  have hre : (bridge F c m r κ k (x, y)).re = X := by simp [bridge, X, Z]
  have him : (bridge F c m r κ k (x, y)).im ^ 2 = Z := by simp [bridge, Z]
  rw [hre, him]
  have hmono := h.strictMono_bridgeX hZ
  have hX0 : bridgeX F c m r κ (Z, 0) = F Z := by rw [bridgeX_of_le _ (by norm_num)]; ring
  have hX1 : bridgeX F c m r κ (Z, 1) = m - √(r ^ 2 - Z) := by
    rw [bridgeX_of_ge _ (by norm_num)]
    simp
  have hlo : F Z ≤ X := hX0 ▸ hmono.monotone hy.1
  have hhi : X ≤ m - √(r ^ 2 - Z) := hX1 ▸ hmono.monotone hy.2
  have hroot : r / 2 ≤ √(r ^ 2 - Z) :=
    (Real.le_sqrt (by linarith) (by nlinarith)).2 (by nlinarith)
  -- above the slid curve
  have hA : a X ≤ Z ∧ (0 < y → a X < Z) := by
    rcases le_or_gt X r₁ with hc | hc
    · have hW : X ∈ Ioo (r₁ - γ) (r₁ + γ) :=
        ⟨by linarith [(h.inv_mem Z hZ').1], by linarith [h.window_pos]⟩
      refine ⟨?_, fun hy0 => ?_⟩
      · have := h.strictAntiOn.antitoneOn (h.inv_mem Z hZ') hW hlo
        rwa [h.apply_inv Z hZ'] at this
      · have := h.strictAntiOn (h.inv_mem Z hZ') hW (hX0 ▸ hmono hy0)
        rwa [h.apply_inv Z hZ'] at this
    · have := hP.left_neg X hc
      exact ⟨by linarith [hZ.1], fun _ => by linarith [hZ.1]⟩
  -- above the circle
  have hB : r ^ 2 - (X - m) ^ 2 ≤ Z ∧ (y < 1 → r ^ 2 - (X - m) ^ 2 < Z) := by
    have hsq : √(r ^ 2 - Z) ^ 2 = r ^ 2 - Z := Real.sq_sqrt (by linarith [sq_nonneg r])
    refine ⟨?_, fun hy1 => ?_⟩
    · nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg (r ^ 2 - Z))
        (show √(r ^ 2 - Z) ≤ m - X by linarith) 2]
    · have hlt : X < m - √(r ^ 2 - Z) := hX1 ▸ hmono hy1
      nlinarith [pow_lt_pow_left₀ (show √(r ^ 2 - Z) < m - X by linarith)
        (Real.sqrt_nonneg (r ^ 2 - Z)) two_ne_zero]
  have hq : Z ≤ q X := (hZμ.le).trans (hμq X ⟨by linarith, by linarith⟩)
  refine ⟨?_, hA.2, hB.2⟩
  rcases hP.mem_region (bridge F c m r κ k (x, y)) (by rw [hre, him]; exact hA.1)
    (by rw [hre, him]; exact hB.1) (by rw [hre, him]; exact hq) with hC | hC
  · exact hC
  rw [hre] at hC
  rcases le_or_gt X r₁ with hc | hc
  · exact absurd hC (hνq X ⟨by linarith, hc⟩).2.ne'
  · exact absurd hC (by linarith [hP.left_neg X hc, hZ.1, hZμ] : ¬q X = a X)

end IsBridge

end FloerTheory.BorderedUniqueness.Lower

end
