/-
The smoothed middle corner in the coordinates of a box.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Middle.Weights
import Mathlib.Analysis.Complex.Basic

/-!
# The middle corner in a box

In a box with `X = ‖x‖²` and `Y = ‖y‖²` the level is `a + Y - X`, the upper cut is
`Y / e - e X - a`, the side is `B X Y - A` and the correction is `μ (X + Y) - m`.  Off the centre
the corner made of them increases along some vector `(α x, β y)`.

## Main definitions and results

* `HandleCalculus.Trisect.boxLevel`, `boxUpper`, `boxBump`: the functions in a box.
* `HandleCalculus.Trisect.exists_pos_rate_box`: the vector.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace HandleCalculus.Trisect

/-- The level in a box. -/
def boxLevel (a : ℝ) (z : ℂ × ℂ) : ℝ := ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2 + a

/-- The upper cut in a box. -/
def boxUpper (a e : ℝ) (z : ℂ × ℂ) : ℝ := ‖z.2‖ ^ 2 / e - e * ‖z.1‖ ^ 2 - a

/-- The correction in a box. -/
def boxBump (m μ : ℝ) (z : ℂ × ℂ) : ℝ := μ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) - m

/-- The side in a box. -/
def boxTube (A B : ℝ) (z : ℂ × ℂ) : ℝ := B * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2) - A

variable {a e δ A B m μ η ε ε' α β : ℝ} {z : ℂ × ℂ}

/-- The squared norm along a ray. -/
theorem hasDerivAt_norm_sq_ray (α : ℝ) (x : ℂ) :
    HasDerivAt (fun t : ℝ => ‖(1 + α * t) • x‖ ^ 2) (2 * α * ‖x‖ ^ 2) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul α).const_add 1).pow 2 |>.mul_const (‖x‖ ^ 2)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by simp)
  show ‖(1 + α * t) • x‖ ^ 2 = (1 + α * t) ^ 2 * ‖x‖ ^ 2
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Off the centre the corner increases along some vector `(α x, β y)`: near a point with `X = 0`
the rounded minimum is the upper cut. -/
theorem exists_pos_rate_box {F c : ℂ × ℂ → ℝ} (he : 0 < e) (he2 : e ≤ 1 / 2) (hδ : 0 < δ)
    (hB : 0 < B) (hμ : 0 < μ) (hη : 0 < η) (hε : 0 < ε) (hε' : 0 < ε')
    (hm : m + 5 * ε + 2 * ε' ≤ a) (hz : z ≠ 0)
    (hF : ∀ᶠ w in 𝓝 z, F w =
      softMax ε' (softMax ε (-boxLevel a w) (c w)) (boxBump m μ w))
    (hc : (∀ᶠ w in 𝓝 z, c w = boxUpper a e w) ∨ (z.1 ≠ 0 ∧ ∀ᶠ w in 𝓝 z,
      c w = roundMin η (boxLevel a w + 2 * δ * boxTube A B w) (boxUpper a e w))) :
    ∃ (α β d : ℝ), 0 < d ∧
      HasDerivAt (fun t : ℝ => F ((1 + α * t) • z.1, (1 + β * t) • z.2)) d 0 := by
  set X := ‖z.1‖ ^ 2
  set Y := ‖z.2‖ ^ 2
  obtain ⟨α, β, hαβ⟩ : ∃ α β, (Y = 0 ∧ α = 1 ∧ β = 0) ∨ (X = 0 ∧ Y ≠ 0 ∧ α = 0 ∧ β = 1) ∨
      (0 < X ∧ 0 < Y ∧ α = (1 + min 1 (δ * B * (X + Y))) * Y ∧ β = X) := by
    rcases eq_or_ne Y 0 with hY | hY
    · exact ⟨1, 0, Or.inl ⟨hY, rfl, rfl⟩⟩
    rcases eq_or_ne X 0 with hX | hX
    · exact ⟨0, 1, Or.inr (Or.inl ⟨hX, hY, rfl, rfl⟩)⟩
    exact ⟨_, _, Or.inr (Or.inr ⟨lt_of_le_of_ne (sq_nonneg _) (Ne.symm hX),
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hY), rfl, rfl⟩)⟩
  refine ⟨α, β, ?_⟩
  set γ : ℝ → ℂ × ℂ := fun t => ((1 + α * t) • z.1, (1 + β * t) • z.2)
  have hγ : Tendsto γ (𝓝 0) (𝓝 z) :=
    ((by fun_prop : Continuous γ)).tendsto' _ _ (by simp [γ])
  have hX' : HasDerivAt (fun t => ‖(γ t).1‖ ^ 2) (2 * α * X) 0 := hasDerivAt_norm_sq_ray α z.1
  have hY' : HasDerivAt (fun t => ‖(γ t).2‖ ^ 2) (2 * β * Y) 0 := hasDerivAt_norm_sq_ray β z.2
  have hγ0 : γ 0 = z := by simp [γ]
  have hh : HasDerivAt (fun t => boxLevel a (γ t)) (2 * β * Y - 2 * α * X) 0 :=
    (hY'.sub hX').add_const a
  have hv : HasDerivAt (fun t => boxUpper a e (γ t))
      (2 * β * Y / e - e * (2 * α * X)) 0 :=
    ((hY'.div_const e).sub (hX'.const_mul e)).sub_const a
  have hQ : HasDerivAt (fun t => boxBump m μ (γ t)) (μ * (2 * α * X + 2 * β * Y)) 0 :=
    ((hX'.add hY').const_mul μ).sub_const m
  have hT : HasDerivAt (fun t => boxTube A B (γ t)) (B * (2 * (α + β) * (X * Y))) 0 := by
    refine (((hX'.fun_mul hY').const_mul B).sub_const A).congr_deriv ?_
    simp only [γ, mul_zero, add_zero, one_smul, X, Y]
    ring
  have hu : HasDerivAt (fun t => boxLevel a (γ t) + 2 * δ * boxTube A B (γ t))
      (2 * β * Y - 2 * α * X + 2 * δ * (B * (2 * (α + β) * (X * Y)))) 0 :=
    hh.add (hT.const_mul (2 * δ))
  -- the rate of the rounded minimum and its value when `Y = 0`
  obtain ⟨dc, hdc, hcX, hcXY, hcY⟩ : ∃ dc, HasDerivAt (fun t => c (γ t)) dc 0 ∧
      (X = 0 → 0 < Y → 0 < dc) ∧ (0 < X → 0 < Y → 0 < dc) ∧ (Y = 0 → c z ≤ -a) := by
    have hv0 : Y = 0 → boxUpper a e z ≤ -a := fun h0 => by
      show Y / e - e * X - a ≤ -a
      rw [h0, zero_div]
      linarith [mul_nonneg he.le (show 0 ≤ X from sq_nonneg _)]
    have hinv : 2 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have hvp : 0 < X → 0 < Y → 0 < 2 * β * Y / e - e * (2 * α * X) := fun hX hY => by
      rcases hαβ with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, rfl, rfl⟩
      · exact absurd h0 hY.ne'
      · exact absurd h0 hX.ne'
      have h1 := min_le_left (1 : ℝ) (δ * B * (X + Y))
      have h2 : 0 < 1 / e - e * (1 + min 1 (δ * B * (X + Y))) := by
        nlinarith [mul_le_mul he2 h1 (le_min zero_le_one (by positivity))
            (by norm_num : (0:ℝ) ≤ 1/2)]
      calc (0 : ℝ) < 2 * X * Y * (1 / e - e * (1 + min 1 (δ * B * (X + Y)))) := by positivity
        _ = _ := by field_simp
    have hvX : X = 0 → 0 < Y → 0 < 2 * β * Y / e - e * (2 * α * X) := fun h0 hY => by
      rcases hαβ with ⟨h1, -⟩ | ⟨-, -, rfl, rfl⟩ | ⟨h1, -⟩
      · exact absurd h1 hY.ne'
      · rw [h0]; simp; positivity
      · exact absurd h0 h1.ne'
    rcases hc with hc | ⟨hx, hc⟩
    · exact ⟨_, hv.congr_of_eventuallyEq (hγ.eventually hc), hvX, hvp,
        fun h0 => hc.self_of_nhds.trans_le (hv0 h0)⟩
    · obtain ⟨p, hp, -, hd⟩ := exists_hasDerivAt_roundMin hη hu hv
      refine ⟨_, hd.congr_of_eventuallyEq (hγ.eventually hc), fun h0 _ => ?_, fun hX hY => ?_,
        fun h0 => hc.self_of_nhds.trans_le ((roundMin_le_right hη).trans (hv0 h0))⟩
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h0) (norm_ne_zero_iff.2 hx)
      · refine convexComb_pos hp (fun _ => ?_) fun _ => hvp hX hY
        rcases hαβ with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, -, rfl, rfl⟩
        · exact absurd h0 hY.ne'
        · exact absurd h0 hX.ne'
        have h1 := min_le_right (1 : ℝ) (δ * B * (X + Y))
        have h2 : 0 ≤ min 1 (δ * B * (X + Y)) := le_min zero_le_one (by positivity)
        have h3 : 0 < δ * B * (X + Y) := by positivity
        calc (0 : ℝ) < 2 * (X * Y) * (2 * δ * B * ((1 + min 1 (δ * B * (X + Y))) * Y + X) -
              min 1 (δ * B * (X + Y))) := by
              have : 0 ≤ δ * B * (min 1 (δ * B * (X + Y)) * Y) := by positivity
              exact mul_pos (by positivity) (by linarith)
          _ = _ := by ring
  obtain ⟨p, hp, hp0, hp1, hH⟩ := exists_hasDerivAt_softMax hε hh.neg hdc
  obtain ⟨r, hr, hr0, -, hd⟩ := exists_hasDerivAt_softMax hε' hH hQ
  refine ⟨_, convexComb_pos hr (fun hr' => ?_) (fun _ => ?_),
    hd.congr_of_eventuallyEq (hγ.eventually hF)⟩
  · simp only [Pi.neg_apply] at hp0 hp1 hr0
    -- the corner has positive rate unless it is well below the correction
    have hbump : -m ≤ boxBump m μ (γ 0) := by
      rw [hγ0]
      show -m ≤ μ * (X + Y) - m
      linarith [mul_nonneg hμ.le (add_nonneg (sq_nonneg ‖z.1‖) (sq_nonneg ‖z.2‖))]
    have hH' : -a + 5 * ε < softMax ε (-boxLevel a (γ 0)) (c (γ 0)) := by
      by_contra! hle
      exact hr' (hr0 (by linarith))
    have hle := hH'.trans_le (softMax_le hε (-boxLevel a (γ 0)) (c (γ 0)))
    refine convexComb_pos hp (fun hp' => ?_) fun hp' => ?_
    · rcases hαβ with ⟨hY, rfl, rfl⟩ | ⟨hX, hY, rfl, rfl⟩ | ⟨hX, hY, rfl, rfl⟩
      · have hX : 0 < X := lt_of_le_of_ne (sq_nonneg _) fun h0 => hz <| Prod.ext
          (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0.symm))
          (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hY))
        rw [hY]; simp; exact hX
      · exfalso
        have hl : -boxLevel a (γ 0) ≤ -a := by
          rw [hγ0]
          show -(Y - X + a) ≤ -a
          linarith [show 0 ≤ Y from sq_nonneg _]
        refine hp' (hp0 ?_)
        rcases le_total (c (γ 0)) (-boxLevel a (γ 0)) with h | h
        · rw [max_eq_left h] at hle; linarith
        · rw [max_eq_right h] at hle
          show -boxLevel a (γ 0) + 2 * ε ≤ c (γ 0)
          linarith
      · have : 0 < min 1 (δ * B * (X + Y)) := lt_min one_pos (by positivity)
        calc (0 : ℝ) < 2 * X * Y * min 1 (δ * B * (X + Y)) := by positivity
          _ = _ := by ring
    · rcases hαβ with ⟨hY, rfl, rfl⟩ | ⟨hX, hY, rfl, rfl⟩ | ⟨hX, hY, -, -⟩
      · exfalso
        have hl : c (γ 0) ≤ -a := by rw [hγ0]; exact hcY hY
        refine hp' (hp1 ?_)
        rcases le_total (-boxLevel a (γ 0)) (c (γ 0)) with h | h
        · rw [max_eq_right h] at hle; linarith
        · rw [max_eq_left h] at hle
          show c (γ 0) + 2 * ε ≤ -boxLevel a (γ 0)
          linarith
      · exact hcX hX (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hY))
      · exact hcXY hX hY
  · rcases hαβ with ⟨hY, rfl, rfl⟩ | ⟨hX, hY, rfl, rfl⟩ | ⟨hX, hY, rfl, rfl⟩
    · have hX : X ≠ 0 := fun h0 => hz <| Prod.ext
        (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))
        (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hY))
      have : 0 < X := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hX)
      rw [hY]; simp; exact mul_pos hμ (by linarith)
    · have : 0 < Y := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hY)
      rw [hX]; simp; exact mul_pos hμ (by linarith)
    · have : 0 ≤ min 1 (δ * B * (X + Y)) := le_min zero_le_one (by positivity)
      positivity

end HandleCalculus.Trisect

end
