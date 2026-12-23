/-
Radial pushes of compact subsets of a convex body towards its boundary.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Radial pushes towards the boundary of a convex body

Let `Q` be a compact convex neighbourhood of the origin in a finite-dimensional inner product
space and let `N` be an open neighbourhood of its frontier.  A compact set lying in the part
`gauge Q ≥ c` of `Q` is carried into `N` by a family of diffeomorphisms which is supported in the
part `b < gauge Q` of the interior, for any `b < c`.

The gauge is only continuous, so the push is radial for a smooth positively homogeneous function
which approximates it.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

/-- A smooth strictly increasing function of the line which is the identity outside `[x₀, x₂]`
and is at least `a` on `[x₁, ∞)`. -/
theorem exists_pushProfile {x₀ x₁ a x₂ : ℝ} (h₀₁ : x₀ < x₁) (h₁a : x₁ < a) (ha : a < x₂)
    (hx₂ : x₂ ≤ 1) (hx₀ : 0 ≤ x₀) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ x, 0 < deriv μ x) ∧ (∀ x ≤ x₀, μ x = x) ∧
      (∀ x, x₂ ≤ x → μ x = x) ∧ ∀ x, x₁ ≤ x → a ≤ μ x := by
  let r : ℝ := (a + x₂) / 2
  let ε : ℝ := (r - a) / 2
  have har : a < r := by simp only [r]; linarith
  have hr2 : r < x₂ := by simp only [r]; linarith
  have hε : 0 < ε := by simp only [ε]; linarith
  have hεlt : ε < 1 := by simp only [ε, r]; linarith
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let w : ℝ → ℝ := fun x => σ ((x - x₀) / (x₁ - x₀))
  let v : ℝ → ℝ := fun x => σ ((x - r) / (x₂ - r))
  have hw : ContDiff ℝ ∞ w := hσs.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hv : ContDiff ℝ ∞ v := hσs.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hw0 : ∀ x ≤ x₀, w x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hw1 : ∀ x, x₁ ≤ x → w x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hv0 : ∀ x ≤ r, v x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hv1 : ∀ x, x₂ ≤ x → v x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))
  have hwr : ∀ x, w x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hvr : ∀ x, v x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hwm : Monotone w := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hvm : Monotone v := fun x y hxy => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))
  let m : ℝ → ℝ := fun x => x + w x * (a + ε * x - x)
  let μ : ℝ → ℝ := fun x => m x + v x * (x - m x)
  have hmc : ContDiff ℝ ∞ m :=
    contDiff_id.add (hw.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_id))
  have hμc : ContDiff ℝ ∞ μ := hmc.add (hv.mul (contDiff_id.sub hmc))
  have hmd : ∀ x, HasDerivAt m (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1))) x := fun x =>
    (hasDerivAt_id x).add ((hwd x).hasDerivAt.mul
      ((((hasDerivAt_id x).const_mul ε).const_add a).sub (hasDerivAt_id x)))
  have hmpos : ∀ x, 0 < 1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)) := fun x => by
    have h1 : 0 ≤ deriv w x * (a + ε * x - x) := by
      rcases lt_or_ge x₁ x with hx | hx
      · have : deriv w x = 0 := by
          have heq : w =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [Ioi_mem_nhds hx] with y hy
            exact hw1 y (le_of_lt hy)
          rw [heq.deriv_eq, deriv_const]
        simp [this]
      · rcases lt_or_ge x x₀ with hx' | hx'
        · have : deriv w x = 0 := by
            have heq : w =ᶠ[𝓝 x] fun _ => 0 := by
              filter_upwards [Iio_mem_nhds hx'] with y hy
              exact hw0 y (le_of_lt hy)
            rw [heq.deriv_eq, deriv_const]
          simp [this]
        · exact mul_nonneg hwm.deriv_nonneg (by nlinarith [mul_nonneg hε.le (hx₀.trans hx')])
    nlinarith [hwr x |>.1, hwr x |>.2, mul_le_mul_of_nonneg_right (hwr x).2 (sub_nonneg.2 hεlt.le)]
  have hμd : ∀ x, HasDerivAt μ
      (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)) + (deriv v x * (x - m x) +
        v x * (1 - (1 + (deriv w x * (a + ε * x - x) + w x * (ε * 1 - 1)))))) x := fun x =>
    (hmd x).add ((hvd x).hasDerivAt.mul ((hasDerivAt_id x).sub (hmd x)))
  refine ⟨μ, hμc, fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(hμd x).deriv]
    have h1 : 0 ≤ deriv v x * (x - m x) := by
      rcases lt_or_ge x r with hx | hx
      · have : deriv v x = 0 := by
          have heq : v =ᶠ[𝓝 x] fun _ => 0 := by
            filter_upwards [Iio_mem_nhds hx] with y hy
            exact hv0 y (le_of_lt hy)
          rw [heq.deriv_eq, deriv_const]
        simp [this]
      · rcases lt_or_ge x₂ x with hx' | hx'
        · have : deriv v x = 0 := by
            have heq : v =ᶠ[𝓝 x] fun _ => 1 := by
              filter_upwards [Ioi_mem_nhds hx'] with y hy
              exact hv1 y (le_of_lt hy)
            rw [heq.deriv_eq, deriv_const]
          simp [this]
        · refine mul_nonneg hvm.deriv_nonneg ?_
          simp only [m, hw1 x (by linarith)]
          have : ε * x ≤ ε := mul_le_of_le_one_right hε.le (hx'.trans hx₂)
          simp only [ε] at this ⊢
          linarith
    have h2 := hmpos x
    obtain ⟨h3, h4⟩ := hvr x
    nlinarith [mul_nonneg (sub_nonneg.2 h4) h2.le]
  · simp [μ, m, hw0 x hx, hv0 x (by linarith)]
  · simp [μ, m, hv1 x hx]
  · have hm : a ≤ m x := by
      simp only [m, hw1 x hx]
      nlinarith [mul_nonneg hε.le ((hx₀.trans h₀₁.le).trans hx)]
    rcases le_total x r with hx' | hx'
    · simpa [μ, hv0 x hx'] using hm
    · simp only [μ]
      nlinarith [(hvr x).1, (hvr x).2, mul_le_mul_of_nonneg_left (har.le.trans hx') (hvr x).1,
        mul_le_mul_of_nonneg_left hm (sub_nonneg.2 (hvr x).2)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial map with profile `ρ` along the function `p`: the value of `p` at the image of `y`
is `ρ (p y)` if `p` is positively homogeneous. -/
def radialAlong (p : E → ℝ) (ρ : ℝ → ℝ) (y : E) : E :=
  (1 + (ρ (p y) - p y) / p y) • y

section

variable {p : E → ℝ} (hp0 : ∀ y, 0 ≤ p y) (hpeq : ∀ y, p y = 0 → y = 0)
  (hpsmul : ∀ s : ℝ, 0 ≤ s → ∀ y, p (s • y) = s * p y)

include hp0 hpeq hpsmul in
/-- The value of the homogeneous function at the image of a radial map. -/
theorem apply_radialAlong {ρ : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hρ : ∀ x, 0 < x → 0 < ρ x) (y : E) :
    p (radialAlong p ρ y) = ρ (p y) := by
  rcases eq_or_ne (p y) 0 with h | h
  · have h' : p (0 : E) = 0 := hpeq y h ▸ h
    rw [hpeq y h, radialAlong, smul_zero, h', hρ0]
  · have hpos : 0 < p y := lt_of_le_of_ne (hp0 y) (Ne.symm h)
    rw [radialAlong, hpsmul _ (by field_simp; linarith [hρ _ hpos])]
    field_simp
    ring

include hp0 hpeq hpsmul in
/-- Radial maps along the same function compose by composing their profiles. -/
theorem radialAlong_radialAlong {ρ ν : ℝ → ℝ} (hρ0 : ρ 0 = 0) (hρ : ∀ x, 0 < x → 0 < ρ x)
    (hνρ : ∀ x, ν (ρ x) = x) (y : E) : radialAlong p ν (radialAlong p ρ y) = y := by
  rcases eq_or_ne (p y) 0 with h | h
  · simp [hpeq y h, radialAlong]
  · have hpos : 0 < p y := lt_of_le_of_ne (hp0 y) (Ne.symm h)
    have hρy : ρ (p y) ≠ 0 := (hρ _ hpos).ne'
    rw [radialAlong, apply_radialAlong hp0 hpeq hpsmul hρ0 hρ, hνρ, radialAlong, smul_smul]
    convert one_smul ℝ y using 2
    field_simp
    ring

end

end FurtherProofs.RationalSurgery.Manifold
