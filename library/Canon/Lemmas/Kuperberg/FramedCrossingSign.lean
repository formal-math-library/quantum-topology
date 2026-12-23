/-
The sign of a crossing of a framed Heegaard diagram is read from its rotation number.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The sign of a crossing of a framed Heegaard diagram

In a framed Heegaard diagram the integer `n = 2 (θ_l - θ_u) - 1/2` of a crossing is odd when the
tangent of the lower circle, the tangent of the upper circle and a vector pointing to the upper
handlebody form a positive frame, and even otherwise: the parity of `n` is the sign of the
crossing.

## Main results

* `Kuperberg.exists_smul_eq_of_hasDerivAt`: a curve which runs along a second curve has a
  velocity proportional to that of the second curve.
* `Kuperberg.isHeegaardCode_of_isFramedHeegaardCode`: the lists of a framed Heegaard diagram form
  a code of the diagram in which a crossing has the sign `-1` when its integer `n` is even and
  the sign `1` when it is odd.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

/-- Let `f` be a curve with velocity `w` at `0` which runs along the curve `g`: near `0`,
`f x = g (σ + T x)` for a function `T` which is continuous at `0`, vanishes there and nowhere
else near `0`. If `g` has a velocity `V ≠ 0` at `σ` and `κ x (T x) ≥ 0` near `0`, then
`w = c • V` for a number `c` with `κ c ≥ 0`. -/
theorem exists_smul_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {w V : E} {σ κ : ℝ} {T : ℝ → ℝ} (hf : HasDerivAt f w 0)
    (hg : HasDerivAt g V σ) (hV : V ≠ 0) (hT : ContinuousAt T 0) (hT0 : T 0 = 0)
    (hTne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), T x ≠ 0) (hfg : ∀ᶠ x in 𝓝 (0 : ℝ), f x = g (σ + T x))
    (hs : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ κ * x * T x) : ∃ c : ℝ, 0 ≤ κ * c ∧ w = c • V := by
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ V (norm_ne_zero_iff.2 hV)
  have hℓV : ℓ V ≠ 0 := by
    rw [hℓ]
    exact_mod_cast norm_ne_zero_iff.2 hV
  -- the slope of `g` along `T`
  have hTt : Tendsto T (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hTne⟩
    have := hT.tendsto
    rw [hT0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun x => (T x)⁻¹ • (g (σ + T x) - g σ)) (𝓝[≠] (0 : ℝ)) (𝓝 V) :=
    (hasDerivAt_iff_tendsto_slope_zero.1 hg).comp hTt
  have hslopef : Tendsto (fun x : ℝ => x⁻¹ • (f x - f 0)) (𝓝[≠] (0 : ℝ)) (𝓝 w) := by
    have := hasDerivAt_iff_tendsto_slope_zero.1 hf
    simpa using this
  have hf0 : f 0 = g σ := by
    have := hfg.self_of_nhds
    simpa [hT0] using this
  -- the quotient `T x / x`
  have hq : ∀ᶠ x in 𝓝[≠] (0 : ℝ),
      x⁻¹ • (f x - f 0) = (T x / x) • ((T x)⁻¹ • (g (σ + T x) - g σ)) := by
    filter_upwards [nhdsWithin_le_nhds hfg, hTne] with x hx hTx
    rw [hx, hf0, smul_smul]
    congr 1
    field_simp
  have hlim : Tendsto (fun x => (T x / x) • ((T x)⁻¹ • (g (σ + T x) - g σ))) (𝓝[≠] (0 : ℝ))
      (𝓝 w) := hslopef.congr' hq
  have hℓlim : Tendsto (fun x => T x / x * ℓ ((T x)⁻¹ • (g (σ + T x) - g σ))) (𝓝[≠] (0 : ℝ))
      (𝓝 (ℓ w)) := by
    have := (ℓ.continuous.tendsto w).comp hlim
    refine this.congr fun x => ?_
    simp
  have hℓslope : Tendsto (fun x => ℓ ((T x)⁻¹ • (g (σ + T x) - g σ))) (𝓝[≠] (0 : ℝ))
      (𝓝 (ℓ V)) := (ℓ.continuous.tendsto V).comp hslope
  have hquot : Tendsto (fun x => T x / x) (𝓝[≠] (0 : ℝ)) (𝓝 (ℓ w / ℓ V)) := by
    have := hℓlim.div hℓslope hℓV
    refine this.congr' ?_
    filter_upwards [hℓslope.eventually_ne hℓV] with x hx
    simp only [Pi.div_apply]
    rw [mul_div_assoc, div_self hx, mul_one]
  refine ⟨ℓ w / ℓ V, ?_, ?_⟩
  · have hκ : Tendsto (fun x => κ * (T x / x)) (𝓝[≠] (0 : ℝ)) (𝓝 (κ * (ℓ w / ℓ V))) :=
      hquot.const_mul κ
    refine ge_of_tendsto hκ ?_
    filter_upwards [nhdsWithin_le_nhds hs, self_mem_nhdsWithin] with x hx hx0
    have hx0' : x ≠ 0 := hx0
    have : κ * (T x / x) = κ * x * T x / x ^ 2 := by
      field_simp
    rw [this]
    exact div_nonneg hx (sq_nonneg x)
  · exact tendsto_nhds_unique hlim (hquot.smul hslope)

/-- A plane vector with the angle `a` is a positive multiple of `(cos 2πa, sin 2πa)`. -/
theorem IsAngle.exists_pos_mul {x y a : ℝ} (h : IsAngle x y a) :
    ∃ ρ : ℝ, 0 < ρ ∧ x = ρ * Real.cos (2 * π * a) ∧ y = ρ * Real.sin (2 * π * a) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨_, h2, ?_, ?_⟩
  · linear_combination (-x) * Real.sin_sq_add_cos_sq (2 * π * a) +
      Real.sin (2 * π * a) * h1
  · linear_combination (-y) * Real.sin_sq_add_cos_sq (2 * π * a) -
      Real.cos (2 * π * a) * h1

/-- The sign of a crossing from the rotations of its two circles, in coordinates. Let `l` and
`u` be the velocities of the lower and of the upper circle and `N` the normal of the surface,
and let `r₁ l`, `r₂ u`, `w` have positive determinant, where `r₁ ≥ 0`, `ε r₂ ≥ 0` and `w` does
not point to the lower side. If the two velocities have the angles `ϑl` and `ϑu` against the
projection of the first coordinate direction and `n = 2 (ϑl - ϑu) - 1/2` is an integer, then
`ε = -1` when `n` is even and `ε = 1` when `n` is odd. -/
theorem sign_eq_of_isAngle {l₀ l₁ l₂ u₀ u₁ u₂ w₀ w₁ w₂ N₀ N₁ N₂ r₁ r₂ ϑl ϑu : ℝ} {ε : ℤˣ}
    {n : ℤ}
    (hdet : 0 < r₁ * r₂ * (l₀ * u₁ * w₂ - l₀ * w₁ * u₂ - u₀ * l₁ * w₂ + u₀ * w₁ * l₂ +
      w₀ * l₁ * u₂ - w₀ * u₁ * l₂))
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ ((ε : ℤ) : ℝ) * r₂)
    (hl : l₀ * N₀ + l₁ * N₁ + l₂ * N₂ = 0) (hu : u₀ * N₀ + u₁ * N₁ + u₂ * N₂ = 0)
    (hw : 0 ≤ w₀ * N₀ + w₁ * N₁ + w₂ * N₂) (hN : 0 < N₁ ^ 2 + N₂ ^ 2)
    (hal : IsAngle (l₀ * Real.sqrt (N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2)) (l₁ * N₂ - l₂ * N₁) ϑl)
    (hau : IsAngle (u₀ * Real.sqrt (N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2)) (u₁ * N₂ - u₂ * N₁) ϑu)
    (hn : (n : ℝ) = 2 * (ϑl - ϑu) - 1 / 2) : ε = if Even n then -1 else 1 := by
  set s := N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2 with hs
  have hs0 : 0 < s := by nlinarith [sq_nonneg N₀]
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  set D := l₀ * u₁ * w₂ - l₀ * w₁ * u₂ - u₀ * l₁ * w₂ + u₀ * w₁ * l₂ + w₀ * l₁ * u₂ -
    w₀ * u₁ * l₂ with hD
  set Dn := l₀ * u₁ * N₂ - l₀ * N₁ * u₂ - u₀ * l₁ * N₂ + u₀ * N₁ * l₂ + N₀ * l₁ * u₂ -
    N₀ * u₁ * l₂ with hDn
  set Bk := l₀ * (u₁ * N₂ - u₂ * N₁) - u₀ * (l₁ * N₂ - l₂ * N₁) with hBk
  -- the two determinant identities
  have id1 : D * s = Dn * (w₀ * N₀ + w₁ * N₁ + w₂ * N₂) := by
    linear_combination ((N₁ * u₂ - N₂ * u₁) * w₀ + (N₂ * u₀ - N₀ * u₂) * w₁ +
      (N₀ * u₁ - N₁ * u₀) * w₂) * hl - ((N₁ * l₂ - N₂ * l₁) * w₀ + (N₂ * l₀ - N₀ * l₂) * w₁ +
      (N₀ * l₁ - N₁ * l₀) * w₂) * hu
  have id2 : Bk * s = Dn * (N₁ ^ 2 + N₂ ^ 2) := by
    linear_combination (-N₀ * (N₁ * u₂ - N₂ * u₁)) * hl + (N₀ * (N₁ * l₂ - N₂ * l₁)) * hu
  -- the angles
  obtain ⟨ρl, hρl, hxl, hyl⟩ := hal.exists_pos_mul
  obtain ⟨ρu, hρu, hxu, hyu⟩ := hau.exists_pos_mul
  have hsin : Real.sin (2 * π * ϑu - 2 * π * ϑl) = -Real.cos (n * π) := by
    have : 2 * π * ϑu - 2 * π * ϑl = -(n * π + π / 2) := by
      rw [hn]
      ring
    rw [this, Real.sin_neg, Real.sin_add_pi_div_two]
  have id3 : Real.sqrt s * Bk = -(ρl * ρu * Real.cos (n * π)) := by
    have e1 : Real.sqrt s * Bk = (l₀ * Real.sqrt s) * (u₁ * N₂ - u₂ * N₁) -
        (l₁ * N₂ - l₂ * N₁) * (u₀ * Real.sqrt s) := by
      rw [hBk]
      ring
    rw [e1, hxl, hyl, hxu, hyu]
    have e2 : ρl * Real.cos (2 * π * ϑl) * (ρu * Real.sin (2 * π * ϑu)) -
        ρl * Real.sin (2 * π * ϑl) * (ρu * Real.cos (2 * π * ϑu)) =
        ρl * ρu * Real.sin (2 * π * ϑu - 2 * π * ϑl) := by
      rw [Real.sin_sub]
      ring
    rw [e2, hsin]
    ring
  -- signs
  have hcos : Real.cos (n * π) = if Even n then 1 else -1 := by
    rw [Real.cos_int_mul_pi]
    split_ifs with he
    · exact he.neg_one_zpow
    · exact (Int.not_even_iff_odd.1 he).neg_one_zpow
  have hr₁' : 0 < r₁ := by
    rcases hr₁.eq_or_lt with h | h
    · rw [← h] at hdet
      simp at hdet
    · exact h
  have hr₂D : 0 < r₂ * D := by
    have : 0 < r₁ * (r₂ * D) := by rw [← mul_assoc]; exact hdet
    exact (mul_pos_iff_of_pos_left hr₁').1 this
  have hρ : 0 < ρl * ρu := mul_pos hρl hρu
  rcases Int.units_eq_one_or ε with rfl | rfl
  · -- `ε = 1`
    have h2 : 0 ≤ r₂ := by simpa using hr₂
    have hDpos : 0 < D := by
      by_contra hcon
      exact absurd hr₂D (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos h2 (not_lt.1 hcon)))
    have hDn : 0 < Dn := by
      by_contra hcon
      have : D * s ≤ 0 := by
        rw [id1]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hw
      exact absurd (mul_pos hDpos hs0) (not_lt.2 this)
    have hBk0 : 0 < Bk := by
      have : 0 < Bk * s := by rw [id2]; exact mul_pos hDn hN
      exact (pos_iff_pos_of_mul_pos this).2 hs0
    have h3 : 0 < Real.sqrt s * Bk := mul_pos hsq hBk0
    rw [id3, hcos] at h3
    split_ifs with he
    · exfalso
      rw [if_pos he] at h3
      linarith
    · rfl
  · -- `ε = -1`
    have h2 : r₂ ≤ 0 := by
      have : (0 : ℝ) ≤ -1 * r₂ := by simpa using hr₂
      linarith
    have hDneg : D < 0 := by
      by_contra hcon
      exact absurd hr₂D (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h2 (not_lt.1 hcon)))
    have hDn : Dn < 0 := by
      by_contra hcon
      have : 0 ≤ D * s := by
        rw [id1]
        exact mul_nonneg (not_lt.1 hcon) hw
      exact absurd (mul_neg_of_neg_of_pos hDneg hs0) (not_lt.2 this)
    have hBk0 : Bk < 0 := by
      have : Bk * s < 0 := by rw [id2]; exact mul_neg_of_neg_of_pos hDn hN
      by_contra hcon
      exact absurd this (not_lt.2 (mul_nonneg (not_lt.1 hcon) hs0.le))
    have h3 : Real.sqrt s * Bk < 0 := mul_neg_of_pos_of_neg hsq hBk0
    rw [id3, hcos] at h3
    split_ifs with he
    · rfl
    · exfalso
      rw [if_neg he] at h3
      linarith

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The derivative of a curve in a manifold, written in the chart at a point of the curve, is
the value of its manifold derivative, read in the model vector space. -/
theorem hasDerivAt_extChartAt_comp {γ : ℝ → M} {τ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ τ) :
    HasDerivAt (fun x : ℝ => extChartAt I (γ τ) (γ x))
      (mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) τ := by
  have key : ∀ G : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasMFDerivAt 𝓘(ℝ, ℝ) I γ τ G →
      HasDerivAt (fun x : ℝ => extChartAt I (γ τ) (γ x)) (G 1) τ := by
    intro G hG
    have a0 : HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3))
        (writtenInExtChartAt 𝓘(ℝ, ℝ) I τ γ) G (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) τ τ) := hG.2
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at a0
    have a1 : HasFDerivAt (fun x : ℝ => extChartAt I (γ τ) (γ x)) G τ := a0
    exact a1.hasDerivAt
  exact key _ hγ.hasMFDerivAt

omit [IsManifold I ∞ M] in
/-- A curve `γ` through the point `c (exp (i σ))` of an embedded circle `c` which runs along the
circle, in the direction of the circle when `κ > 0` and against it when `κ < 0`, has at that
point a velocity `r • V`, where `V` is the velocity of the circle and `κ r ≥ 0`. The two
velocities are written in the model vector space. -/
theorem exists_smul_mfderiv_of_forall_exists {γ : ℝ → M} {c : Circle → M} {σ κ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) (hγc : Continuous γ) (hinj : Function.Injective γ)
    (hc : Topology.IsEmbedding c)
    (hcs : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ)
    (h0 : γ 0 = c (Circle.exp σ))
    (hV : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) ≠ 0)
    (hax : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ * x * θ ∧
      γ x = c (Circle.exp σ * Circle.exp θ)) :
    ∃ r : ℝ, 0 ≤ κ * r ∧ (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      r • (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
  choose T hTπ hTs hT using hax
  have hTc : Continuous T := Manifold3.continuous_angle_of_isEmbedding hc _ hγc hTπ hT
  have hexp : ∀ x, Circle.exp (T x) = 1 → T x = 0 := by
    intro x hx
    have := Circle.arg_exp (abs_lt.1 (hTπ x)).1 (abs_lt.1 (hTπ x)).2.le
    rw [hx] at this
    simpa using this.symm
  have hT0 : T 0 = 0 := by
    refine hexp 0 ?_
    have h1 := hT 0
    rw [h0] at h1
    have h2 := hc.injective h1
    simpa using h2.symm
  have hTne : ∀ᶠ x in 𝓝[≠] (0 : ℝ), T x ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx hTx
    refine hx (hinj ?_)
    rw [hT x, hTx, Circle.exp_zero, mul_one, h0]
  -- the two curves in the chart at the common point
  set φ := extChartAt I (c (Circle.exp σ)) with hφ
  have hchart : extChartAt I (γ 0) = φ := by rw [h0]
  have hf : HasDerivAt (fun x : ℝ => φ (γ x))
      (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 := by
    have a1 := hasDerivAt_extChartAt_comp hγ
    rw [hchart] at a1
    exact a1
  have hg : HasDerivAt (fun s : ℝ => φ (c (Circle.exp s)))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) σ := hasDerivAt_extChartAt_comp hcs
  refine exists_smul_eq_of_hasDerivAt hf hg hV hTc.continuousAt hT0 hTne
    (Eventually.of_forall fun x => ?_) (Eventually.of_forall hTs)
  show φ (γ x) = φ (c (Circle.exp (σ + T x)))
  rw [hT x, Circle.exp_add]

/-! ### The differential of the function of the surface in frame coordinates -/

omit [IsManifold I ∞ M] in
/-- The differential of `h` at `p` on a tangent vector `w` is the scalar product of the
coordinates of `w` in the frame with the frame gradient of `h`. -/
theorem mfderiv_eq_sum_frameGradient
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (p : M)
    (w : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) h p w = ∑ i, (F p).symm w i * frameGradient F h p i := by
  have hw : w = F p (∑ i, (F p).symm w i • EuclideanSpace.single i (1 : ℝ)) := by
    have h1 : (∑ i, (F p).symm w i • EuclideanSpace.single i (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) = (F p).symm w := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [hw]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul]
  rfl

omit [IsManifold I ∞ M] in
/-- The velocity of a curve on the surface `h = 0` is tangent to the surface: in frame
coordinates its scalar product with the frame gradient of `h` vanishes. -/
theorem sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {h : M → ℝ} {c : Circle → M}
    {τ : ℝ} (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h (c (Circle.exp τ)))
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ)
    (h0 : ∀ z, h (c z) = 0) :
    ∑ i, frameVelocity F c τ i * frameGradient F h (c (Circle.exp τ)) i = 0 := by
  have h1 := mfderiv_comp τ (g := h) (f := fun s : ℝ => c (Circle.exp s)) hh hc
  have h2 : (h ∘ fun s : ℝ => c (Circle.exp s)) = fun _ => (0 : ℝ) := funext fun s => h0 _
  rw [h2, mfderiv_const] at h1
  have h3 : mfderiv I 𝓘(ℝ, ℝ) h (c (Circle.exp τ))
      (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) = 0 :=
    (congrArg (fun L => L (1 : ℝ)) h1).symm
  exact (mfderiv_eq_sum_frameGradient F h (c (Circle.exp τ)) _).symm.trans h3

omit [IsManifold I ∞ M] in
/-- Let `ψ` be a map of `ℝ³` to `M` such that `h (ψ v)` has the sign of the third coordinate of
`v`. The image of the third coordinate direction under the differential of `ψ` at the origin
does not point to the side `h < 0`: in frame coordinates its scalar product with the frame
gradient of `h` is not negative. -/
theorem sum_symm_mfderiv_mul_frameGradient_nonneg
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) {h : M → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h (ψ 0))
    (hψ : MDifferentiableAt (𝓡 3) I ψ 0) (hle : ∀ v, h (ψ v) ≤ 0 ↔ v 2 ≤ 0)
    (hge : ∀ v, 0 ≤ h (ψ v) ↔ 0 ≤ v 2) :
    0 ≤ ∑ i, (F (ψ 0)).symm (mfderiv (𝓡 3) I ψ 0 (EuclideanSpace.single 2 (1 : ℝ))) i *
      frameGradient F h (ψ 0) i := by
  rw [← mfderiv_eq_sum_frameGradient F h (ψ 0)]
  have h1 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3)) (g := h) (f := ψ) hh hψ
  have hd : DifferentiableAt ℝ (h ∘ ψ) 0 :=
    mdifferentiableAt_iff_differentiableAt.1 (hh.comp (0 : EuclideanSpace ℝ (Fin 3)) hψ)
  have h2 : HasFDerivAt (h ∘ ψ) (fderiv ℝ (h ∘ ψ) 0) 0 := hd.hasFDerivAt
  have h3 : HasDerivAt (fun z : ℝ => z • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))) (EuclideanSpace.single 2 (1 : ℝ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
  have h4 : HasDerivAt (fun z : ℝ => h (ψ (z • (EuclideanSpace.single 2 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3))))) (fderiv ℝ (h ∘ ψ) 0 (EuclideanSpace.single 2 (1 : ℝ))) 0 :=
    h2.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have h5 : fderiv ℝ (h ∘ ψ) 0 (EuclideanSpace.single 2 (1 : ℝ)) =
      mfderiv I 𝓘(ℝ, ℝ) h (ψ 0) (mfderiv (𝓡 3) I ψ 0 (EuclideanSpace.single 2 (1 : ℝ))) := by
    rw [← mfderiv_eq_fderiv, h1]
    rfl
  rw [← h5]
  have h6 := Manifold3.mul_deriv_nonneg_of_eventually_mul_nonneg (c := 1) h4
    (by
      simp only [zero_smul]
      exact le_antisymm ((hle 0).2 (by simp)) ((hge 0).2 (by simp)))
    (Eventually.of_forall fun z => by
      have hz : (z • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) 2 = z := by
        simp
      rw [one_mul]
      rcases le_total 0 z with hz0 | hz0
      · exact mul_nonneg hz0 ((hge _).2 (by rw [hz]; exact hz0))
      · exact mul_nonneg_of_nonpos_of_nonpos hz0 ((hle _).2 (by rw [hz]; exact hz0)))
  simpa using h6

/-- For a framing `F` and a map `ψ` of `ℝ³` to `M` which preserves orientation at a point, the
images of the coordinate directions under the differential of `ψ`, in frame coordinates, have
positive determinant. -/
theorem det_symm_mfderiv_pos {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF : Manifold.IsFraming o F) {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {v : EuclideanSpace ℝ (Fin 3)}
    (hψ : (Manifold.Orientation.euclidean 3).PreservesAt o ψ v) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
      (F (ψ v)).symm (mfderiv (𝓡 3) I ψ v (EuclideanSpace.single j (1 : ℝ))) := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have ho : ∀ y : EuclideanSpace ℝ (Fin 3), (Manifold.Orientation.euclidean 3).toFun y =
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex (finCongr hn.symm)).orientation :=
    fun y => (Module.Basis.orientation_reindex _ _).symm
  obtain ⟨A, hA, hor⟩ := hψ
  have hFo := hF.2 (ψ v)
  rw [ho] at hor hFo
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  have hb' : o.toFun (ψ v) = ((b.map (F (ψ v))).reindex (finCongr hn.symm)).orientation := by
    rw [← hFo, ← Module.Basis.orientation_map]
    rfl
  rw [hb'] at hor
  have h := (Manifold.reindex_map_orientation_eq_iff hn hn A.finrank_eq b (b.map (F (ψ v)))
    A).1 hor
  rw [Module.Basis.det_map] at h
  have hbj : ∀ j, b j = EuclideanSpace.single j (1 : ℝ) := fun j => by simp [hb]
  have h2 : ((F (ψ v)).symm ∘ fun i => A (b i)) = fun j =>
      (F (ψ v)).symm (mfderiv (𝓡 3) I ψ v (EuclideanSpace.single j (1 : ℝ))) := by
    funext j
    exact congrArg (F (ψ v)).symm
      ((hA (b j)).trans (congrArg (mfderiv (𝓡 3) I ψ v) (hbj j)))
  exact (congrArg (fun w : Fin 3 → EuclideanSpace ℝ (Fin 3) => 0 < b.det w) h2).mp h

/-! ### The axes of a chart at a crossing -/

omit [IsManifold I ∞ M] in
/-- Let the `j`-th coordinate axis of a smooth injective map `ψ` of `ℝ³` to `M` run along the
embedded circle `c` through the point `ψ 0 = c (exp (i σ))`, in the direction of the circle
when `κ > 0` and against it when `κ < 0`. Then the image of the `j`-th coordinate direction
under the differential of `ψ` at the origin is, in frame coordinates, `r` times the velocity
of the circle, with `κ r ≥ 0`. -/
theorem exists_smul_frameVelocity
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    {ψ : EuclideanSpace ℝ (Fin 3) → M} {c : Circle → M} {σ κ : ℝ} (j : Fin 3)
    (hψ : ContMDiff (𝓡 3) I ∞ ψ) (hinj : Function.Injective ψ) (hc : Topology.IsEmbedding c)
    (hcs : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s))
    (h0 : ψ 0 = c (Circle.exp σ)) (hV : frameVelocity F c σ ≠ 0)
    (hax : ∀ x : ℝ, ∃ θ : ℝ, |θ| < π ∧ 0 ≤ κ * x * θ ∧
      ψ (EuclideanSpace.single j x) = c (Circle.exp σ * Circle.exp θ)) :
    ∃ r : ℝ, 0 ≤ κ * r ∧
      (F (ψ 0)).symm (mfderiv (𝓡 3) I ψ 0 (EuclideanSpace.single j (1 : ℝ))) =
        r • frameVelocity F c σ := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j (1 : ℝ) with he
  have hι : ∀ x : ℝ, (EuclideanSpace.single j x : EuclideanSpace ℝ (Fin 3)) = x • e := by
    intro x
    ext k
    simp [he]
  have he0 : e ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h
    simp [he] at this
  set ι : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => x • e with hιdef
  have hιd : HasDerivAt ι e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have hι0 : ι 0 = 0 := by simp [hιdef]
  have hιm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) ι 0 :=
    mdifferentiableAt_iff_differentiableAt.2 hιd.differentiableAt
  have hψm : ∀ v, MDifferentiableAt (𝓡 3) I ψ v := fun v =>
    (hψ v).mdifferentiableAt (by simp)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (ψ ∘ ι) 0 := (hψm (ι 0)).comp 0 hιm
  have hγc : Continuous (ψ ∘ ι) :=
    hψ.continuous.comp (continuous_id.smul continuous_const)
  have hγi : Function.Injective (ψ ∘ ι) :=
    hinj.comp fun x y hxy => smul_left_injective ℝ he0 hxy
  have hcm : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ :=
    (hcs σ).mdifferentiableAt (by simp)
  have hV' : (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    apply hV
    unfold frameVelocity
    exact (LinearEquiv.map_eq_zero_iff _).2 h
  obtain ⟨r, hr, hmf⟩ := exists_smul_mfderiv_of_forall_exists (κ := κ) hγ hγc hγi hc hcm
    (by simp [hιdef, h0]) hV' (fun x => by
      obtain ⟨θ, h1, h2, h3⟩ := hax x
      exact ⟨θ, h1, h2, by simp only [Function.comp_apply, hιdef]; rw [← hι x]; exact h3⟩)
  refine ⟨r, hr, ?_⟩
  -- the velocity of the axis
  have hcomp := mfderiv_comp (0 : ℝ) (g := ψ) (f := ι) (hψm (ι 0)) hιm
  have hιf : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) ι 0 (1 : ℝ) = e := by
    have h' : fderiv ℝ ι 0 (1 : ℝ) = e := hιd.deriv
    rw [mfderiv_eq_fderiv]
    exact h'
  have h1 : (mfderiv 𝓘(ℝ, ℝ) I (ψ ∘ ι) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (mfderiv (𝓡 3) I ψ (ι 0) e : EuclideanSpace ℝ (Fin 3)) := by
    rw [hcomp]
    exact congrArg (mfderiv (𝓡 3) I ψ (ι 0)) hιf
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 3), v = 0 →
      (mfderiv (𝓡 3) I ψ v e : EuclideanSpace ℝ (Fin 3)) =
        (mfderiv (𝓡 3) I ψ 0 e : EuclideanSpace ℝ (Fin 3)) := by
    rintro v rfl
    rfl
  have h3 : ∀ (p q : M) (_ : p = q) (X : EuclideanSpace ℝ (Fin 3)),
      (F p).symm X = (F q).symm X := by
    rintro p q rfl X
    rfl
  have h4 : (mfderiv (𝓡 3) I ψ 0 e : EuclideanSpace ℝ (Fin 3)) =
      r • (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) := by
    rw [← h2 (ι 0) hι0, ← h1]
    exact hmf
  calc (F (ψ 0)).symm (mfderiv (𝓡 3) I ψ 0 e)
      = (F (ψ 0)).symm (r • (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3))) := congrArg (F (ψ 0)).symm h4
    _ = r • (F (ψ 0)).symm (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) σ (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3)) := map_smul _ _ _
    _ = r • frameVelocity F c σ :=
        congrArg (r • ·) (h3 (ψ 0) (c (Circle.exp σ)) h0 _)

/-! ### The sign of a crossing -/

/-- **The sign of a crossing of a framed diagram.** Let the circles `a` and `b` on the surface
`h = 0` cross with sign `ε` at the point `a (exp (i s)) = b (exp (i u))`, and let `ϑa` and `ϑb`
be their rotations for the framing `F`. If `n = 2 (ϑa s - ϑb u) - 1/2` is an integer, then
`ε = -1` when `n` is even and `ε = 1` when `n` is odd. -/
theorem IsCircleRotation.crossing_sign {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF : Manifold.IsFraming o F) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {H₁ H₂ : Set M}
    (hH₁ : H₁ = {p | h p ≤ 0}) (hH₂ : H₂ = {p | 0 ≤ h p}) {a b : Circle → M}
    {σa σb θa θb ψa₀ ψb₀ : ℝ} {ϑa ψa ϑb ψb : ℝ → ℝ}
    (ha : IsCircleRotation F h a σa ϑa ψa θa ψa₀) (hb : IsCircleRotation F h b σb ϑb ψb θb ψb₀)
    {s u : ℝ} (hs : s ∈ Ioo 0 (2 * π)) (hu : u ∈ Ioo 0 (2 * π)) {ε : ℤˣ}
    (hc : Manifold3.IsHeegaardCrossing o H₁ H₂ a b (Circle.exp s) (Circle.exp u) ε) {n : ℤ}
    (hn : (n : ℝ) = 2 * (ϑa s - ϑb u) - 1 / 2) : ε = if Even n then -1 else 1 := by
  obtain ⟨-, hae, hbe, har, hbr, ψ, hψs, hψi, hψo, hψa, hψb, hψ1, hψ2, hψx, hψy⟩ := hc
  obtain ⟨hasm, -, -, hanga, -⟩ := ha
  obtain ⟨hbsm, -, -, hangb, -⟩ := hb
  obtain ⟨hal, haψ⟩ := hanga s hs
  obtain ⟨hau, -⟩ := hangb u hu
  have hpt : b (Circle.exp u) = a (Circle.exp s) := hψb.symm.trans hψa
  rw [hpt] at hau
  have hzero : ∀ {c : Circle → M}, range c ⊆ H₁ ∩ H₂ → ∀ z, h (c z) = 0 := by
    intro c hc z
    have h1 := hc (mem_range_self z)
    rw [hH₁, hH₂] at h1
    exact le_antisymm h1.1 h1.2
  have hhm : ∀ p, MDifferentiableAt I 𝓘(ℝ, ℝ) h p := fun p =>
    (hh p).mdifferentiableAt (by simp)
  have htl := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hhm _)
    ((hasm s).mdifferentiableAt (by simp)) (hzero har)
  have htu := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hhm _)
    ((hbsm u).mdifferentiableAt (by simp)) (hzero hbr)
  rw [hpt] at htu
  have hVl : frameVelocity F a s ≠ 0 := by
    intro h0
    have h1 := hal.2
    rw [h0] at h1
    simp at h1
  have hVu : frameVelocity F b u ≠ 0 := by
    intro h0
    have h1 := hau.2
    rw [h0] at h1
    simp at h1
  obtain ⟨r₁, hr₁, e₁⟩ := exists_smul_frameVelocity F (κ := 1) 0 hψs hψi hae hasm hψa hVl
    (fun x => by
      obtain ⟨θ, h1, h2, h3⟩ := hψx x
      exact ⟨θ, h1, by simpa using h2, by rw [← Manifold3.vec_eq_single_zero]; exact h3⟩)
  obtain ⟨r₂, hr₂, e₂⟩ := exists_smul_frameVelocity F (κ := ((ε : ℤ) : ℝ)) 1 hψs hψi hbe hbsm
    hψb hVu (fun y => by
      obtain ⟨θ, h1, h2, h3⟩ := hψy y
      exact ⟨θ, h1, h2, by rw [← Manifold3.vec_eq_single_one]; exact h3⟩)
  have hw := sum_symm_mfderiv_mul_frameGradient_nonneg F (hhm _)
    ((hψs 0).mdifferentiableAt (by simp))
    (fun v => by have h1 := hψ1 v; rw [hH₁] at h1; exact h1)
    (fun v => by have h1 := hψ2 v; rw [hH₂] at h1; exact h1)
  have hdet := det_symm_mfderiv_pos hF (hψo 0)
  obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℝ (Fin 3), W =
      (F (ψ 0)).symm (mfderiv (𝓡 3) I ψ 0 (EuclideanSpace.single 2 (1 : ℝ))) := ⟨_, rfl⟩
  rw [← hW] at hw
  rw [hψa] at hw
  have hfun : (fun j => (F (ψ 0)).symm (mfderiv (𝓡 3) I ψ 0
      (EuclideanSpace.single j (1 : ℝ)))) =
      ![r₁ • frameVelocity F a s, r₂ • frameVelocity F b u, W] := by
    funext j
    fin_cases j
    · exact e₁
    · exact e₂
    · exact hW.symm
  rw [hfun, Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul]
    at hdet
  rw [Fin.sum_univ_three] at hal hau htl htu hw
  have hN : 0 < frameGradient F h (a (Circle.exp s)) 1 ^ 2 +
      frameGradient F h (a (Circle.exp s)) 2 ^ 2 := by
    obtain ⟨ρ, hρ, h1, h2⟩ := haψ.exists_pos_mul
    rw [h1, h2]
    have := Real.sin_sq_add_cos_sq (2 * π * ψa s)
    nlinarith [mul_pos hρ hρ]
  refine sign_eq_of_isAngle (r₁ := r₁) (r₂ := r₂) ?_ (by simpa using hr₁) hr₂ htl htu hw hN
    hal hau hn
  linarith

/-- The lists of crossings of a framed Heegaard diagram form a code of the Heegaard diagram in
which a crossing has the sign `-1` when its integer `n` is even and the sign `1` when it is odd:
the parity of `n = 2 (θ_l - θ_u) - 1/2` says whether the tangent of the lower circle, the
tangent of the upper circle and a vector pointing to the upper handlebody form a positive
frame. -/
theorem isHeegaardCode_of_isFramedHeegaardCode [T2Space M] {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X} {n t : X → ℤ}
    (h : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) :
    Manifold3.IsHeegaardCode o H₁ H₂ α β (fun i => (lower i).2) (fun j => (upper j).2)
      fun x => if Even (n x) then -1 else 1 := by
  obtain ⟨hF, hd, f, hf, hH₁, hH₂, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hx, hinj, hsurj, hlow, hup⟩, -⟩ := h
  refine ⟨hd, i, j, s, u, fun x => ?_, fun x => ?_, hinj, hsurj, hlow, hup⟩
  · obtain ⟨⟨p, ⟨hs, -⟩, ⟨hu', -⟩⟩, -⟩ := hx x
    exact ⟨hs, hu'⟩
  · obtain ⟨⟨p, ⟨hs, -⟩, ⟨hu', -⟩⟩, hcross, -, hcount⟩ := hx x
    have hε := IsCircleRotation.crossing_sign hF hf hH₁ hH₂ (hl (i x)).1 (hu (j x)).1 hs hu'
      hcross hcount.1
    show Manifold3.IsHeegaardCrossing o H₁ H₂ (α (i x)) (β (j x)) (Circle.exp (s x))
      (Circle.exp (u x)) (if Even (n x) then -1 else 1)
    rw [← hε]
    exact hcross

end Kuperberg
