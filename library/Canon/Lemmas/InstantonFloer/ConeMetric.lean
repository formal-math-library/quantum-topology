/-
Orbifold metrics with cone angle `π` along a link have an unbounded Gram matrix near the link, so
the round metric is not one.
-/
import Canon.Lemmas.InstantonFloer.Admissible

/-!
# Orbifold metrics are unbounded along the link

In the left-invariant frame of the 3-sphere an orbifold metric with cone angle `π` along a link
has an unbounded Gram matrix near every point of the link: on the double cover `w² = ζ` branched
along the link the metric is smooth and positive definite, so that the length of a vector
transverse to the link grows like `|dζ| / (2 |w|)`.  In particular the round metric, and every
metric that is smooth across the link, is not an orbifold metric.

## Main results

* `SingularInstanton.IsOrbifoldMetric.frequently_lt`: the Gram matrix of an orbifold metric is
  unbounded near each point of the link.
* `SingularInstanton.IsOrbifoldMetric.exists_lt`: it is unbounded on the complement of the link.
* `SingularInstanton.not_isOrbifoldMetric_one`: the round metric is not an orbifold metric.
-/

open scoped Quaternion ContDiff Topology
open Metric Filter

namespace SingularInstanton

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The Gram matrix of an orbifold metric with cone angle `π` along a link is unbounded near each
point of the link: a metric whose Gram matrix in the left-invariant frame is bounded, as that of a
smooth metric is, has cone angle `2π`. -/
theorem IsOrbifoldMetric.frequently_lt {G : Gram} (h : IsOrbifoldMetric Γ G) (i : Fin n) (θ C : ℝ) :
    ∃ᶠ x in 𝓝 (toQuaternion (Γ.link i θ)),
      ‖x‖ = 1 ∧ (∀ i t, x ≠ toQuaternion (Γ.link i t)) ∧ ∃ a, C < G x a a := by
  obtain ⟨ζ, hζ, -, Q, hQ, hhom, hgram, hpos⟩ := h
  rw [Filter.Frequently]
  intro hC
  push Not at hC
  -- a direction in which the defining function is not stationary
  have hx₀ : ‖toQuaternion (Γ.link i θ)‖ = 1 := by
    rw [norm_toQuaternion]
    exact mem_sphere_zero_iff_norm.1 (Γ.link i θ).2
  have hζ0 : ζ (toQuaternion (Γ.link i θ)) = 0 := (hζ.2.1 _ hx₀).2 ⟨i, θ, rfl⟩
  obtain ⟨a, b, hab⟩ := hζ.2.2 i θ
  have ha : frameDeriv a ζ (toQuaternion (Γ.link i θ)) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hab
    exact hab rfl
  generalize toQuaternion (Γ.link i θ) = x₀ at hx₀ hζ0 ha hC
  -- the defining function along the curve of the frame through that point
  set γ : ℝ → ℍ[ℝ] := fun s => x₀ * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a) with hγ
  have hγ1 : ∀ s, ‖γ s‖ = 1 := fun s => by rw [hγ, norm_frameCurve, hx₀]
  have hγ0 : γ 0 = x₀ := frameCurve_zero x₀ _
  have hγs : ContDiff ℝ ∞ γ :=
    contDiff_const.mul ((Real.contDiff_cos.smul contDiff_const).add
      (Real.contDiff_sin.smul contDiff_const))
  set φ : ℝ → ℂ := fun s => ζ (γ s) with hφ
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun s => ?_
    have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => ζ (‖y‖⁻¹ • y)) (γ s) :=
      hζ.1.contDiffAt_radial isOpen_univ (Set.univ_inter _).symm
        (mem_sphere_zero_iff_norm.2 (hγ1 s))
    have h2 : φ = (fun y : ℍ[ℝ] => ζ (‖y‖⁻¹ • y)) ∘ γ := by
      funext τ
      simp only [hφ, Function.comp_apply, hγ1 τ, inv_one, one_smul]
    rw [h2]
    exact h1.comp s hγs.contDiffAt
  have hφ0 : φ 0 = 0 := by rw [hφ]; simp only [hγ0, hζ0]
  have hderiv : ∀ s, frameDeriv a ζ (γ s) = deriv φ s := fun s => by
    have h1 : (fun τ : ℝ => ζ (γ s * (Real.cos τ • (1 : ℍ[ℝ]) + Real.sin τ • imUnit a))) =
        fun τ => φ (s + τ) := by
      funext τ
      simp only [hφ, hγ, frameCurve_mul]
    rw [frameDeriv, h1, deriv_comp_const_add, add_zero]
  have hφ' : deriv φ 0 ≠ 0 := by
    rw [← hderiv 0, hγ0]
    exact ha
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφs.differentiable (by simp) s).hasDerivAt
  have hne : ∀ᶠ s in 𝓝[≠] (0 : ℝ), φ s ≠ 0 := (hφd 0).eventually_ne hφ'
  have hφc : Continuous φ := hφs.continuous
  have hdc : Continuous (deriv φ) := hφs.continuous_deriv (by simp)
  -- a square root of the defining function along the curve
  set w : ℝ → ℂ := fun s => φ s ^ (((2 : ℕ) : ℂ)⁻¹) with hw
  have hw2 : ∀ s, w s ^ 2 = φ s := fun s => Complex.cpow_nat_inv_pow _ two_ne_zero
  have hwn : ∀ s, ‖w s‖ = Real.sqrt ‖φ s‖ := fun s => by
    rw [← hw2 s, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hw0 : ∀ s, φ s ≠ 0 → w s ≠ 0 := fun s hs h0 => by
    rw [← hw2 s, h0, zero_pow two_ne_zero] at hs
    exact hs rfl
  have hwt : Tendsto (fun s => ‖w s‖) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s => Real.sqrt ‖φ s‖ := Real.continuous_sqrt.comp hφc.norm
    have h2 := h1.tendsto 0
    simp only [hφ0, norm_zero, Real.sqrt_zero] at h2
    simpa only [hwn] using h2
  -- the vectors `|w| (e_a, e_a(ζ) / (2 w))` have length at most `|w| √C`
  set z : ℝ → ℂ := fun s => ‖w s‖ • (deriv φ s / (2 * w s)) with hz
  have hzn : ∀ s, φ s ≠ 0 → ‖z s‖ = ‖deriv φ s‖ / 2 := fun s hs => by
    have h1 : ‖w s‖ ≠ 0 := norm_ne_zero_iff.2 (hw0 s hs)
    rw [hz, norm_smul, norm_norm, norm_div, norm_mul, Complex.norm_ofNat]
    field_simp
  have hval : ∀ s, φ s ≠ 0 →
      Q ((γ s, w s), (‖w s‖ • (γ s * imUnit a), z s)) = ‖w s‖ ^ 2 * G (γ s) a a ∧
        0 < G (γ s) a a := fun s hs => by
    have h1 := hgram (γ s) (w s) (hγ1 s) (hw2 s) (hw0 s hs) (Pi.single a 1)
    have h2 : ∑ a', ∑ b', G (γ s) a' b' * (Pi.single a (1 : ℝ) : Fin 3 → ℝ) a' *
        (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b' = G (γ s) a a := by
      simp [Pi.single_apply]
    have h3 : ∑ a', (Pi.single a (1 : ℝ) : Fin 3 → ℝ) a' • (γ s * imUnit a') =
        γ s * imUnit a := by
      simp [Pi.single_apply]
    have h4 : ∑ a', (Pi.single a (1 : ℝ) : Fin 3 → ℝ) a' • frameDeriv a' ζ (γ s) =
        deriv φ s := by
      simp [Pi.single_apply, hderiv]
    rw [h2, h3, h4] at h1
    have h5 := hhom (γ s, w s) (γ s * imUnit a, deriv φ s / (2 * w s)) ‖w s‖
    have h6 := hpos (γ s) (w s) (hγ1 s) (hw2 s) (Pi.single a 1) (deriv φ s / (2 * w s))
      (by rw [h4]; field_simp [hw0 s hs])
      (Or.inl fun h0 => one_ne_zero (α := ℝ) (by simpa using congrFun h0 a))
    rw [h3, ← h1] at h6
    exact ⟨by rw [h1]; exact h5, h6⟩
  -- a limit of these vectors along the curve
  have hU : ((Ultrafilter.of (𝓝[≠] (0 : ℝ)) : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
    Ultrafilter.of_le _
  set U : Ultrafilter ℝ := Ultrafilter.of (𝓝[≠] (0 : ℝ)) with hUdef
  have hU0 : (U : Filter ℝ) ≤ 𝓝 0 := hU.trans nhdsWithin_le_nhds
  have hneU : ∀ᶠ s in (U : Filter ℝ), φ s ≠ 0 := hU hne
  have hbdd : ∀ᶠ s in (U : Filter ℝ), z s ∈ closedBall (0 : ℂ) (‖deriv φ 0‖ / 2 + 1) := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖deriv φ s‖ < ‖deriv φ 0‖ + 2 :=
      (hdc.norm.tendsto 0).eventually (gt_mem_nhds (by linarith))
    filter_upwards [hneU, hU0 h1] with s hs h2
    rw [mem_closedBall_zero_iff, hzn s hs]
    linarith
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : ℂ) (‖deriv φ 0‖ / 2 + 1)).ultrafilter_le_nhds
    (U.map z) (le_principal_iff.2 hbdd)
  have hzt : Tendsto z U (𝓝 z₀) := hz₀
  have hz₀n : ‖z₀‖ = ‖deriv φ 0‖ / 2 := by
    have h1 : Tendsto (fun s => ‖z s‖) U (𝓝 ‖z₀‖) := hzt.norm
    have h2 : Tendsto (fun s => ‖deriv φ s‖ / 2) U (𝓝 (‖deriv φ 0‖ / 2)) :=
      (((hdc.norm.tendsto 0).div_const 2).mono_left hU0)
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hneU] with s hs using hzn s hs
  have hz₀0 : z₀ ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hz₀n
    exact hφ' (norm_eq_zero.1 (by linarith))
  have hγt : Tendsto γ U (𝓝 x₀) := by
    have := (hγs.continuous.tendsto 0).mono_left hU0
    rwa [hγ0] at this
  have hP : Tendsto (fun s => ((γ s, w s), (‖w s‖ • (γ s * imUnit a), z s))) U
      (𝓝 ((x₀, 0), ((0 : ℍ[ℝ]), z₀))) := by
    have h2 : Tendsto w U (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.2 hwt).mono_left hU0
    have h3 : Tendsto (fun s => ‖w s‖ • (γ s * imUnit a)) U (𝓝 0) := by
      have := (hwt.mono_left hU0).smul (hγt.mul_const (imUnit a))
      rwa [zero_smul] at this
    exact (hγt.prodMk_nhds h2).prodMk_nhds (h3.prodMk_nhds hzt)
  have hQ0 : Q ((x₀, 0), ((0 : ℍ[ℝ]), z₀)) = 0 := by
    refine tendsto_nhds_unique ((hQ.continuous.tendsto _).comp hP) ?_
    have h1 : Tendsto (fun s => ‖w s‖ ^ 2 * |C|) U (𝓝 0) := by
      have := ((hwt.mono_left hU0).pow 2).mul_const |C|
      simpa using this
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hneU] with s hs
      rw [Function.comp_apply, (hval s hs).1]
      exact mul_nonneg (sq_nonneg _) (hval s hs).2.le
    · filter_upwards [hneU, hγt.eventually hC] with s hs hCs
      rw [Function.comp_apply, (hval s hs).1]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine (hCs (hγ1 s) (fun i t h0 => hs ?_) a).trans (le_abs_self C)
      exact (hζ.2.1 (γ s) (hγ1 s)).2 ⟨i, t, h0⟩
  have hfin := hpos x₀ 0 hx₀ (by rw [hζ0]; simp) 0 z₀ (by simp) (Or.inr hz₀0)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hfin
  exact hfin.ne' hQ0

/-- The Gram matrix of an orbifold metric with cone angle `π` along a link is unbounded on the
complement of the link in the sphere. -/
theorem IsOrbifoldMetric.exists_lt {G : Gram} (h : IsOrbifoldMetric Γ G) (C : ℝ) :
    ∃ x : ℍ[ℝ], ‖x‖ = 1 ∧ (∀ i t, x ≠ toQuaternion (Γ.link i t)) ∧ ∃ a, C < G x a a := by
  obtain ⟨i, -⟩ := Γ.exists_ends
  exact (h.frequently_lt i 0 C).exists

/-- The round metric is not an orbifold metric with cone angle `π` along a link: its Gram matrix
in the left-invariant frame is the identity, and its cone angle is `2π`. -/
theorem not_isOrbifoldMetric_one : ¬ IsOrbifoldMetric Γ 1 := fun h => by
  obtain ⟨x, -, -, a, ha⟩ := h.exists_lt 1
  simp at ha

end SingularInstanton
