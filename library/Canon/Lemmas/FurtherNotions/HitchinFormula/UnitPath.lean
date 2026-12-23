/-
Paths of representations of a surface group in the units of an algebra.
-/
import Canon.Lemmas.Goldman.Symplectic.Parametrization
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# Paths of representations with a given velocity

The units of a normed algebra of finite dimension form a Lie group, whose adjoint action is the
conjugation.  With a non-degenerate trace, every cocycle of a surface group is the velocity of a
smooth path of representations, when only the centre commutes with the first one.

## Main result

* `FurtherNotions.HitchinFormula.exists_path_units`
-/

open Goldman LieGroup.ChartCalculus Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The adjoint action of the units of an algebra is the conjugation. -/
theorem chartAd_units (u : Rˣ) (a : R) : chartAd 𝓘(ℝ, R) u a = u * a * (u⁻¹ : Rˣ) := by
  have h1 : (fun a => chart 𝓘(ℝ, R) Rˣ (u * param 𝓘(ℝ, R) Rˣ a * u⁻¹)) =ᶠ[𝓝 (origin 𝓘(ℝ, R) Rˣ)]
      fun a => (u : R) * a * (u⁻¹ : Rˣ) := by
    filter_upwards [chart_param_eventuallyEq 𝓘(ℝ, R) (G := Rˣ)] with a ha
    exact congrArg (fun a => (u : R) * a * (u⁻¹ : Rˣ)) ha
  have h2 : HasFDerivAt (fun a => (u : R) * a * (u⁻¹ : Rˣ))
      ((ContinuousLinearMap.mulLeftRight ℝ R u (u⁻¹ : Rˣ))) (origin 𝓘(ℝ, R) Rˣ) :=
    (ContinuousLinearMap.mulLeftRight ℝ R u (u⁻¹ : Rˣ)).hasFDerivAt
  rw [chartAd, h1.fderiv_eq, h2.fderiv]
  simp

/-- The derivative of a smooth path of units. -/
theorem hasDerivAt_units {x : ℝ → Rˣ} {t : ℝ} (hx : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ∞ x t) :
    HasDerivAt (fun τ => (x τ : R)) (rightLogDeriv 𝓘(ℝ, R) x t 1 * x t) t := by
  have h1 : ContDiffAt ℝ ∞ (fun τ => (x τ : R)) t :=
    ((Units.contMDiff_val (n := ∞) (𝕜 := ℝ) (R := R)).contMDiffAt.comp t hx).contDiffAt
  have h2 := (h1.differentiableAt (by simp)).hasDerivAt
  have h3 : logDeriv 𝓘(ℝ, R) x t 1 = ((x t)⁻¹ : Rˣ) * deriv (fun τ => (x τ : R)) t := by
    have h4 := (h2.const_mul (((x t)⁻¹ : Rˣ) : R)).hasFDerivAt.fderiv
    have h5 : logDeriv 𝓘(ℝ, R) x t = _ := h4
    rw [h5]
    simp
  refine h2.congr_deriv ?_
  rw [rightLogDeriv, ContinuousLinearMap.comp_apply, h3, chartAd_units]
  simp [mul_assoc]

variable [FiniteDimensional ℝ R] {π : Type*} [Group π] {g : ℕ}

/-- **Paths of representations**: when only scalars commute with a representation, every cocycle is
the velocity of a smooth path through it. -/
theorem exists_path_units (e : π ≃* SurfaceGroup g) {T : R →ₗ[ℝ] ℝ}
    (hT : ∀ a b, T (a * b) = T (b * a))
    (hT' : ∀ a, (∀ b, T (a * b) = 0) → a = 0) {U : Set (π →* Rˣ)} (hU : IsOpen[homTopology π Rˣ] U)
    {φ : π →* Rˣ} (hφ : φ ∈ U) (hφc : ∀ a : R, (∀ γ, Commute (φ γ : R) a) → ∀ b : R, Commute b a)
    {u : π → R} (hu : ∀ a b, u (a * b) = u a + φ a * u b * ((φ a)⁻¹ : Rˣ)) :
    ∃ c : ℝ → π →* Rˣ, (∀ t, c t ∈ U) ∧ c 0 = φ ∧ (∀ γ, ContDiff ℝ ∞ fun t => (c t γ : R)) ∧
      ∀ γ, HasDerivAt (fun t => (c t γ : R)) (u γ * φ γ) 0 := by
  let B : R →L[ℝ] R →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ R R ℝ (LinearMap.toContinuousLinearMap T)) ∘L
      ContinuousLinearMap.mul ℝ R
  have hB : ∀ a b, B a b = T (a * b) := fun a b => rfl
  have hB' : ∀ (k : Rˣ) (a b : R), B (chartAd 𝓘(ℝ, R) k a) (chartAd 𝓘(ℝ, R) k b) = B a b :=
    fun k a b => by
      rw [chartAd_units, chartAd_units, hB, hB, mul_assoc, hT, ← mul_assoc, ← mul_assoc, hT]
      simp [mul_assoc]
  have hφm : φ ∈ minimalInfinitesimalCentralizer 𝓘(ℝ, R) Rˣ π := by
    rw [minimalInfinitesimalCentralizer_eq]
    refine fun X => ⟨fun h => ?_, fun h γ => h (φ γ)⟩
    have h1 := hφc X fun γ => by
      have h2 := h γ
      rw [chartAd_units] at h2
      exact (Units.mul_inv_eq_iff_eq_mul _).1 h2
    refine (Representation.mem_invariants _ _).2 fun k => (chartAd_units k X).trans ?_
    rw [(h1 k).eq, Units.mul_inv_cancel_right]
  obtain ⟨c, ⟨s, hs, hcs⟩, hc0, hcu⟩ := exists_smoothCurve_velocity_eq e B hB' (fun a b => hT a b)
    hT' hU ⟨φ, hφ⟩ hφm (u := u) fun a b => by rw [chartAd_units]; exact hu a b
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  set r : ℝ := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  set σ : ℝ → ℝ := fun t => r * Real.sin (t / r) with hσ
  have hσs : ∀ t, s ∈ 𝓝 (σ t) := fun t => by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) hball
    rw [mem_ball_zero_iff, hσ, norm_mul, Real.norm_eq_abs, abs_of_pos hr0]
    calc r * |Real.sin (t / r)| ≤ r * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ < ε := by linarith
  have hσd : ContDiff ℝ ∞ σ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const r))
  have hσ0 : σ 0 = 0 := by simp [hσ]
  have hσ1 : HasDerivAt σ 1 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const r).sin).const_mul r
    simpa [hr0.ne'] using h
  have hc : ∀ γ t, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, R) ∞ (fun t => (c t).1 γ) (σ t) := fun γ t =>
    (hcs γ).contMDiffAt (hσs t)
  refine ⟨fun t => (c (σ t)).1, fun t => (c (σ t)).2, ?_, fun γ => ?_, fun γ => ?_⟩
  · exact (congrArg (fun τ => (c τ).1) hσ0).trans (congrArg Subtype.val hc0)
  · exact contDiff_iff_contDiffAt.2 fun t =>
      ((Units.contMDiff_val (n := ∞) (𝕜 := ℝ) (R := R)).contMDiffAt.comp t
        ((hc γ t).comp t hσd.contMDiff.contMDiffAt)).contDiffAt
  · refine ((hasDerivAt_units (hc γ 0)).scomp (0 : ℝ) hσ1).congr_deriv ?_
    rw [one_smul, hσ0, hcu, hc0]

end FurtherNotions.HitchinFormula
