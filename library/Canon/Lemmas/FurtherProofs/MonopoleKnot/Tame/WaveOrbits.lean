/-
Waves separate the gauge classes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.AtlasCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.CurveTotal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseSmooth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseWave
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.RationalCombinations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Waves and gauge classes

Two pairs with the same waves have the same integrals against a dense sequence of test functions, up
to a phase of the spinors.  So they are gauge equivalent.

## Main result

* `FurtherProofs.MonopoleKnot.PhaseAtlas.exists_eq_gaugeField_of_wave_eq`
-/

open scoped Manifold ContDiff Real
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.PhaseAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (P : PhaseAtlas e)
  (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) ∧
    ∀ x, u x ≠ 0) (V : DenseCurve Y P.Test)
include hu

/-- The integrals against a test function, as functions of the phase of the spinors. -/
theorem continuous_total_exp {v : Y → P.Test} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, P.Test) ∞ v)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    Continuous fun α : ℝ => P.total he u v (Complex.exp (α * Complex.I)) x := by
  obtain _ | _ := isEmpty_or_nonempty Y
  · simpa only [total, form, spinor, transition, integral_of_isEmpty] using continuous_const
  · obtain ⟨G, hG⟩ := P.exists_isPhaseFunction he hu (isSmoothFunctionFamily_const hv)
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact (hG.contDiff he contDiff_id (isSmoothFamily_const hx)).continuous

/-- Pairs with the same waves have the same oscillatory integrals for all combinations of the test
functions. -/
theorem integral_cos_eq_of_wave_eq {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r,
      P.wave he u V (s, r) x' = P.wave he u V (s, r) x) (c : ℕ →₀ ℝ) (r : ℝ) :
    ∫ α in Icc (-π) π, Real.cos (c.sum (fun n b => b * P.total he u (V.seq n)
        (Complex.exp (α * Complex.I)) x') + r) =
      ∫ α in Icc (-π) π, Real.cos (c.sum (fun n b => b * P.total he u (V.seq n)
        (Complex.exp (α * Complex.I)) x) + r) := by
  have hc {x} (hx : IsSmoothField x) (n : ℕ) := P.continuous_total_exp he hu (V.contMDiff_seq n) hx
  have hb {x} (hx : IsSmoothField x) (n : ℕ) : ∃ R, ∀ α : ℝ,
      |P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x| ≤ R := by
    have hp : Function.Periodic (fun α : ℝ => P.total he u (V.seq n)
        (Complex.exp (α * Complex.I)) x) (2 * π) := fun α => by
      push_cast
      rw [add_mul, Complex.exp_periodic]
    obtain ⟨R, hR⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne' (hc hx n)).exists_norm_le
    exact ⟨R, fun α => hR _ (mem_range_self α)⟩
  refine integral_cos_eq_of_rational (fun n => (hc hx' n).measurable)
    (fun n => (hc hx n).measurable) (hb hx') (hb hx) (fun c => ?_) c r
  obtain ⟨τ₀, h0, h1⟩ := P.exists_total_curve_eq he hu V c
  refine ⟨τ₀, h0, fun τ hτ r => ?_⟩
  obtain ⟨s, hs, h2⟩ := h1 τ hτ
  simpa only [wave, h2 _ _ hx, h2 _ _ hx'] using h s hs r

/-- **Waves separate the gauge classes.** -/
theorem exists_eq_gaugeField_of_wave_eq {x x' : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hx' : IsSmoothField x') (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r,
      P.wave he u V (s, r) x' = P.wave he u V (s, r) x) :
    ∃ g ∈ gaugeGroup Y, x' = gaugeField he u g x := by
  let T (x : MonopoleFloer.Field Y) : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ → ℝ := Finsupp.linearCombination ℝ fun n α =>
    P.total he u (V.seq n) (Complex.exp (α * Complex.I)) x
  have hT (x c α) : T x c α = c.sum fun n b => b * P.total he u (V.seq n)
      (Complex.exp (α * Complex.I)) x := by
    simp [T, Finsupp.linearCombination_apply, Finsupp.sum]
  have hTc {x} (hx : IsSmoothField x) (c) : Continuous (T x c) := by
    simp only [funext (hT x c), Finsupp.sum]
    exact continuous_finsetSum _ fun n _ => (P.continuous_total_exp he hu (V.contMDiff_seq n)
      hx).const_mul _
  obtain ⟨α, -, hα⟩ := exists_forall_eq_of_integral_cos_eq (hTc hx') (hTc hx) (fun c r => by
    simpa only [hT] using P.integral_cos_eq_of_wave_eq he hu V hx hx' h c r) (α₀ := 0)
      ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩
  refine (P.exists_eq_gaugeField_of_seq he hu V hx hx' (Complex.norm_exp_ofReal_mul_I α)
    fun n => ?_).1
  simpa [hT] using hα (.single n 1)

end FurtherProofs.MonopoleKnot.PhaseAtlas
