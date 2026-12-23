/-
Spaces of integrable quadratic differentials with small tails are finite-dimensional.
-/
import Canon.Lemmas.Kleinian.PoincareSeries.LocalDefect
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite dimension of integrable quadratic differentials

A space of holomorphic functions on an open set is finite-dimensional when, for the mass on one
domain, each of its members is bounded on compact sets and has at least half of its mass on one
compact set.  Indeed the members with zeros of high order at the centres of finitely many discs
covering that set are too small there, by the Schwarz lemma, to have any mass at all.  For the
automorphic forms of weight four of a Kleinian group of finite type the first hypothesis comes
from finitely many translates of a fundamental domain and the second from the cusps.

## Main results

* `Kleinian.QuadraticDifferential.finiteDimensional_of_bound_of_tail`: the criterion.
* `Kleinian.QuadraticDifferential.exists_bound_of_local_mass`: its hypothesis of bounds.
-/

open MeasureTheory Metric Set Filter Topology Asymptotics
open Kleinian.PoincareSeries
open scoped Real

noncomputable section

namespace Kleinian.QuadraticDifferential

/-- A function whose derivatives of order at most `n` vanish at a point is smaller near it than
the `n`-th power of the distance. -/
theorem isLittleO_of_iteratedDeriv_eq_zero {f : ℂ → ℂ} {c : ℂ} {n : ℕ} (hf : AnalyticAt ℂ f c)
    (h : ∀ j < n + 1, iteratedDeriv j f c = 0) :
    f =o[𝓝 c] fun w => ‖w - c‖ ^ n := by
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt hf).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).2 h)
  refine IsLittleO.congr' ?_ (EventuallyEq.symm he) EventuallyEq.rfl
  have h1 : (fun w => (w - c) ^ (n + 1)) =o[𝓝 c] fun w => ‖w - c‖ ^ n := by
    have := ((isLittleO_pow_pow (𝕜 := ℂ) (Nat.lt_succ_self n)).comp_tendsto
      (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 c)))).norm_right
    simpa [Function.comp_def, norm_pow] using this
  simpa [smul_eq_mul] using h1.mul_isBigO (hg.continuousAt.tendsto.isBigO_one ℝ)

/-- **The criterion for finite dimension.**  Bounds on compact sets by the mass on `D`, and one
compact set outside which each member keeps at most half of that mass, force finite dimension. -/
theorem finiteDimensional_of_bound_of_tail {Ω D : Set ℂ} (V : Submodule ℂ (ℂ → ℂ))
    (hΩ : IsOpen Ω) (hol : ∀ φ ∈ V, DifferentiableOn ℂ φ Ω)
    (hint : ∀ φ ∈ V, IntegrableOn (fun z => ‖φ z‖) D)
    (hbound : ∀ K ⊆ Ω, IsCompact K → ∃ A, ∀ φ ∈ V, ∀ z ∈ K, ‖φ z‖ ≤ A * mass φ D)
    {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K)
    (htail : ∀ φ ∈ V, mass φ (D \ K) ≤ mass φ D / 2)
    (hzero : ∀ φ ∈ V, mass φ D = 0 → φ = 0) :
    FiniteDimensional ℂ V := by
  choose! ρ hρ hρΩ using fun c (hc : c ∈ K) => Metric.nhds_basis_closedBall.mem_iff.1
    (hΩ.mem_nhds (hKΩ hc))
  obtain ⟨S, hSK, hSfin, hcov⟩ := hK.elim_finite_subcover_image (b := K)
    (c := fun c => ball c (ρ c / 2)) (fun c _ => isOpen_ball)
    fun z hz => mem_biUnion hz (mem_ball_self (half_pos (hρ z hz)))
  obtain ⟨A₀, hA₀⟩ := hbound (⋃ c ∈ S, closedBall c (ρ c))
    (iUnion₂_subset fun c hc => hρΩ c (hSK hc))
    (hSfin.isCompact_biUnion fun c _ => isCompact_closedBall _ _)
  set A := max A₀ 0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < 1 / (4 * (A * volume.real K + 1)) by
      have := mul_nonneg (le_max_right A₀ 0) (measureReal_nonneg (μ := volume) (s := K))
      positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have := hSfin.fintype
  have hana : ∀ φ ∈ V, ∀ c ∈ S, AnalyticAt ℂ φ c := fun φ hφ c hc =>
    (hol φ hφ).analyticAt (hΩ.mem_nhds (hKΩ (hSK hc)))
  let L : V →ₗ[ℂ] S × Fin (n + 1) → ℂ :=
    { toFun := fun φ p => iteratedDeriv p.2 (φ : ℂ → ℂ) p.1
      map_add' := fun φ ψ => funext fun p => iteratedDeriv_add
        (hana _ φ.2 _ p.1.2).contDiffAt (hana _ ψ.2 _ p.1.2).contDiffAt
      map_smul' := fun a φ => funext fun p => iteratedDeriv_const_mul_field a (φ : ℂ → ℂ) }
  refine FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.1 ?_)
  refine (LinearMap.ker_eq_bot').2 fun φ hφ => Subtype.ext (hzero _ φ.2 ?_)
  set f : ℂ → ℂ := (φ : ℂ → ℂ)
  set m := mass f D
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hf0 : ∀ c ∈ S, ∀ j < n + 1, iteratedDeriv j f c = 0 := fun c hc j hj =>
    congrFun hφ (⟨c, hc⟩, ⟨j, hj⟩)
  have hsmall : ∀ z ∈ K, ‖f z‖ ≤ A * m * (1 / 2) ^ n := fun z hz => by
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hz)
    have hc0 : f c = 0 := by simpa using hf0 c hc 0 n.succ_pos
    have hmaps : MapsTo f (ball c (ρ c)) (closedBall (f c) (A * m)) := fun w hw => by
      rw [hc0, mem_closedBall_zero_iff]
      exact (hA₀ f φ.2 w (mem_biUnion hc (ball_subset_closedBall hw))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
    have hρc := hρ c (hSK hc)
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      ((hol f φ.2).mono (ball_subset_closedBall.trans (hρΩ c (hSK hc)))) hmaps
      (n := n) (by simpa [hc0] using isLittleO_of_iteratedDeriv_eq_zero (hana f φ.2 c hc) (hf0 c hc))
      (ball_subset_ball (half_le_self hρc.le) hzc)
    rw [hc0, dist_zero_right] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (le_max_right _ _) hm))
    have h1 : dist z c / ρ c ≤ 1 / 2 := by
      rw [div_le_iff₀ hρc]; linarith [mem_ball.1 hzc]
    exact (pow_le_pow_left₀ (by positivity) h1 _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ)
  have hin : mass f (D ∩ K) ≤ A * m * (1 / 2) ^ n * volume.real K := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := A * m * (1 / 2) ^ n)
      (measure_lt_top_of_subset inter_subset_right hK.measure_ne_top) fun z hz => ?_).trans ?_
    · rw [norm_norm]
      exact hsmall z hz.2
    · exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right hK.measure_ne_top)
        (mul_nonneg (mul_nonneg (le_max_right _ _) hm) (by positivity))
  have hsplit : mass f (D ∩ K) + mass f (D \ K) = m :=
    integral_inter_add_sdiff hK.measurableSet (hint f φ.2)
  have hAv := mul_nonneg (le_max_right A₀ 0) (measureReal_nonneg (μ := volume) (s := K))
  rw [lt_div_iff₀ (by positivity)] at hn
  have hkey : mass f (D ∩ K) ≤ m / 4 := by
    refine hin.trans ?_
    have h2 : (1 / 2 : ℝ) ^ n * (A * volume.real K) ≤ 1 / 4 := by
      nlinarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n]
    nlinarith [mul_le_mul_of_nonneg_left h2 hm]
  linarith [htail f φ.2]

/-- Bounds on compact sets follow from bounds of the masses on small discs by the mass on `D`,
which invariance gives from finitely many translates of `D`. -/
theorem exists_bound_of_local_mass {Ω D : Set ℂ} (V : Submodule ℂ (ℂ → ℂ))
    (hol : ∀ φ ∈ V, DifferentiableOn ℂ φ Ω)
    (hloc : ∀ c ∈ Ω, ∃ r > 0, closedBall c r ⊆ Ω ∧
      ∃ C, ∀ φ ∈ V, mass φ (ball c r) ≤ C * mass φ D)
    {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ A, ∀ φ ∈ V, ∀ z ∈ K, ‖φ z‖ ≤ A * mass φ D := by
  choose! r hr hrΩ C hC using hloc
  obtain ⟨S, hSK, hSfin, hcov⟩ := hK.elim_finite_subcover_image (b := K)
    (c := fun c => ball c (r c / 2)) (fun c _ => isOpen_ball)
    fun z hz => mem_biUnion hz (mem_ball_self (half_pos (hr z (hKΩ hz))))
  refine ⟨∑ c ∈ hSfin.toFinset, max (C c) 0 / (π * (r c / 2) ^ 2), fun φ hφ z hz => ?_⟩
  obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (hcov hz)
  have hrc := half_pos (hr c (hKΩ (hSK hc)))
  have hsub : closedBall z (r c / 2) ⊆ closedBall c (r c) :=
    closedBall_subset_closedBall' (by linarith [mem_ball.1 hzc])
  have h := (mul_norm_le_setIntegral_norm
    ((hol φ hφ).mono (hsub.trans (hrΩ c (hKΩ (hSK hc))))) hrc).trans
    ((setIntegral_mono_set (((hol φ hφ).continuousOn.mono (hrΩ c (hKΩ (hSK hc)))).norm
      |>.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall)
      (ae_of_all _ fun _ => norm_nonneg _)
      (ball_subset_ball' (by linarith [mem_ball.1 hzc])).eventuallyLE).trans
      ((hC c (hKΩ (hSK hc)) φ hφ).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0)
        (integral_nonneg fun _ => norm_nonneg _))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun c => max (C c) 0 / (π * (r c / 2) ^ 2)) (fun c _ => div_nonneg (le_max_right _ _)
      (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
    (hSfin.mem_toFinset.2 hc)) (integral_nonneg fun _ => norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos Real.pi_pos (pow_pos hrc 2)), mul_comm]
  exact h

end Kleinian.QuadraticDifferential
