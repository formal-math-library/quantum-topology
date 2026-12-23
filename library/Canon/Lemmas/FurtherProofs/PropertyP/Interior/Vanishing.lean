/-
Families bounded in every order which tend to zero in square mean do so with all derivatives.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Compactness
import Canon.Lemmas.Analysis.DiracBootstrap.Quadratic

/-!
# Bounds of every order for linear equations, and convergence with all derivatives

A sequence of smooth functions which is bounded in every local Sobolev norm and tends to zero in
square mean on compact sets tends to zero with all derivatives.  Solutions of a linear equation of
Dirac type in dimension four are bounded in every order if the coefficients are and the solutions
are bounded in square mean.

## Main results

* `FurtherProofs.PropertyP.Interior.tendsto_iteratedFDeriv_zero`: convergence with all
  derivatives.
* `FurtherProofs.PropertyP.Interior.isBddSobolev_of_linear`: the bounds of every order.
-/

open MeasureTheory Module Filter Topology Metric Set DiracSystem
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Interior

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F F₁ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {α β ι : Type*} [Fintype ι] {b : Basis ι ℝ E} {U : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- A subfamily of a bounded family is bounded. -/
theorem isBddSobolev_comp {k : ℕ} {u : α → E → F} (h : IsBddSobolev μ b U k u) (φ : β → α) :
    IsBddSobolev μ b U k fun n => u (φ n) := by
  induction k generalizing u with
  | zero =>
    exact ⟨fun n => h.1 _, fun n => h.2.1 _, fun K hK hKU =>
      (h.2.2 K hK hKU).imp fun C hC n => hC _⟩
  | succ k ih =>
    exact ⟨⟨fun n => h.1.1 _, fun n => h.1.2.1 _, fun K hK hKU =>
      (h.1.2.2 K hK hKU).imp fun C hC n => hC _⟩, fun i => ih (h.2 i)⟩

/-- **Convergence with all derivatives.**  A sequence which is bounded in every order and tends to
zero in square mean on compact sets tends to zero with all derivatives. -/
theorem tendsto_iteratedFDeriv_zero (hU : IsOpen U) {r : ℕ → E → F}
    (h : ∀ k, IsBddSobolev μ b U k r)
    (h0 : ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => ∫ x in K, ‖r n x‖ ^ 2 ∂μ) atTop (𝓝 0))
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {x : ℕ → E} (hx : ∀ n, x n ∈ K) (k : ℕ) :
    Tendsto (fun n => iteratedFDeriv ℝ k (r n) (x n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨y, hy, φ, hφ, hxy⟩ := hK.tendsto_subseq fun n => hx (ns n)
  obtain ⟨ρ, hρ, hρU⟩ := isOpen_iff.1 hU y (hKU hy)
  obtain ⟨ψ, w, hψ, hw, hw0, hwk⟩ := exists_subseq_tendsto_of_isBddSobolev (b := b) hU
    (fun k => isBddSobolev_comp (h k) fun n => ns (φ n)) isOpen_ball (convex_ball y ρ) hρU
  have hsub : Tendsto (fun n => ns (φ (ψ n))) atTop atTop :=
    hns.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hwz : ∀ z ∈ ball y ρ, w z = 0 := fun z hz => by
    by_contra hne
    have hpos : 0 < ‖w z‖ := norm_pos_iff.2 hne
    obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, closedBall z δ ⊆ ball y ρ ∩ {t | ‖w z‖ / 2 < ‖w t‖} := by
      refine nhds_basis_closedBall.mem_iff.1 (inter_mem (isOpen_ball.mem_nhds hz) ?_)
      exact (hw.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm.eventually
        (lt_mem_nhds (half_lt_self hpos))
    have hcz := isCompact_closedBall z δ
    have hun := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hcz).1
      (hw0.mono (hδs.trans inter_subset_left))
    have hev : ∀ᶠ n in atTop, (‖w z‖ / 4) ^ 2 * μ.real (closedBall z δ) ≤
        ∫ t in closedBall z δ, ‖r (ns (φ (ψ n))) t‖ ^ 2 ∂μ := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hun (‖w z‖ / 4) (by positivity)] with n hn
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const (hs := hcz.measure_lt_top.ne))
        (integrableOn_norm_pow (((h 0).contDiffOn _).continuousOn) 2 hcz
          ((hδs.trans inter_subset_left).trans hρU)) hcz.measurableSet fun t ht => ?_
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h1 := hn t ht
      have h2 : ‖w z‖ / 2 < ‖w t‖ := (hδs ht).2
      rw [dist_eq_norm] at h1
      have h3 := norm_sub_norm_le (w t) (r (ns (φ (ψ n))) t)
      linarith
    have hlim := ge_of_tendsto ((h0 _ hcz ((hδs.trans inter_subset_left).trans hρU)).comp hsub) hev
    have hvol : 0 < μ.real (closedBall z δ) :=
      ENNReal.toReal_pos (measure_closedBall_pos μ z hδ).ne' hcz.measure_lt_top.ne
    have : 0 < (‖w z‖ / 4) ^ 2 * μ.real (closedBall z δ) := by positivity
    linarith
  refine ⟨fun n => φ (ψ n), ?_⟩
  have hyb : y ∈ ball y ρ := mem_ball_self hρ
  have hzero : iteratedFDeriv ℝ k w y = 0 := by
    have h1 : w =ᶠ[𝓝 y] fun _ => 0 := eventually_of_mem (isOpen_ball.mem_nhds hyb) hwz
    rw [(h1.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
    simp
  rw [← hzero]
  refine (hwk k).tendsto_comp ?_ hyb (tendsto_nhdsWithin_iff.2
    ⟨hxy.comp hψ.tendsto_atTop, ?_⟩)
  · exact ((hw.contDiffAt (isOpen_ball.mem_nhds hyb)).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)).continuousWithinAt
  · exact (hxy.comp hψ.tendsto_atTop).eventually (isOpen_ball.mem_nhds hyb)

variable {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ}

/-- **Bounds of every order for a linear equation** whose coefficients are bounded in every order,
in dimension four. -/
theorem isBddSobolev_of_linear (h : IsDiracSystemOn b a g U) (hE : finrank ℝ E = 4)
    {v : α → E → F₁} {w R : α → E → F} (hv : ∀ k, IsBddSobolev μ b U k v)
    (hR : ∀ k, IsBddSobolev μ b U k R) (hw : IsBddSobolev μ b U 0 w) {c : E → F →L[ℝ] F}
    (hc : ContDiffOn ℝ ∞ c U) {B : E → F₁ →L[ℝ] F →L[ℝ] F} (hB : ContDiffOn ℝ ∞ B U)
    (heq : ∀ n, ∀ x ∈ U, applySystem b a (w n) x = R n x + c x (w n x) + B x (v n x) (w n x))
    (k : ℕ) : IsBddSobolev μ b U k w := by
  induction k with
  | zero => exact hw
  | succ k ih =>
    exact h.isBddSobolev_of_equation hE ((hv 2).isLocBdd_eight h.isOpen hE) (hv (k + 1)) ih
      ((hR k).add h.isOpen (ih.clm_apply h.isOpen hc)) hB heq

end FurtherProofs.PropertyP.Interior
