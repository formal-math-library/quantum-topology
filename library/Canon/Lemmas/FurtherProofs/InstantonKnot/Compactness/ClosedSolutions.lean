/-
Connections with small self-dual curvature on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.BoundedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ClosedGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuadraticLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.FormMul
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution

/-!
# Limits of connections with small self-dual curvature

On a closed four-manifold let connections with bounded curvature be given, whose self-dual curvature
tends to zero along an ultrafilter.  After gauge transformations they tend uniformly to a solution
of the equation of anti-self-duality.  For this they are brought into harmonic gauge with respect to
one of them.  Then they solve an elliptic equation with a quadratic part, and its solutions are
compact.  The solution may be reducible.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.selfDualCurvature_add_im`: the self-dual curvature
  of a connection changed by the imaginary part of a one-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_subseq_isSolution`: harmonic gauges.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSolution_of_curvature_le`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The self-dual curvature of the sum of a connection and the imaginary part of a one-form. -/
theorem selfDualCurvature_add_im {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {B v : M → FormSpace} (hB : F.IsConnection B) (hv : F.forms.IsSmooth v) (i : Fin 3) (x : M) :
    F.selfDualCurvature
        (fun x => B x + mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x)) i x =
      F.selfDualCurvature B i x + ((∑ k, valueSymbol ℍ[ℝ] k ((F.recentre hB.1).forms.deriv k v x) +
        formMul (v x) (v x)) i.succ).im := by
  have h1 : F.forms.IsDiffAt
      (fun x => mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x)) x :=
    F.isParallel_im.forms.isDiffAt (hv.isDiffAt x)
  have h2 (j k : Fin 4) : F.covExtDeriv B
      (fun x => mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x)) j k x =
        ((F.recentre hB.1).extDeriv v j k x).im := by
    rw [← extDeriv_recentre hB.1]
    exact (F.recentre hB.1).isParallel_im.extDeriv (hv.isDiffAt x)
  have h3 (j k : Fin 4) : ⁅mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x) j,
      mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x) k⁆ = ⁅v x j, v x k⁆.im := by
    show ⁅(v x j).im, (v x k).im⁆ = _
    ext <;> simp [Ring.lie_def] <;> ring
  rw [PiLp.add_apply, MetricBundle.sum_valueSymbol_deriv_succ, formMul_self_succ]
  simp only [selfDualCurvature, PropertyP.selfDual, curvature_add (hB.1.isDiffAt x) h1, h2, h3,
    Quaternion.im_add]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

/-- Connections `A n` in harmonic gauge with respect to `B` whose self-dual curvature tends to zero
have a subsequence which converges uniformly to a solution. -/
theorem exists_subseq_isSolution [Nonempty M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {B : M → FormSpace} (hB : F.IsConnection B) {A a : ℕ → M → FormSpace} {μ : ℕ → ℝ}
    (hμ : ∀ n, μ n ∈ Icc (0 : ℝ) 1) (ha : ∀ n, F.forms.IsSmooth (a n)) (ha1 : ∀ n x, ‖a n x‖ ≤ 1)
    (hA : ∀ n x i, A n x i = B x i + (a n x i).im)
    (hdiv : ∀ n x, (F.recentre hB.1).divergence (a n) x = -(μ n : ℍ[ℝ]) - ∑ i, a n x i * a n x i)
    (hext : ∀ n i j x, (F.recentre hB.1).extDeriv (a n) i j x =
      F.curvature (A n) i j x - F.curvature B i j x - ⁅a n x i, a n x j⁆)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x, ‖F.selfDualCurvature (A n) i x‖ ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X, F.IsSolution 0 X ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, ‖A (φ n) x - X x‖ ≤ ε := by
  obtain ⟨μ₀, -, φ, hφ, hμ₀⟩ := isCompact_Icc.tendsto_subseq hμ
  set κ : M → FormSpace := fun x =>
    WithLp.toLp 2 (Fin.cons (-(μ₀ : ℍ[ℝ])) fun i => -F.selfDualCurvature B i x)
  have hκ : F.values.IsSmooth κ := by
    obtain ⟨L, hL, hL'⟩ := F.exists_isParallel_single
    convert (isSmooth_selfDualCurvature hB.1).neg.sub ((hL.isSmooth F.isSmooth_one).const_smul μ₀)
      using 2 with x
    refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
    · show -(μ₀ : ℍ[ℝ]) = -0 - μ₀ • L 1 0
      simp [hL', ← Quaternion.coe_mul_eq_smul]
    · show -F.selfDualCurvature B i x = -F.selfDualCurvature B i x - μ₀ • L 1 i.succ
      simp [hL']
  have heq (n : ℕ) (x : M) : ∑ k, valueSymbol ℍ[ℝ] k ((F.recentre hB.1).forms.deriv k (a n) x) +
      formMul (a n x) (a n x) - κ x = WithLp.toLp 2 (Fin.cons ((μ₀ : ℍ[ℝ]) - μ n) fun i =>
        F.selfDualCurvature (A n) i x) := by
    refine PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i
    · rw [PiLp.sub_apply, PiLp.add_apply, MetricBundle.sum_valueSymbol_deriv_zero,
        formMul_self_zero, hdiv, sub_add_cancel]
      exact neg_sub_neg _ _
    · rw [PiLp.sub_apply, PiLp.add_apply, MetricBundle.sum_valueSymbol_deriv_succ,
        formMul_self_succ, hext, hext]
      show _ - -F.selfDualCurvature B i x = F.selfDualCurvature (A n) i x
      simp only [selfDualCurvature, PropertyP.selfDual]
      abel
  have hlim : TendstoUniformly (fun n x =>
      ∑ k, valueSymbol ℍ[ℝ] k ((F.recentre hB.1).forms.deriv k (a (φ n)) x) +
        formMul (a (φ n) x) (a (φ n) x)) κ atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hφ.tendsto_atTop.eventually (h (ε / 5) (by positivity)),
      Metric.tendsto_nhds.1 hμ₀ (ε / 5) (by positivity)] with n hn hn' x
    rw [dist_eq_norm', heq]
    refine (PropertyP.norm_le_sum_norm _).trans_lt ?_
    rw [Fin.sum_univ_succ]
    have h1 : ‖(μ₀ : ℍ[ℝ]) - μ (φ n)‖ < ε / 5 := by
      rw [← Quaternion.coe_sub, Quaternion.norm_coe, ← dist_eq_norm']
      exact hn'
    refine (add_lt_add_of_lt_of_le h1 (Finset.sum_le_sum fun i _ => hn i x)).trans ?_
    simp
    linarith
  obtain ⟨ψ, v, hψ, hv, hsol, hlim'⟩ := ((F.recentre hB.1).isParallelSymbol_valueSymbol
    ).exists_subseq_tendstoUniformly isDiracSymbol_valueSymbol
      (F.recentre hB.1).isParallelPairing_formMul (fun n => ha (φ n)) (fun n => ha1 (φ n)) hκ hlim
  have hvF : F.forms.IsSmooth v := hv
  refine ⟨φ ∘ ψ, hφ.comp hψ,
    fun x => B x + mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x),
    ⟨⟨hB.1.add (F.isParallel_im.forms.isSmooth hvF), fun x i => ?_⟩, fun i x => ?_⟩, fun ε hε => ?_⟩
  · show (B x i + (v x i).im).re = 0
    rw [Quaternion.re_add, hB.2, Quaternion.re_im, add_zero]
  · have h1 : (F.selfDualCurvature B i x).re = 0 :=
      (congrArg₂ (· + ·) (re_curvature hB.2 (hB.1.isDiffAt x) _ _)
        (re_curvature hB.2 (hB.1.isDiffAt x) _ _)).trans (add_zero 0)
    refine (add_zero _).trans ((selfDualCurvature_add_im hB hvF i x).trans ?_)
    rw [hsol x]
    show F.selfDualCurvature B i x + (-F.selfDualCurvature B i x).im = 0
    ext <;> simp [h1]
  · filter_upwards [Metric.tendstoUniformly_iff.1 hlim' ε hε] with n hn x
    have h1 : A (φ (ψ n)) x -
        (B x + mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (v x)) =
          mapForm 4 (PropertyP.imaginaryPart : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (a (φ (ψ n)) x - v x) :=
      PiLp.ext fun i => by
        show A (φ (ψ n)) x i - (B x i + (v x i).im) = (a (φ (ψ n)) x i - v x i).im
        rw [hA, Quaternion.im_sub, add_sub_add_left_eq_sub]
    rw [Function.comp_apply, h1]
    refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      ((dist_eq_norm' _ _).symm.trans_le (hn x).le)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (PropertyP.norm_im_le _) 2

/-- **Connections on a closed four-manifold** with bounded curvature and with small self-dual
curvature are close to a solution. -/
theorem exists_isSolution_of_curvature_le [ConnectedSpace M] {T : MetricFrame I M 4}
    (F : QuaternionBundle T)
    {κ : Type*} {l : Ultrafilter κ} {A : κ → M → FormSpace} (hA : ∀ k, F.IsConnection (A k)) {K : ℝ}
    (hK : ∀ᶠ k in l, ∀ i j x, ‖F.curvature (A k) i j x‖ ≤ K)
    (h : ∀ ε > 0, ∀ᶠ k in l, ∀ i x, ‖F.selfDualCurvature (A k) i x‖ ≤ ε) :
    ∃ B, F.IsSolution 0 B ∧ ∀ ε > 0, ∀ᶠ k in l, ∃ g ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform g (A k) x - B x‖ ≤ ε := by
  obtain ⟨C, hC, hT⟩ := T.exists_hasFormBound_four ℍ[ℝ]
  obtain ⟨ε₀, hε₀, hgauge⟩ := exists_harmonicGauge_of_hasFormBound hC hT
    (fun F => F.exists_isLowestEigensection_four) K one_pos
  obtain ⟨s₀, hs₀, hg₀⟩ := F.exists_gauge_of_curvature_le hA hK hε₀
  choose s hs hsg using fun n : ℕ =>
    F.exists_gauge_of_curvature_le hA hK (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  obtain ⟨m, hm, hmK⟩ := (hK.and hs₀).exists
  choose k hk using fun n : ℕ => ((h (1 / (n + 1)) Nat.one_div_pos_of_nat).and
    (hK.and ((eventually_mem_set.2 (hs n)).and hs₀))).exists
  choose g hg hgm using fun n => hg₀ (k n) (hk n).2.2.2 m hmK
  have hgA (n : ℕ) := (hA (k n)).gaugeTransform (hg n)
  have hgK (n : ℕ) (i j : Fin 4) (x : M) :
      ‖F.curvature (F.gaugeTransform (g n) (A (k n))) i j x‖ ≤ K := by
    rw [norm_curvature_gaugeTransform ((hA _).1.isDiffAt x) ((hg n).1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup (hg n) x)]
    exact (hk n).2.1 i j x
  choose u hu a μ hμ ha ha1 hua hdiv hext using fun n =>
    hgauge F _ (A m) (hgA n) (hA m) (hgK n) hm (hgm n)
  have hw (n : ℕ) : g n * u n ∈ F.gaugeGroup := mul_mem (hg n) (hu n)
  simp only [← gaugeTransform_mul (hg _) (hu _)] at hua hext
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, X, hX, hlim⟩ := exists_subseq_isSolution (hA m) hμ ha ha1 hua hdiv hext fun ε hε =>
    (h0.eventually_le_const hε).mono fun n hn i x => by
      rw [selfDualCurvature_gaugeTransform ((hA _).1.isDiffAt x) ((hw n).1.isSmoothAt x)
        (ne_zero_of_mem_gaugeGroup (hw n) x), norm_mul, norm_mul, norm_inv, (hw n).2, inv_one,
        one_mul, mul_one]
      exact ((hk n).1 i x).trans hn
  refine ⟨X, hX, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hlim (ε / 2) (half_pos hε)).and
    ((h0.comp hφ.tendsto_atTop).eventually_le_const (half_pos hε))).exists
  filter_upwards [hs (φ n)] with j hj
  obtain ⟨v, hv, hvA⟩ := hsg (φ n) j hj (k (φ n)) (hk (φ n)).2.2.1
  refine ⟨v * (g (φ n) * u (φ n)), mul_mem hv (hw _), fun x => ?_⟩
  rw [gaugeTransform_mul hv (hw _), ← add_halves ε]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (hn x))
  rw [norm_gaugeTransform_sub_gaugeTransform ((hw _).2 x)]
  exact (hvA x).trans hn'

end FurtherProofs.InstantonKnot.QuaternionBundle
