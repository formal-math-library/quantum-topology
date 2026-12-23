/-
Connections whose gradients tend to zero, on a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.BoundedCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CriticalLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HarmonicGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound

/-!
# Nearly critical connections are near critical ones

On a closed three-manifold let connections be given for which the gradient of the perturbed
Chern-Simons function tends to zero uniformly along an ultrafilter.  Then they tend to a critical
connection after gauge transformations.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isCritical`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

open QuaternionBundle in
/-- **Connections whose gradients tend to zero tend to a critical connection.** -/
theorem SliceTerm.exists_isCritical (S : SliceTerm F) [ConnectedSpace N] {κ : Type*}
    {l : Ultrafilter κ} {B : κ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : ∀ k, F.IsConnection (B k))
    (h : ∀ ε > 0, ∀ᶠ k in l, ∀ x, ‖S.gradient (B k) x‖ ≤ ε) : ∃ X, S.IsCritical X ∧
      ∀ ε > 0, ∀ᶠ k in l, ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g (B k) x - X x‖ ≤ ε := by
  set K : ℝ := 1 + S.bound
  have hK : ∀ᶠ k in l, ∀ i j x, ‖F.curvature (B k) i j x‖ ≤ K := (h 1 one_pos).mono
    fun k hk i j x => (S.norm_curvature_le (hB k) i j x).trans (add_le_add_left (hk x) _)
  obtain ⟨ε₀, hε₀, hharm⟩ := exists_harmonicGauge T K
  have hs (n : ℕ) : ∃ s ∈ l, ∀ k ∈ s, ∀ m ∈ s, ∃ g ∈ F.gaugeGroup,
      ∀ x, ‖F.gaugeTransform g (B k) x - B m x‖ ≤ 1 / ((n : ℝ) + 1) :=
    F.exists_gauge_of_curvature_le hB hK (by positivity)
  choose s hs hsg using hs
  obtain ⟨s₀, hs₀, hs₀g⟩ := F.exists_gauge_of_curvature_le hB hK hε₀
  obtain ⟨m, hm, hmK⟩ := (hK.and hs₀).exists
  have hk (n : ℕ) := (((h (1 / ((n : ℝ) + 1)) (by positivity)).and hK).and
    ((eventually_mem_set.2 (hs n)).and (eventually_mem_set.2 hs₀))).exists
  choose k hk using hk
  choose g hg hgB using fun n => hs₀g (k n) (hk n).2.2 m hmK
  have hgA (n : ℕ) := (hB (k n)).gaugeTransform (hg n)
  have hgK (n : ℕ) (i j : Fin 3) (x : N) :
      ‖F.curvature (F.gaugeTransform (g n) (B (k n))) i j x‖ ≤ K := by
    rw [norm_curvature_gaugeTransform ((hB _).1.isDiffAt x) ((hg n).1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup (hg n) x)]
    exact (hk n).1.2 i j x
  choose u hu a μ hμ ha ha1 hAa hdiv hcurl using fun n =>
    hharm F _ (B m) (hgA n) (hB m) (hgK n) hm (hgB n)
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hAK (n : ℕ) (i j : Fin 3) (x : N) :
      ‖F.curvature (F.gaugeTransform (u n) (F.gaugeTransform (g n) (B (k n)))) i j x‖ ≤ K := by
    rw [norm_curvature_gaugeTransform ((hgA n).1.isDiffAt x) ((hu n).1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup (hu n) x)]
    exact hgK n i j x
  obtain ⟨φ, hφ, X, hX, hlim⟩ := S.exists_subseq_isCritical (hB m) hm hμ
    (fun n => (hgA n).gaugeTransform (hu n)) hAK ha ha1 hAa hdiv hcurl fun ε hε =>
      (h0.eventually_le_const hε).mono fun n hn x => by
        rw [S.norm_gradient_gaugeTransform (hgA n) (hu n),
          S.norm_gradient_gaugeTransform (hB _) (hg n)]
        exact ((hk n).1.1 x).trans hn
  refine ⟨X, hX, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hlim (ε / 2) (half_pos hε)).and
    ((h0.comp hφ.tendsto_atTop).eventually_le_const (half_pos hε))).exists
  filter_upwards [hs (φ n)] with j hj
  obtain ⟨v, hv, hvB⟩ := hsg (φ n) j hj (k (φ n)) (hk (φ n)).2.1
  refine ⟨v * (g (φ n) * u (φ n)), mul_mem hv (mul_mem (hg _) (hu _)), fun x => ?_⟩
  rw [gaugeTransform_mul hv (mul_mem (hg _) (hu _)), gaugeTransform_mul (hg _) (hu _),
    ← add_halves ε]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (hn x))
  rw [norm_gaugeTransform_sub_gaugeTransform ((hu _).2 x),
    norm_gaugeTransform_sub_gaugeTransform ((hg _).2 x)]
  exact (hvB x).trans hn'

end FurtherProofs.InstantonKnot
