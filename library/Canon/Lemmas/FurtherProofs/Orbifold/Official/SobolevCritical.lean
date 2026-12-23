/-
Critical points of a Sobolev class over a closed bifold.
-/
import Canon.Lemmas.FurtherProofs.Excision.SobolevGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.GradientLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SliceLimits

/-!
# Critical connections of class `L²_k`

Over a closed bifold of dimension three let smooth connections converge in `L²_k`, for a `k ≥ 3`.
If the gradient of the perturbed Chern-Simons functional tends to zero in `L²` along them, then a
gauge transformation of determinant one carries their limit to a smooth critical connection.
Conversely the gradients tend to zero if the limit is a smooth critical connection.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isGaugeTransformation_mem_criticalForms`
* `FurtherProofs.Orbifold.Official.tendsto_vectorField_of_mem_criticalForms`
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory InstantonWeb GaugeAnalysis
open FarTopology.Excision (IsGaugeTransformation)
open FarTopology.Excision.ParallelFrame (conjTurn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} (π : InstantonWeb.Perturbation A U w)
  (L : SpinLift P (U \ (S ∪ w))) {k : ℕ} (hk : 3 ≤ k) {β : ℕ → FrameOneForm A} {B : FrameOneForm A}
  (h : P.IsConnectionLimit k β B)

include ho hA hk h

/-- **Connections of class `L²_k` whose gradient is zero** have a smooth transform. -/
theorem exists_isGaugeTransformation_mem_criticalForms [ConnectedSpace M]
    (h0 : ∀ i C, IsCompact C → C ⊆ A.domain i → Tendsto (fun m =>
      eLpNorm (vectorField g π L (β m) i) 2 (volume.restrict C)) atTop (𝓝 0)) :
    ∃ C ∈ criticalForms g π L, ∃ q, IsGaugeTransformation P q ∧
      Carries (fun i x => conjTurn (q i x)) B C := by
  have : ConnectedSpace (Bifold A) := ‹ConnectedSpace M›
  have hD := h.isConnection 0
  obtain ⟨V, -, hV⟩ := exists_isSmoothTerm g ho hA π L hD
  obtain ⟨X, u, hX, hu⟩ := V.exists_isWeakGauge
    (fun m => isConnection_toForm g ho hA hD (isOneForm_sub (h.isConnection m) hD))
      (fun ε hε => eventually_orderSize_toForm_le g ho hA hD hk h hε)
        ((tendsto_lintegral_gradient_iff g ho hA hD hV h.isConnection).2 h0)
          fun ε hε => eventually_norm_toForm_sub_le g ho hA hD hk h hε
  have hC := isConnection_add hD (isOneForm_ofForm g ho hA hD hX.1.1)
  have h1 : toForm g hA (β 0 + ofForm g hA P X - β 0) = X := by
    rw [add_sub_cancel_left, toForm_ofForm g hA P hX.1.2]
  rw [← h1] at hX hu
  exact ⟨_, (isCritical_toForm_iff g ho hA hD hV hC).1 hX, exists_isGaugeTransformation g ho hA hD
    hC h.isConnection (fun i K hK hKc =>
      tendstoUniformlyOn_of_isConnectionLimit g ho hA hk h hK hKc) hu⟩

/-- **Gradients tend to zero** along the smooth connections which tend to a critical connection. -/
theorem tendsto_vectorField_of_mem_criticalForms (hB : B ∈ criticalForms g π L) (i : A.Index)
    {C : Set (Coord 3)} (hC : IsCompact C) (hCi : C ⊆ A.domain i) : Tendsto (fun m =>
      eLpNorm (vectorField g π L (β m) i) 2 (volume.restrict C)) atTop (𝓝 0) := by
  obtain ⟨V, -, hV⟩ := exists_isSmoothTerm g ho hA π L hB.1
  refine (tendsto_lintegral_gradient_iff g ho hA hB.1 hV h.isConnection).1 ?_ i C hC hCi
  have ha (m : ℕ) := isConnection_toForm g ho hA hB.1 (isOneForm_sub (h.isConnection m) hB.1)
  have hz : toForm g hA (B - B) = 0 := by rw [toForm_sub, sub_self]
  have h0 := (isCritical_toForm_iff g ho hA hB.1 hV hB.1).2 hB
  rw [hz] at h0
  have h1 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ x,
      (quaternionBundle g ho hA hB.1).forms.orderSize 1 (toForm g hA (β m - B)) x ≤
        ENNReal.ofReal ε :=
    MetricBundle.eventually_orderSize_one_le (fun m => (ha m).1)
      (fun ε hε => eventually_orderSize_toForm_le g ho hA hB.1 hk h hε) (fun x =>
        Metric.tendsto_nhds.2 fun ε hε => (eventually_norm_toForm_sub_le g ho hA hB.1 hk h
          (half_pos hε)).mono fun m hm => by
            rw [hz] at hm
            exact (dist_eq_norm _ _).trans_lt ((hm x).trans_lt (half_lt_self hε))) hε
  have h2 : Tendsto (fun m => ⨆ x, ‖V.gradient (toForm g hA (β m - B)) x‖ₑ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨δ, hδ, hVδ⟩ := V.exists_norm_gradient_sub_le 0 (ε := r) (by exact_mod_cast hr)
    filter_upwards [h1 hδ] with m hm
    refine iSup_le fun x => le_trans ?_ hrε.le
    have h2 := hVδ 0 _ h0.1 (ha m) (by simp) (by simpa using hm) x
    rw [(V.isCritical_iff.1 h0).2 x, sub_zero] at h2
    exact enorm_le_coe.2 h2
  have h3 := ENNReal.Tendsto.mul_const (b := (metricFrame g ho hA).volume univ)
    (ENNReal.Tendsto.pow (n := 2) h2) (.inr (by finiteness))
  rw [zero_pow two_ne_zero, zero_mul] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun m =>
    (lintegral_mono fun x => pow_le_pow_left' (le_iSup (fun x => ‖V.gradient _ x‖ₑ) x) 2).trans_eq
      (lintegral_const _)

end FurtherProofs.Orbifold.Official
