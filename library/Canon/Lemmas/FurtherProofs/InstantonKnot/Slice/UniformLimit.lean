/-
Limits of solutions of the perturbed equation of anti-self-duality, modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LimitSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Minimiser
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.TestSections

/-!
# Limits of solutions are solutions

Connections solve the perturbed equation of anti-self-duality on larger and larger compact sets.
Modulo gauge transformations they converge to a connection, uniformly on compact sets.  Then the
limit solves the equation.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsLimitSolution.isSolution`: smooth connections which
  solve the equation as limits of connections.
* `FurtherProofs.InstantonKnot.Perturbation.isSolution_of_forall_norm_sub_le`: limits modulo gauge
  transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (ConvergesLocally FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {B : M → FormSpace}

/-- **Smooth limits of approximate solutions** are solutions. -/
theorem IsLimitSolution.isSolution (h : P.IsLimitSolution B) (hB : F.IsConnection B) :
    F.IsSolution P.toFun B := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨κ, hκ, hκB⟩ := h
  have h1 := hκ.ae_eq (isTerm_toFun hB)
  have h2 := (QuaternionBundle.isWeakTransform_one (F := F) (A := B) (b₀ := 0) MemLp.zero
    fun _ _ => rfl).isWeakGauge
  simp only [Pi.zero_apply, add_zero] at h2
  have h3 := QuaternionBundle.IsWeakGauge.isWeakSolution (b := 0) hκB hB (fun _ _ => rfl)
    (by simpa using h2)
  have h4 : F.values.IsSmooth (P.equation B) :=
    (QuaternionBundle.isSmooth_selfDualCurvature hB.1).add (P.isSmooth hB)
  have h5 : ∀ᵐ x ∂T.volume, x ∈ univ → P.equation B x = 0 := by
    refine MetricBundle.ae_eq_zero_of_integral_inner (F := F.values) isOpen_univ
      ((locallyIntegrable_iff.2 fun K hK => memLp_one_iff_integrable.1
        (h4.memLp_restrict 1 hK)).locallyIntegrableOn _) fun ψ hψ hc _ => ?_
    rw [← neg_eq_zero, ← integral_neg]
    refine Eq.trans (integral_congr_ae ?_) ((h3 ψ hψ hc).trans ?_)
    · filter_upwards [h1] with x hx
      rw [← inner_neg_left]
      congr 1
      ext i : 1
      simp [Perturbation.equation, hx, sub_eq_add_neg, add_comm]
    · simp
  exact isSolution_iff.2 ⟨hB, funext fun x => MetricBundle.eqOn_of_ae_eq isOpen_univ
    (fun x _ => h4.isSmoothAt x) (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x) h5
      (mem_univ x)⟩

/-- **Limits of solutions**, uniform on compact sets and modulo gauge transformations, are
solutions. -/
theorem isSolution_of_forall_norm_sub_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {A : ι → M → FormSpace} (hB : F.IsConnection B) (hA : ∀ i, F.IsConnection (A i))
    (hA0 : ∀ K, IsCompact K → ∀ᶠ i in l, ∀ x ∈ K, P.equation (A i) x = 0)
    (hAB : ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup, ∀ x ∈ K,
      ‖F.gaugeTransform g (A i) x - B x‖ ≤ δ) : F.IsSolution P.toFun B := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let S := CompactExhaustion.choice M
  have h1 (m : ℕ) : ∃ a, F.IsConnection a ∧ ∀ x ∈ S m, P.equation a x = 0 ∧
      ‖a x - B x‖ ≤ 1 / (m + 1) := by
    obtain ⟨i, h0, g, hg, h⟩ := ((hA0 _ (S.isCompact m)).and
      (hAB _ (S.isCompact m) (1 / (m + 1)) (by positivity))).exists
    refine ⟨_, (hA i).gaugeTransform hg, fun x hx => ⟨?_, h x hx⟩⟩
    rw [← norm_eq_zero, P.norm_equation_gaugeTransform (hA i) hg, h0 x hx, norm_zero]
  choose a ha h1 using h1
  have h2 (K : Set M) (hK : IsCompact K) : ∀ᶠ m in atTop, K ⊆ S m := by
    obtain ⟨n, hn⟩ := S.exists_superset_of_isCompact hK
    filter_upwards [eventually_ge_atTop n] with m hm using hn.trans (S.subset hm)
  refine IsLimitSolution.isSolution (isLimitSolution_of_convergesLocally ha (fun K hK =>
    ⟨fun m => (ha m).1.memLp_restrict 2 hK, hB.1.memLp_restrict 2 hK, ?_⟩) fun K hK =>
      ⟨fun m => ?_, MemLp.zero, ?_⟩) hB
  · have h3 : Tendsto (fun m : ℕ => T.volume.restrict K univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
        ENNReal.ofReal (1 / (m + 1))) atTop (𝓝 0) := by
      have h4 : T.volume.restrict K univ ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by simp) (by simpa using hK.measure_lt_top.ne)
      have h5 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) (.inr h4)
      rwa [ENNReal.ofReal_zero, mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
      (.of_forall fun _ => zero_le) ((h2 K hK).mono fun m hm => ?_)
    exact eLpNorm_le_of_ae_bound ((ae_restrict_mem hK.measurableSet).mono fun x hx =>
      (h1 m x (hm hx)).2)
  · exact ((QuaternionBundle.isSmooth_selfDualCurvature (ha m).1).add
      (P.isSmooth (ha m))).memLp_restrict 1 hK
  · refine tendsto_const_nhds.congr' ((h2 K hK).mono fun m hm => ?_)
    refine (eLpNorm_zero (α := M) (ε := FormSpace)).symm.trans (eLpNorm_congr_ae
      ((ae_restrict_mem hK.measurableSet).mono fun x hx => ?_))
    exact ((sub_zero _).trans (h1 m x (hm hx)).1).symm

end FurtherProofs.InstantonKnot.Perturbation
