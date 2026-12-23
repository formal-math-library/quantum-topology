/-
Sections of class L²_1 off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalRellich
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Image
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.LocalJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.LocalJet

/-!
# Sections of class `L²_1` off a thin set

On a Riemannian manifold with an exhaustion, a section that is smooth off a thin set is of class
`L²_1` if it and its covariant derivative are bounded there by a continuous square integrable
function.  Finite sets are thin in dimension at least two.

## Main results

* `FurtherProofs.InstantonKnot.isThin_of_finite`: finite sets.
* `FurtherProofs.InstantonKnot.IsThin.exists_jet`: sections of class `L²_1`.
-/

open Set Module Manifold Filter Topology MeasureTheory
open FurtherProofs.PropertyP (IsExhaustion)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n} {S : Set M}

/-- **Finite sets are thin** in dimension at least two. -/
theorem isThin_of_finite (hE : 2 ≤ finrank ℝ E) (hS : S.Finite) : IsThin T S := by
  refine isThin_of_image (EuclideanSpace ℝ (Fin 0)) (by simpa using hE) hS.isClosed fun x hx =>
    ⟨(S \ {x})ᶜ, (hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp), fun _ => x,
      univ, isOpen_univ, contMDiffOn_const, fun y hy => ⟨0, mem_univ _, ?_⟩⟩
  by_contra h
  exact hy.2 ⟨hy.1, Ne.symm h⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : M → V}

/-- **Sections of class `L²_1` off a thin set.** -/
theorem IsThin.exists_jet (hS : IsThin T S) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ)
    (hu : ∀ x ∉ S, F.IsSmoothAt u x) {b : M → ℝ} (hb : Continuous b) (hb2 : MemLp b 2 T.volume)
    (h0 : ∀ x ∉ S, ‖u x‖ ≤ b x) (h1 : ∀ x ∉ S, ‖F.gradient u x‖ ≤ b x) :
    ∃ J : F.jets, F.jetValue J =ᵐ[T.volume] u ∧ F.jetGradient J =ᵐ[T.volume] F.gradient u := by
  have hS0 : ∀ᵐ x ∂T.volume, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero
  have h2 : F.IsLocalJet u (F.gradient u) := hS.isLocalJet hu fun K hK => by
    obtain ⟨C, hC⟩ := hK.bddAbove_image hb.continuousOn
    have h {a : ℝ} (ha : a ≤ C) : ENNReal.ofReal a ≤ C.toNNReal := ENNReal.ofReal_le_ofReal ha
    refine ⟨C.toNNReal + C.toNNReal, fun x hx hxS => ?_⟩
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero, ← ofReal_norm, ← ofReal_norm]
    exact add_le_add (h ((h0 x hxS).trans (hC ⟨x, hx, rfl⟩)))
      (h ((h1 x hxS).trans (hC ⟨x, hx, rfl⟩)))
  have hm {W : Type _} [NormedAddCommGroup W] {f : M → W}
      (hf : ∀ K : Set M, IsCompact K → AEStronglyMeasurable f (T.volume.restrict K)) :
      AEStronglyMeasurable f T.volume := by
    rw [← Measure.restrict_univ (μ := T.volume), ← iUnion_compactCovering M,
      aestronglyMeasurable_iUnion_iff]
    exact fun k => hf _ (isCompact_compactCovering M k)
  have h3 : MemLp u 2 T.volume := hb2.of_le (hm fun K hK => (h2.memLp hK).1)
    (hS0.mono fun x hx => (h0 x hx).trans (le_abs_self _))
  have h4 : MemLp (F.gradient u) 2 T.volume := hb2.of_le (hm fun K hK => (h2.memLp_deriv hK).1)
    (hS0.mono fun x hx => (h1 x hx).trans (le_abs_self _))
  obtain ⟨ψ, C, hC, -, -, hc, hb, hψ0, hψ1⟩ := hτ.exists_cutoffs
  set P : MetricBundle.JetSpace T V := WithLp.toLp 2 (h3.toLp u, h4.toLp _)
  have hlim := MetricBundle.tendsto_smulJet hc (C := C) (fun k x => ⟨(hb k x).1, fun i =>
    ((hb k x).2 i).trans (div_le_self hC (le_add_of_nonneg_left (Nat.cast_nonneg _)))⟩) (fun x => by
      obtain ⟨N, hN⟩ := exists_nat_gt (τ x)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact hτ.comp_eventuallyEq_one (hψ1 k)
        (hN.trans (by exact_mod_cast Nat.lt_succ_of_le hk))) P
  refine ⟨⟨P, F.compactJets.isClosed_topologicalClosure.mem_of_tendsto hlim
    (Eventually.of_forall fun k => ?_)⟩, h3.coeFn_toLp, h4.coeFn_toLp⟩
  obtain ⟨J, hJ, hJ'⟩ := h2.exists_jet_smul (hc k).contMDiff (hτ.hasCompactSupport_comp (hψ0 k))
  have h5 : MetricBundle.smulJet V (hc k) P = J.1 := by
    refine MetricBundle.jetSpace_ext ?_ ?_
    · filter_upwards [MetricBundle.coeFn_smulJet_fst (hc k) P, h3.coeFn_toLp, hJ] with x h5 h6 h7
      exact h5.trans ((congrArg _ h6).trans h7.symm)
    · filter_upwards [MetricBundle.coeFn_smulJet_snd (hc k) P, h3.coeFn_toLp, h4.coeFn_toLp, hJ']
        with x h5 h6 h7 h8
      refine h5.trans (Eq.trans ?_ h8.symm)
      exact congrArg₂ (fun a b => _ • a + T.tensorDeriv V _ x b) h7 h6
  exact h5 ▸ J.2

end FurtherProofs.InstantonKnot
