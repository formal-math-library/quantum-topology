/-
A tame perturbation is a smooth map from pairs of class `L²_2` on a cylinder to values of class
`L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Cutoffs
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineMap

/-!
# Tame perturbations on a cylinder

Let `b` be a smooth path of pairs which is constant for large and for small times.  A tame
perturbation acts on the slices of the pairs on the cylinder, and the difference of its values near
`b` and at `b` is a smooth map from the sections of class `L²_2` to those of class `L²_1`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_contDiff_cylinder`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot.MetricBundle

/-- Limits in square mean of functions which do not change from some index on at each point. -/
private theorem ae_eq_of_tendsto {X W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup W] {f : ℕ → Lp W 2 μ} {g : Lp W 2 μ} (h : Tendsto f atTop (𝓝 g))
    {F : ℕ → X → W} {G : X → W} (hF : ∀ m, f m =ᵐ[μ] F m) (hG : ∀ x, ∀ᶠ m in atTop, F m x = G x) :
    g =ᵐ[μ] G := by
  obtain ⟨n, hn, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.2 hF] with x hx h1
  refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
  filter_upwards [hn.tendsto_atTop.eventually (hG x)] with m hm
  rw [h1, hm]

variable (D : SliceDatum) {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {b : ℝ → MonopoleFloer.Field D.Slice}

/-- The smooth map, on smooth pairs with compact support. -/
private theorem exists_contDiff_testJet (hq : IsTame D.isLocalFrameOn D.field q)
    (hb : IsSmoothFamily b) (h₁ : EventuallyConst b atTop) (h₂ : EventuallyConst b atBot) :
    ∃ N : D.spinc.pairs.secondJets → D.spinc.targets.jets, ContDiff ℝ ∞ N ∧
      ∀ v, N (D.spinc.pairs.testJet v) =
        D.pathJet (IsSmoothMap.onLine hq.smooth ⟨b, hb⟩ Fin.elim0 (D.slicePaths v)) := by
  refine D.exists_lineNorm_le_norm_testJet.elim fun C hC =>
    (D.exists_norm_pathJet_le one_le_two).elim fun C' hC' => ?_
  have h0 (z : ℝ → MonopoleFloer.Field D.Slice) : 0 ≤ lineNorm D.frame 2 z := Real.sqrt_nonneg _
  have h := exists_contDiff_line (V := D.spinc.pairs.testSections)
    (X := D.spinc.pairs.secondJets) (Z := D.spinc.targets.jets) (z₀ := ⟨b, hb⟩) (C := max C C') hq
    le_rfl h₁ h₂ D.spinc.pairs.denseRange_testJet (R := D.slicePaths) (T := D.pathJet)
    (fun v => (hC v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    fun w => (hC' w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (h0 _))
  refine h.imp fun N hN => ⟨hN.1, fun v => ?_⟩
  refine Eq.trans (iteratedFDeriv_zero_apply _).symm ((hN.2 0 v Fin.elim0).trans ?_)
  congr 2

/-- **A tame perturbation on a cylinder** is a smooth map. -/
theorem exists_contDiff_cylinder (hq : IsTame D.isLocalFrameOn D.field q) (hb : IsSmoothFamily b)
    (h₁ : EventuallyConst b atTop) (h₂ : EventuallyConst b atBot) :
    ∃ N : D.spinc.pairs.secondJets → D.spinc.targets.jets, ContDiff ℝ ∞ N ∧
      ∀ (J : D.spinc.pairs.secondJets) v, D.spinc.pairs.IsSecondJet J.1 v →
        D.spinc.targets.jetValue (N J) =ᵐ[D.metric.cylinder.volume]
          D.pathEquiv (0, fun t => q (b t + (D.pathEquiv.symm v).2 t) - q (b t)) := by
  refine (D.exists_contDiff_testJet hq hb h₁ h₂).imp fun N hN => ⟨hN.1, fun J v hJ => ?_⟩
  obtain ⟨τ, hτ⟩ := D.metric.exists_isEndSystem_cylinder
  refine (hJ.exists_tendsto_testJet hτ.isSecondExhaustion).elim fun w hw => ?_
  have h := ((D.spinc.targets.jetValue.continuous.comp hN.1.continuous).tendsto J).comp hw.1
  refine ae_eq_of_tendsto h (F := fun m => D.pathEquiv (0, fun t =>
    q (b t + (D.pathEquiv.symm (w m).1).2 t) - q (b t))) (fun m => ?_) fun p => ?_
  · exact (EventuallyEq.of_eq (congrArg (fun K => ⇑(D.spinc.targets.jetValue K))
      (hN.2 (w m)))).trans (D.isJet_pathJet _).fst_ae_eq
  · filter_upwards [hw.2 _ (isCompact_singleton.prod isCompact_univ : IsCompact ({p.1} ×ˢ univ))]
      with m hm
    exact congrArg (fun z => D.pathEquiv (0, fun _ => q (b p.1 + z) - q (b p.1)) p)
      (slices_congr fun y => hm ⟨rfl, mem_univ y⟩)

end FurtherProofs.MonopoleKnot.SliceDatum
