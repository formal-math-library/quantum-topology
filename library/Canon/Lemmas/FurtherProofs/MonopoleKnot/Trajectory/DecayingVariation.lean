/-
Square integrable variations of flow lines of monopoles.
-/
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeFixing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Variations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Square integrable variations of flow lines

Let `k` be a square integrable variation of a flow line which solves the linearised equation up to
the gauge directions of functions `c`.  A change of gauge makes it a solution of the extended
equation, so it decays exponentially.  Hence its value at time zero extends to a solution of the
linearised equation which decays modulo gauge.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_gaugeFixed`: the change of gauge.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_decaysBetween_of_memLp`: square integrable
  solutions of the extended equation.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_decaysBetween`: the decaying solution.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction spinorSMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The sections of a path of triples are square integrable if the components are. -/
theorem memLp_extendedSection {Y : Type*} [MeasurableSpace Y] {μ : Measure (ℝ × Y)}
    {w : ℝ → Extended Y} (h1 : MemLp (fun p : ℝ × Y => (w p.1).1 p.2) 2 μ)
    (h2 : MemLp (fun p : ℝ × Y => (w p.1).2.1 p.2) 2 μ)
    (h3 : MemLp (fun p : ℝ × Y => (w p.1).2.2 p.2) 2 μ) :
    MemLp (fun p : ℝ × Y => extendedSection (w p.1) p.2) 2 μ := by
  have h4 : MemLp (fun p : ℝ × Y => ((w p.1).1 p.2, (w p.1).2.1 p.2, (w p.1).2.2 p.2)) 2 μ :=
    memLp_prod_iff.2 ⟨h1, memLp_prod_iff.2 ⟨h2, h3⟩⟩
  exact (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).comp_memLp' h4

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)
  (hz : IsFlowLine e.isFrame u q x y z)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Gauge directions are additive in the function. -/
theorem orbitDirection_add (x : MonopoleFloer.Field Y) {f g : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g) :
    orbitDirection e.isFrame u x (fun y => f y + g y) =
      orbitDirection e.isFrame u x f + orbitDirection e.isFrame u x g := by
  have h := orbitDirection_add_smul (e := e) (u := u) (x := x) hf hg 1
  rwa [one_smul, one_smul] at h

include hu hu0 hq hx hy hz

/-- **Gauge fixing of variations**: a change of gauge makes a square integrable variation a solution
of the extended equation. -/
theorem IsFlowLine.exists_gaugeFixed {c : ℝ → Y → ℝ}
    (hc : FarTopology.InstantonClosed.IsSmoothFamily c) {k : ℝ → MonopoleFloer.Field Y}
    (hk : IsSmoothFamily k)
    (h : ∀ t, pairFlow e.isFrame u q z k t + orbitDirection e.isFrame u (z t) (c t) = 0)
    (hc2 : MemLp (fun p : ℝ × Y => c p.1 p.2) 2 (frameVolume (cylinderFrame e.toFun)))
    (hk2 : MemLp (fun p : ℝ × Y => ((k p.1).1 p.2, (k p.1).2 p.2)) 2
      (frameVolume (cylinderFrame e.toFun)))
    (hg2 : MemLp (fun p : ℝ × Y => deriv (fun s => c s p.2) p.1 +
      orbitAdjoint e.isFrame u (z p.1) (k p.1) p.2) 2 (frameVolume (cylinderFrame e.toFun))) :
    ∃ w : ℝ → Extended Y,
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => extendedSection (w t)) ∧
      (∀ t y, HasDerivAt (fun s => (w s).1 y) (-orbitAdjoint e.isFrame u (z t) (w t).2 y) t) ∧
      (∀ t, timeDeriv 1 (fun s => (w s).2) t =
        -(fieldDerivative (gradient e.isFrame u q) ![(w t).2] (z t) +
          orbitDirection e.isFrame u (z t) (w t).1)) ∧
      MemLp (fun p : ℝ × Y => extendedSection (w p.1) p.2) 2 (frameVolume (cylinderFrame e.toFun)) ∧
      ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
        (w 0).2 = k 0 + orbitDirection e.isFrame u (z 0) f := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs := isSmoothField_slice hz.smooth
  have hc' := FarTopology.InstantonClosed.contMDiff_timeDeriv hc
  have hS := isSmoothFamily_orbitAdjoint (e := e) hn hz.smooth hk
  obtain ⟨θ, hθ, hθ2, hθd, hθ'⟩ := hz.exists_deriv2_eq hu hu0 hq hx hy (g := fun p =>
    deriv (fun s => c s p.2) p.1 + orbitAdjoint e.isFrame u (z p.1) (k p.1) p.2) (hc'.add hS) hg2
  have hθt := FarTopology.InstantonClosed.contMDiff_timeDeriv hθ
  have hSθ := isSmoothFamily_orbitDirection (e := e) hn hz.smooth hθ
  set c₁ : ℝ → Y → ℝ := fun t y => c t y - deriv (fun s => θ s y) t
  set k₁ : ℝ → MonopoleFloer.Field Y := fun t => k t + orbitDirection e.isFrame u (z t) (θ t)
  have hc₁ : FarTopology.InstantonClosed.IsSmoothFamily c₁ := hc.sub hθt
  have hk₁ : IsSmoothFamily k₁ := isSmoothFamily_add hk hSθ
  have h1 (t : ℝ) (y : Y) :
      HasDerivAt (fun s => c₁ s y) (-orbitAdjoint e.isFrame u (z t) (k₁ t) y) t := by
    refine ((FarTopology.InstantonClosed.hasDerivAt_timePartial hc t y).sub
      (FarTopology.InstantonClosed.hasDerivAt_timePartial hθt t y)).congr_deriv ?_
    rw [orbitAdjoint_add hn (hs t) (isSmoothField_slice hk t) (isSmoothField_slice hSθ t)]
    show deriv (fun s => c s y) t - deriv (fun s => deriv (fun r => θ r y) s) t = _
    rw [hθ']
    ring
  have h2 (t : ℝ) : timeDeriv 1 k₁ t = -(fieldDerivative (gradient e.isFrame u q) ![k₁ t] (z t) +
      orbitDirection e.isFrame u (z t) (c₁ t)) := by
    have h3 := pairFlow_add hn hq.isSmoothMap hs hk hSθ t
    rw [pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow hθ] at h3
    have h4 := orbitDirection_add (e := e) (u := u) (z t)
      (FarTopology.InstantonClosed.contMDiff_slice hc₁ t)
      (FarTopology.InstantonClosed.contMDiff_slice hθt t)
    have h5 : (fun y => c₁ t y + deriv (fun s => θ s y) t) = c t :=
      funext fun y => sub_add_cancel _ _
    have h6 := h t
    rw [← h5, h4] at h6
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    rw [pairFlow] at h3
    rw [h3, ← h6]
    abel
  refine ⟨fun t => (c₁ t, k₁ t), isSmoothFamily_extendedSection_iff.2 ⟨hc₁, hk₁⟩, h1, h2, ?_,
    θ 0, FarTopology.InstantonClosed.contMDiff_slice hθ 0, rfl⟩
  obtain ⟨C, hC⟩ := hz.exists_norm_spinor_le hx hy
  have h5 (p : ℝ × Y) : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ)
      (fun p : ℝ × Y => θ p.1 p.2) p := ContMDiffAt.mdifferentiableAt (hθ p) (by simp)
  have h6 := (hθd 0).ae_eq (.of_forall fun p => PropertyP.frameDeriv_cylinderFrame_zero (h5 p))
  have h7 (i : Fin 3) := (hθd i.succ).ae_eq
    (.of_forall fun p => PropertyP.frameDeriv_cylinderFrame_succ (h5 p) i)
  have h8 : MemLp (fun p : ℝ × Y => (k₁ p.1).1 p.2) 2 (frameVolume (cylinderFrame e.toFun)) :=
    hk2.fst.add (memLp_pi_iff.2 fun i => (h7 i).const_mul (-2))
  have h9 : MemLp (fun p : ℝ × Y => (k₁ p.1).2 p.2) 2 (frameVolume (cylinderFrame e.toFun)) := by
    refine hk2.snd.add (hθ2.of_le_mul (c := C) hSθ.2.continuous.aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
    refine (norm_smul _ _).trans_le ?_
    rw [mul_comm, SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 p.2)) Complex.norm_I]
    exact mul_le_mul_of_nonneg_right (hC _ _) (norm_nonneg _)
  have h10 : MemLp (fun p : ℝ × Y => c₁ p.1 p.2) 2 (frameVolume (cylinderFrame e.toFun)) :=
    hc2.sub h6
  exact memLp_extendedSection (w := fun t => (c₁ t, k₁ t)) h10 h8 h9

omit [ConnectedSpace Y] in
/-- **Gauge directions which do not depend on the time** may be added to solutions that decay modulo
gauge. -/
theorem IsFlowLine.decaysBetween_add {h : ℝ → MonopoleFloer.Field Y}
    (hh : DecaysBetween e.isFrame u x y h) (h0 : pairFlow e.isFrame u q z h = 0) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :
    DecaysBetween e.isFrame u x y (fun t => h t + orbitDirection e.isFrame u (z t) f) ∧
      pairFlow e.isFrame u q z (fun t => h t + orbitDirection e.isFrame u (z t) f) = 0 := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hs := isSmoothField_slice hz.smooth
  have hF : FarTopology.InstantonClosed.IsSmoothFamily fun _ : ℝ => f := hf.comp contMDiff_snd
  have hS := isSmoothFamily_orbitDirection (e := e) hn hz.smooth hF
  have key {l : Filter ℝ} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x)
      (hl : TendsToField e.toFun l z x) (h1 : ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧
        TendsToField e.toFun l h (orbitDirection e.isFrame u x g)) :
      ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ g ∧ TendsToField e.toFun l
        (fun t => h t + orbitDirection e.isFrame u (z t) f) (orbitDirection e.isFrame u x g) := by
    obtain ⟨g, hg, hg'⟩ := h1
    have h2 := tendsToField_orbitDirection hn hs hx hl (fun _ => hf) hf
      fun w ε hε => .of_forall fun t y => by simpa using hε
    have h3 := isSmoothField_orbitDirection (he := e.isFrame) hg hn hx
    have h4 := isSmoothField_orbitDirection (he := e.isFrame) hf hn hx
    refine ⟨fun y => g y + f y, hg.add hf, ?_⟩
    rw [orbitDirection_add x hg hf]
    exact ⟨tendsSmoothly_add e.isFrame (fun t => (isSmoothField_slice hh.1 t).1)
        (fun t => (isSmoothField_slice hS t).1) h3.1 h4.1 hg'.1 h2.1,
      tendsSmoothly_add e.isFrame (fun t => (isSmoothField_slice hh.1 t).2)
        (fun t => (isSmoothField_slice hS t).2) h3.2 h4.2 hg'.2 h2.2⟩
  refine ⟨⟨isSmoothFamily_add hh.1 hS, key hx.smooth hz.tendsto_atBot hh.2.1,
    key hy.smooth hz.tendsto_atTop hh.2.2⟩, funext fun t => ?_⟩
  rw [pairFlow_add hn hq.isSmoothMap hs hh.1 hS, h0,
    pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow hF]
  simp only [deriv_const]
  exact (zero_add _).trans orbitDirection_zero

variable (hxN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x))
  (hyN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun y))

include hxN hyN

/-- **Square integrable solutions** of the extended equation along a flow line extend their values
at time zero to solutions of the linearised equation which decay modulo gauge.  Only those of the
zero solution are gauge directions. -/
theorem IsFlowLine.exists_decaysBetween_of_memLp {w : ℝ → Extended Y}
    (hw : FarTopology.InstantonClosed.IsSmoothFamily fun t => extendedSection (w t))
    (h1 : ∀ t y, HasDerivAt (fun s => (w s).1 y) (-orbitAdjoint e.isFrame u (z t) (w t).2 y) t)
    (h1' : ∀ t, timeDeriv 1 (fun s => (w s).2) t =
      -(fieldDerivative (gradient e.isFrame u q) ![(w t).2] (z t) +
        orbitDirection e.isFrame u (z t) (w t).1))
    (h2 : MemLp (fun p : ℝ × Y => extendedSection (w p.1) p.2) 2
      (frameVolume (cylinderFrame e.toFun))) :
    ∃ h, DecaysBetween e.isFrame u x y h ∧ pairFlow e.isFrame u q z h = 0 ∧ h 0 = (w 0).2 ∧
      ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → (∀ t, h t = orbitDirection e.isFrame u (z t) f) → w = 0 := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hco := hasSmoothCore_freeOperator hu hu0 hn hT
  have hs := isSmoothField_slice hz.smooth
  set v : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    .mk e.isFrame _ (FarTopology.InstantonClosed.contMDiff_slice hw t)
  have hvw (t : ℝ) : extendedSection.symm (v t) = w t := extendedSection.symm_apply_apply _
  have hvs : InstantonKnot.SolvesPath (freeOperator (he := e.isFrame) hn)
      (fun t => pairTerm hn hq.isSmoothMap (pairSection e.isFrame (hs t))) 0 v := by
    have h0 : extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair) = 0 := map_zero _
    refine solvesPath_of_triple hJ hq.isSmoothMap hs hw (fun t y => ?_) fun t => ?_
    · simpa only [hvw, Pi.zero_apply, h0, Prod.fst_zero, zero_sub] using h1 t y
    · simpa only [hvw, Pi.zero_apply, h0, Prod.snd_zero, zero_sub] using h1' t
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (frameVolume e.toFun) := CompactSpace.isFiniteMeasure
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hV : frameVolume (cylinderFrame e.toFun) = Measure.prod volume (frameVolume e.toFun) :=
    (InstantonKnot.MetricFrame.ofFrame e.isFrame).volume_cylinder
  rw [hV] at h2
  have h3 : Integrable fun s => ‖v s‖ ^ 2 := by
    refine ((memLp_two_iff_integrable_sq_norm h2.1).1 h2).integral_prod_left.congr
      (ae_of_all _ fun s => ?_)
    have h4 := FrameFields.inner_def (v s) (v s)
    simp only [real_inner_self_eq_norm_sq] at h4
    exact h4.symm
  have hC (t : ℝ) : ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ ∫ s, ‖v s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one)]
    exact setIntegral_le_integral h3 (ae_of_all _ fun s => sq_nonneg _)
  obtain ⟨δ, hδ, hv⟩ := (hz.isConvergingPath hu hu0 hT hq hx.1 hy.1).1.exists_mem_weightedPaths
    (isSmoothTerm_pairTerm hu hu0 hn hq hT) hco (hx.injective_sub_pairTerm hu hu0 hq hxN)
    (hy.injective_sub_pairTerm hu hu0 hq hyN) (hJ.contDiff_embed hw) hvs hC
  obtain ⟨F, hF, hFd, h4, h5⟩ := exists_decaysBetween_of_solvesPath hu hu0 hq hx hy hz hδ hv hvs
  replace h5 := h5.trans (funext fun t => congrArg Prod.snd (map_zero extendedSection.symm))
  have hFt := FarTopology.InstantonClosed.contMDiff_slice hF
  obtain ⟨h6, h7⟩ := hz.decaysBetween_add hu hu0 hq hx hy h4 h5 (hFt 0).neg
  have h8 (t : ℝ) {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) :=
    orbitDirection_add (e := e) (u := u) (z t) (hFt t) hf
  refine ⟨_, h6, h7, ?_, fun f hf hd => ?_⟩
  · have h9 := h8 0 (hFt 0).neg
    simp only [add_neg_cancel] at h9
    have h10 : orbitDirection e.isFrame u (z 0) (fun _ => 0) = 0 := orbitDirection_zero
    rw [add_assoc, ← h9, h10, add_zero, hvw]
  · have h9 (t : ℝ) : orbitDirection e.isFrame u (z t) f +
        orbitDirection e.isFrame u (z t) (fun y => -f y) = 0 := by
      rw [← orbitDirection_add _ hf hf.neg]
      simp only [add_neg_cancel]
      exact orbitDirection_zero
    have h10 := hz.eq_zero_of_add_orbitDirection_eq_zero hu hu0 hq hx hy hδ hv hvs
      (F := fun t y => F t y + (-F 0 y + -f y))
      (hF.add (((hFt 0).neg.add hf.neg).comp contMDiff_snd)) (fun t y => (hFd t y).add_const _)
      (fun t => by
        rw [h8 t (f := fun y => -F 0 y + -f y) ((hFt 0).neg.add hf.neg),
          orbitDirection_add (f := fun y => -F 0 y) _ (hFt 0).neg hf.neg, ← h9 t, ← hd]
        abel) fun t => by simp
    funext t
    rw [← hvw, h10]
    exact map_zero extendedSection.symm

omit hu hu0 hq hx hy hz hxN hyN in
/-- **Square integrable variations** of a flow line, with a change of gauge `c`, extend their values
at time zero to solutions which decay modulo gauge. -/
theorem IsFlowLine.exists_decaysBetween {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) (hz : IsFlowLine he u q x y z)
    {c : ℝ → Y → ℝ} (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    {k : ℝ → MonopoleFloer.Field Y} (hk : IsSmoothFamily k)
    (h : ∀ t, pairFlow he u q z k t + orbitDirection he u (z t) (c t) = 0)
    (hc2 : MemLp (fun p : ℝ × Y => c p.1 p.2) 2 (frameVolume (cylinderFrame e)))
    (hk2 : MemLp (fun p : ℝ × Y => ((k p.1).1 p.2, (k p.1).2 p.2)) 2
      (frameVolume (cylinderFrame e)))
    (hg2 : MemLp (fun p : ℝ × Y => deriv (fun s => c s p.2) p.1 +
      orbitAdjoint he u (z p.1) (k p.1) p.2) 2 (frameVolume (cylinderFrame e))) :
    ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = 0 ∧ h 0 = k 0 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨w, hw, hw1, hw1', hw2, f, hf, hwf⟩ :=
    hz.exists_gaugeFixed hu hu0 hq hx.1 hy.1 hc hk h hc2 hk2 hg2
  obtain ⟨v, hv, hv0, hvw, -⟩ :=
    hz.exists_decaysBetween_of_memLp hu hu0 hq hx.1 hy.1 hx.2 hy.2 hw hw1 hw1' hw2
  obtain ⟨h1, h2⟩ := hz.decaysBetween_add hu hu0 hq hx.1 hy.1 hv hv0 hf.neg
  refine ⟨_, h1, h2, ?_⟩
  have h3 := orbitDirection_add (e := e) (u := u) (z 0) hf hf.neg
  simp only [add_neg_cancel] at h3
  have h4 : orbitDirection e.isFrame u (z 0) (fun _ => 0) = 0 := orbitDirection_zero
  rw [hvw, hwf, add_assoc]
  exact (congrArg (k 0 + ·) (h3.symm.trans h4)).trans (add_zero _)

omit hu hu0 hq hx hy hz hxN hyN in
/-- **Square integrable variations** of a flow line which are orthogonal to the gauge directions
extend their values at time zero to solutions which decay modulo gauge.  If such a solution is a
gauge direction, the variation is zero. -/
theorem IsFlowLine.exists_decaysBetween_of_orbitAdjoint
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) (hz : IsFlowLine he u q x y z)
    {c : ℝ → Y → ℝ} (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2)
    {k : ℝ → MonopoleFloer.Field Y} (hk : IsSmoothFamily k)
    (h : ∀ t, pairFlow he u q z k t + orbitDirection he u (z t) (c t) = 0)
    (h' : ∀ t y, deriv (fun s => c s y) t + orbitAdjoint he u (z t) (k t) y = 0)
    (hc2 : MemLp (fun p : ℝ × Y => c p.1 p.2) 2 (frameVolume (cylinderFrame e)))
    (hk2 : MemLp (fun p : ℝ × Y => ((k p.1).1 p.2, (k p.1).2 p.2)) 2
      (frameVolume (cylinderFrame e))) :
    ∃ h, DecaysBetween he u x y h ∧ pairFlow he u q z h = 0 ∧ h 0 = k 0 ∧
      ∀ f, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → (∀ t, h t = orbitDirection he u (z t) f) →
        c = 0 ∧ k = 0 := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨v, hv, hv0, hvk, h1⟩ := hz.exists_decaysBetween_of_memLp hu hu0 hq hx.1 hy.1 hx.2 hy.2
    (w := fun t => (c t, k t)) (isSmoothFamily_extendedSection_iff.2 ⟨hc, hk⟩)
    (fun t y => (FarTopology.InstantonClosed.hasDerivAt_timePartial hc t y).congr_deriv
      (eq_neg_of_add_eq_zero_left (h' t y)))
    (fun t => eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (h t)))
    (memLp_extendedSection (w := fun t => (c t, k t)) hc2 hk2.fst hk2.snd)
  refine ⟨v, hv, hv0, hvk, fun f hf hd => ?_⟩
  have h2 := h1 f hf hd
  exact ⟨funext fun t => congrArg Prod.fst (congrFun h2 t),
    funext fun t => congrArg Prod.snd (congrFun h2 t)⟩

end FurtherProofs.MonopoleKnot
