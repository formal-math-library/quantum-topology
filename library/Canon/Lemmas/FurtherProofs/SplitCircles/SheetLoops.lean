/-
Loops along flat sheets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.SplitCircles.Sheet

/-!
# Loops along flat sheets

Sections of a bundle are functions along a flat sheet, and their covariant derivatives are the
derivatives of these functions.  So a flat sheet has gauges which are parallel along curves.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.loopGauge`: these gauges.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.contDiffAt_apply`: sections along a
  flat sheet.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V} {q : V → N}
  {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {p : V}

/-- Near each point of a flat sheet the constant functions are parallel sections. -/
theorem exists_isParallelAt (h : F.IsFlatSheet s q U) (hp : p ∈ s) (c : ℍ[ℝ]) :
    ∃ σ : N → ℍ[ℝ], F.IsParallelAt σ (q p) ∧ ∀ᶠ r in 𝓝 p, ∀ v, ⟪c, U r v⟫ = ⟪σ (q r), v⟫ := by
  obtain ⟨σ, hσ, h1⟩ := h.isParallelAlong c ⟨p, hp⟩
  refine ⟨σ, hσ.self_of_nhds, ?_⟩
  filter_upwards [(h.isOpen.nhdsWithin_eq hp).symm ▸ (mem_nhds_subtype_iff_nhdsWithin.1 h1 :
    _ ∈ 𝓝[s] p)] with r hr v
  obtain ⟨r', hr', rfl⟩ := hr
  rw [← show (U r').symm c = σ (q r') from hr', ← (U r').symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply]

/-- **Sections along a flat sheet.** -/
theorem contDiffAt_apply [FiniteDimensional ℝ V] (h : F.IsFlatSheet s q U) (hp : p ∈ s)
    {f : N → ℍ[ℝ]} (hf : F.IsSmoothAt f (q p)) :
    ContDiffAt ℝ ∞ (fun r => U r (f (q r))) p ∧
      HasFDerivAt (fun r => U r (f (q r))) (T.pullForm q U (F.gradient f) p) p := by
  set b := stdOrthonormalBasis ℝ ℍ[ℝ]
  choose σ hσ hU using fun a => h.exists_isParallelAt hp (b a)
  have hq := (h.contMDiffOn).contMDiffAt (h.isOpen.mem_nhds hp)
  have h1 : (fun r => U r (f (q r))) =ᶠ[𝓝 p] fun r => ∑ a, ⟪σ a (q r), f (q r)⟫ • b a := by
    filter_upwards [eventually_all.2 hU] with r hr
    rw [← b.sum_repr (U r (f (q r)))]
    simp only [b.repr_apply_apply, hr]
  have h2 (a) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ⟪σ a x, f x⟫) (q p) :=
    F.isParallelPairing_inner.isSmoothAt (hσ a).1 hf
  have h3 (a) : HasFDerivAt (fun r => ⟪σ a (q r), f (q r)⟫)
      (innerSL ℝ (b a) ∘L T.pullForm q U (F.gradient f) p) p := by
    refine ((((h2 a).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hq.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    set w : TangentSpace I (q p) := mfderiv 𝓘(ℝ, V) I q p v with hw
    have h4 : mfderiv I 𝓘(ℝ, ℝ) (fun x => ⟪σ a x, f x⟫) (q p) w =
        ∑ i, T.coeff i (q p) w * frameDeriv T.frame i (fun x => ⟪σ a x, f x⟫) (q p) := by
      conv_lhs => rw [← T.sum_coeff_smul (q p) w]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    refine h4.trans ?_
    show _ = ⟪b a, U p (T.value (F.gradient f (q p)) (q p) w)⟫
    rw [(hU a).self_of_nhds, T.value_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MetricBundle.frameDeriv_inner (hσ a).1.isDiffAt hf.isDiffAt, real_inner_smul_right,
      ← F.gradient_apply, (hσ a).2]
    simp
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ h1
    exact ContDiffAt.sum fun a _ => ((h2 a).comp p hq).contDiffAt.smul contDiffAt_const
  · refine HasFDerivAt.congr_of_eventuallyEq ?_ h1
    refine (HasFDerivAt.fun_sum fun a _ => (h3 a).smul_const (b a)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [sum_apply]
    exact b.sum_repr' _

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ V]

/-- The gauges of a flat sheet along curves in it. -/
def loopGauge (h : F.IsFlatSheet s q U) {g : ℝ × Y → V} (hg : ContDiff ℝ ∞ g) (hs : ∀ p, g p ∈ s) :
    LoopGauge F (q ∘ g) univ where
  turn p := U (g p)
  turn_mul p u v := h.map_mul u v (hs p)
  contDiffOn_turn k v := fun p hp => by
    have h1 : F.IsSmoothAt (fun x => (F.turn k x).symm v) (q (g p)) :=
      (MetricBundle.isSmoothAt_iff hp.2).2 ((contMDiffAt_const (c := v)).congr_of_eventuallyEq
        (.of_forall fun x => (F.turn k x).apply_symm_apply v))
    exact ((h.contDiffAt_apply (hs p) h1).1.comp p hg.contDiffAt).contDiffWithinAt
  hasDerivAt_turn {f p} hf _ := by
    have h1 : HasDerivAt (fun t => g (t, p.2)) (fderiv ℝ g p (1, 0)) p.1 :=
      (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    refine ((h.contDiffAt_apply (hs p) (hf.isSmoothAt _)).2.comp_hasDerivAt p.1 h1).congr_deriv ?_
    refine congrArg (fun w : TangentSpace I (q (g p)) => U (g p) (T.value _ _ w)) ?_
    have h2 := mfderiv_comp p ((h.contMDiffOn.contMDiffAt
      (h.isOpen.mem_nhds (hs p))).mdifferentiableAt (by simp))
        (hg.contMDiff.mdifferentiable (by simp) p)
    rw [mfderiv_eq_fderiv] at h2
    exact (congrArg (fun L : ℝ × Y →L[ℝ] E => L (1, 0)) h2).symm

end FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet
