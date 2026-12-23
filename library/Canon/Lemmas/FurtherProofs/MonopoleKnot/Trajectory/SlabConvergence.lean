/-
Paths of fields which converge in every order with their derivatives in the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Bounded
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families

/-!
# Convergence of paths of fields on slabs

The derivatives of a smooth path of fields on the cylinder are derivatives in the time followed by
derivatives along the slices.  So paths which converge in every order of the scale with their
derivatives in the time, locally uniformly, converge with all derivatives on compact sets.

## Main results

* `FurtherProofs.MonopoleKnot.IsJetScale.exists_foldr_frameDeriv_eq`: the derivatives on the
  cylinder.
* `FurtherProofs.MonopoleKnot.IsJetScale.tendsto_sobolevSize`: **limits on slabs**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Module Filter UniformSpace MeasureTheory
open FarTopology.InstantonClosed
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsJetScale

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] {T : End ℝ (FrameFields e.isFrame P)}
  {hT : SolvableOperator T} (h : IsJetScale hT)

include h

/-- The derivatives in the time of a smooth path are derivatives in every order. -/
theorem exists_iteratedDeriv {p : ℝ → FrameFields e.isFrame P}
    (hp : IsSmoothFamily fun t => ⇑(p t)) (j : ℕ) : ∃ p' : ℝ → FrameFields e.isFrame P,
      IsSmoothFamily (fun t => ⇑(p' t)) ∧
        ∀ n t, hT.embed n (p' t) = iteratedDeriv j (fun t => hT.embed n (p t)) t := by
  induction j with
  | zero => exact ⟨p, hp, fun n t => by simp⟩
  | succ j ih =>
    obtain ⟨p', hp', hn⟩ := ih
    have hd := contMDiff_timeDeriv hp'
    refine ⟨fun t => .mk e.isFrame _ (contMDiff_slice hd t), hd, fun n t => ?_⟩
    rw [iteratedDeriv_succ, ← funext (hn n)]
    exact (h.hasDerivAt_embed hp' (fun y => hasDerivAt_timePartial hp' t y) n).deriv.symm

variable [T2Space Y] [ConnectedSpace Y]

/-- The derivatives of a smooth path on the cylinder are derivatives in the time followed by
derivatives along the frame. -/
theorem exists_foldr_frameDeriv_eq (l : List (Fin 4)) : ∃ (j : ℕ) (w : List (Fin 3)),
    ∀ {p p' : ℝ → FrameFields e.isFrame P}, IsSmoothFamily (fun t => ⇑(p t)) →
      (∀ n t, hT.embed n (p' t) = iteratedDeriv j (fun t => hT.embed n (p t)) t) →
        l.foldr (frameDeriv (cylinderFrame e.toFun)) (fun x : ℝ × Y => p x.1 x.2) =
          fun x => w.foldr (frameDeriv e.toFun) ⇑(p' x.1) x.2 := by
  induction l with
  | nil => exact ⟨0, [], fun {p p'} _ h' => funext fun x => congrArg (fun v => v x.2)
      (hT.embed_injective 0 ((h' 0 x.1).trans (by simp))).symm⟩
  | cons i l ih =>
    obtain ⟨j, w, hl⟩ := ih
    have hs {p p' : ℝ → FrameFields e.isFrame P} (hp : IsSmoothFamily fun t => ⇑(p t))
        (h' : ∀ n t, hT.embed n (p' t) = iteratedDeriv j (fun t => hT.embed n (p t)) t) :
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞
          fun x : ℝ × Y => w.foldr (frameDeriv e.toFun) ⇑(p' x.1) x.2 :=
      hl hp h' ▸ contMDiff_foldr_frameDeriv (isLocalFrameOn_cylinderFrame e.isFrame) hp l
    refine Fin.cases ⟨j + 1, w, fun {p p'} hp h' => ?_⟩
      (fun i => ⟨j, i :: w, fun {p p'} hp h' => ?_⟩) i
    · obtain ⟨q, hq, hqn⟩ := h.exists_iteratedDeriv hp j
      rw [List.foldr_cons, hl hp hqn]
      funext x
      rw [PropertyP.frameDeriv_cylinderFrame_zero ((hs hp hqn).mdifferentiableAt (by simp))]
      obtain ⟨n, C, hC⟩ := h.exists_evaluation w
      obtain ⟨L, hL, hLC⟩ := hC x.2
      have h1 : HasDerivAt (fun t => hT.embed n (q t)) (hT.embed n (p' x.1)) x.1 := by
        rw [h', iteratedDeriv_succ, ← funext (hqn n)]
        exact ((h.contDiff_embed hq n).differentiable (by simp) x.1).hasDerivAt
      have h2 := hasDerivAt_of_norm_le hLC h1
      simp only [hL] at h2
      exact h2.deriv
    · rw [List.foldr_cons, hl hp h']
      funext x
      rw [PropertyP.frameDeriv_cylinderFrame_succ ((hs hp h').mdifferentiableAt (by simp))]
      rfl

/-- **Paths which converge in every order** with their derivatives in the time converge with all
derivatives on slabs. -/
theorem tendsto_sobolevSize {v : ℕ → ℝ → FrameFields e.isFrame P} {v' : ℝ → FrameFields e.isFrame P}
    (hv : ∀ n, IsSmoothFamily fun t => ⇑(v n t)) (hv' : IsSmoothFamily fun t => ⇑(v' t))
    (hlim : ∀ j m, TendstoLocallyUniformly (fun n => iteratedDeriv j fun t => hT.embed m (v n t))
      (iteratedDeriv j fun t => hT.embed m (v' t)) atTop) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (k : ℕ) : Tendsto (fun n => sobolevSize (cylinderFrame e.toFun) K k
      ((fun x => v n x.1 x.2) - fun x => v' x.1 x.2)) atTop (𝓝 0) := by
  have hc := isLocalFrameOn_cylinderFrame e.isFrame
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume hc
  refine tendsto_sobolevSize_of_foldr (fun l => ?_) k
  obtain ⟨j, w, hl⟩ := h.exists_foldr_frameDeriv_eq l
  choose q hq hqn using fun n => h.exists_iteratedDeriv (hv n) j
  obtain ⟨q', hq', hqn'⟩ := h.exists_iteratedDeriv hv' j
  obtain ⟨m, C, hC⟩ := h.exists_evaluation w
  have h1 : TendstoUniformlyOn (fun n => iteratedDeriv j fun t => hT.embed m (v n t))
      (iteratedDeriv j fun t => hT.embed m (v' t)) atTop (Prod.fst '' K) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hK.image continuous_fst)).1
      (hlim j m).tendstoLocallyUniformlyOn
  set M : ℝ≥0∞ := (frameVolume (cylinderFrame e.toFun)).restrict K univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne)
  have h2 : Tendsto (fun δ : ℝ => M * ENNReal.ofReal (|C| * δ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal
      ((continuous_const_mul |C|).tendsto 0)) (.inr hM)
    rw [mul_zero, ENNReal.ofReal_zero, mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 h2 ε hε).and self_mem_nhdsWithin).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 δ hδ] with n hn
  refine (eLpNorm_le_of_ae_bound ?_).trans hδε
  refine (ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx => ?_)
  obtain ⟨L, hL, hLC⟩ := hC x.2
  rw [foldr_frameDeriv_sub hc (hv n) hv', hl (hv n) (hqn n), hl hv' hqn', Pi.sub_apply, ← hL, ← hL,
    ← map_sub]
  have h3 := hn x.1 (mem_image_of_mem _ hx)
  rw [dist_comm, dist_eq_norm, ← hqn, ← hqn', ← map_sub] at h3
  exact (hLC _).trans (mul_le_mul (le_abs_self C) h3.le (norm_nonneg _) (abs_nonneg C))

end FurtherProofs.MonopoleKnot.IsJetScale
