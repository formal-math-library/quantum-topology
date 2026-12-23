/-
Variations along a flow line of pairs and solutions of the extended linear equation.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.GaugeFixing
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SolutionCount

/-!
# Variations along a flow line

Along a flow line between non-degenerate monopoles the solutions of the linearised flow equation
that decay modulo gauge are, up to gauge directions, the variations of the decaying solutions of the
extended linear equation.

## Main results

* `FurtherProofs.MonopoleKnot.IsFlowLine.eq_zero_of_add_orbitDirection_eq_zero`: solutions of the
  extended equation whose variations are gauge directions are zero.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_solution`: each variation comes from a solution.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- Differences of paths of pairs that converge smoothly. -/
theorem tendsToField_sub {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l : Filter ℝ}
    {z w : ℝ → MonopoleFloer.Field Y} {x y : MonopoleFloer.Field Y} (hz : ∀ t, IsSmoothField (z t))
    (hw : ∀ t, IsSmoothField (w t)) (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hl : TendsToField e l z x) (hl' : TendsToField e l w y) :
    TendsToField e l (fun t => z t - w t) (x - y) := by
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → Y → V}
      {g g' : Y → V}, (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f t)) →
      (∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (f' t)) → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g' → TendsSmoothly e l f g → TendsSmoothly e l f' g' →
        TendsSmoothly e l (fun t => f t - f' t) (g - g') :=
    fun {V _ _ f f' g g'} hf hf' hg hg' h h' => by
    have hs : ∀ {a : Y → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ a →
        ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ ((-1 : ℝ) • a) := fun ha =>
      ((-1 : ℝ) • ContinuousLinearMap.id ℝ V).contMDiff.comp ha
    have h1 := tendsSmoothly_add he hf (fun t => hs (hf' t)) hg (hs hg') h
      (tendsSmoothly_smul he hf' hg' (tendsto_const_nhds (x := (-1 : ℝ))) h')
    simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
  exact ⟨key (fun t => (hz t).1) (fun t => (hw t).1) hx.1 hy.1 hl.1 hl'.1,
    key (fun t => (hz t).2) (fun t => (hw t).2) hx.2 hy.2 hl.2 hl'.2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hz : IsFlowLine e.isFrame u q x y z)
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)

include hu hu0

/-- **Solutions whose variations are gauge directions** are zero, if the products of the functions
in the right hand side with those of the gauge directions have non-negative means. -/
theorem IsFlowLine.eq_zero_of_add_orbitDirection_eq_zero (hx : IsMonopole e.isFrame u q x)
    (hy : IsMonopole e.isFrame u q y) {r : ℝ} (hr : 0 < r)
    {f v : ℝ → FrameFields e.isFrame SpinorPair} (hv : v ∈ InstantonKnot.weightedPaths hT (-r) r)
    (hs : InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
      (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) f v) {F : ℝ → Y → ℝ}
    (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (hd : ∀ t y, HasDerivAt (fun s => F s y) ((extendedSection.symm (v t)).1 y) t)
    (h0 : ∀ t, (extendedSection.symm (v t)).2 + orbitDirection e.isFrame u (z t) (F t) = 0)
    (hf : ∀ t, 0 ≤ ∫ y, F t y * (extendedSection.symm (f t)).1 y ∂frameVolume e.toFun) :
    v = 0 := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hzt := isSmoothField_slice hz.smooth
  have hFt := FarTopology.InstantonClosed.contMDiff_slice hF
  have hvs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (h.isSmoothFamily_iff (hasSmoothCore_freeOperator hu hu0 hn hT)).2 (contDiff_embed_of_mem hv)
  obtain ⟨h1, -⟩ := hasDerivAt_triple h hq.isSmoothMap hzt hvs hs
  obtain ⟨-, h2⟩ := isSmoothFamily_triple hvs
  obtain ⟨K, hK⟩ := hz.exists_integral_sq_le hu0 hu hq hx hy
  obtain ⟨A, hA, hA'⟩ := h.exists_norm_triple_le_exp hr hv 0
  have h3 : ∀ t, (extendedSection.symm (v t)).2 = -orbitDirection e.isFrame u (z t) (F t) :=
    fun t => eq_neg_of_add_eq_zero_left (h0 t)
  have hle : ∀ t, ∫ y, F t y ^ 2 ∂frameVolume e.toFun ≤ |K| * (A * Real.exp (-r * |t|)) ^ 2 :=
    fun t => by
      have hht := isSmoothField_slice h2 t
      have h4 : ∫ y, ∑ i, frameDeriv e.toFun i (F t) y ^ 2 + ‖(z t).2 y‖ ^ 2 * F t y ^ 2
          ∂frameVolume e.toFun ≤ fieldNorm e.toFun 0 (extendedSection.symm (v t)).2 ^ 2 := by
        rw [fieldNorm_zero_sq]
        refine integral_mono (integrable_frameVolume e.isFrame ((continuous_finsetSum _ fun i _ =>
          (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame i)
            (hFt t)).continuous.pow 2).add (((hzt t).2.continuous.norm.pow 2).mul
              ((hFt t).continuous.pow 2)))) (integrable_frameVolume e.isFrame
                ((hht.2.continuous.norm.fun_pow 2).add (continuous_finsetSum _ fun i _ =>
                  ((continuous_apply i).comp hht.1.continuous).pow 2))) fun y => ?_
        have h5 : ‖(-orbitDirection e.isFrame u (z t) (F t)).2 y‖ = ‖F t y‖ * ‖(z t).2 y‖ := by
          rw [Prod.snd_neg, Pi.neg_apply, norm_neg, orbitDirection, norm_smul,
            SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u
              (hu0 y)) Complex.norm_I]
        have h6 : ∀ i, (-orbitDirection e.isFrame u (z t) (F t)).1 y i =
            2 * frameDeriv e.toFun i (F t) y := fun i => by
          simp [orbitDirection]
        simp only [h3, h5, h6, mul_pow, Real.norm_eq_abs, sq_abs]
        rw [add_comm, mul_comm (F t y ^ 2)]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
        linarith [sq_nonneg (frameDeriv e.toFun i (F t) y)]
      refine (hK t _ (hFt t)).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) ?_).trans
        (mul_le_mul_of_nonneg_left (h4.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hA' t).2 2))
          (abs_nonneg K)))
      exact integral_nonneg fun y => by positivity
  have hlim : Tendsto (fun t => ∫ y, F t y ^ 2 ∂frameVolume e.toFun) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero (fun t => integral_nonneg fun y => sq_nonneg _) hle ?_
    have h6 : Tendsto (fun t : ℝ => -r * |t|) (cocompact ℝ) atBot :=
      (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hr)
    simpa using (((Real.tendsto_exp_atBot.comp h6).const_mul A).pow 2).const_mul |K|
  have hF0 : F = 0 := by
    have hS t := isSmoothField_orbitDirection (he := e.isFrame) (hFt t) hn (hzt t)
    refine eq_zero_of_integral_mul_nonneg hF hd (F'' := fun t y =>
      (extendedSection.symm (f t)).1 y + orbitAdjoint e.isFrame u (z t)
        (orbitDirection e.isFrame u (z t) (F t)) y) (fun t y => ?_) (fun t => ?_)
          (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
    · refine (h1 t y).congr_deriv ?_
      have h4 := orbitAdjoint_add (e := e) hn (hzt t) (isSmoothField_slice h2 t) (hS t) y
      rw [h0, orbitAdjoint_zero hn (hzt t), Pi.zero_apply] at h4
      rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right h4.symm]
    · have hi {g : Y → ℝ} (hg : Continuous g) :
          Integrable (fun y => F t y * g y) (frameVolume e.toFun) :=
        integrable_frameVolume e.isFrame ((hFt t).continuous.mul hg)
      simp only [mul_add]
      rw [integral_add (hi (isSmoothExtended_symm (f t).contMDiff).1.continuous)
        (hi (g := orbitAdjoint e.isFrame u (z t) _) (isSmoothExtended_pairHessian hn hq.smooth
          (hzt t) (w := (0, orbitDirection e.isFrame u (z t) (F t)))
            ⟨contMDiff_const, hS t⟩).1.continuous),
        ← fieldInner_orbitDirection hn (hzt t) (hS t) (hFt t)]
      exact add_nonneg (hf t) (integral_nonneg fun y => add_nonneg real_inner_self_nonneg
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => mul_self_nonneg _)))
  subst hF0
  funext t
  refine FrameFields.ext' (extendedSection.symm.injective ((Prod.ext (funext fun y =>
    (hd t y).unique (hasDerivAt_const t (0 : ℝ))) ?_).trans (map_zero extendedSection.symm).symm))
  rw [h3 t, Pi.zero_apply, orbitDirection_zero, neg_zero]
  rfl

/-- **Each variation comes from a solution** of the extended equation, up to gauge directions. -/
theorem IsFlowLine.exists_solution
    (hx : IsMonopole e.isFrame u q x ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun x))
    (hy : IsMonopole e.isFrame u q y ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun y))
    {w : ℝ → MonopoleFloer.Field Y} (hw : DecaysBetween e.isFrame u x y w)
    (h0 : pairFlow e.isFrame u q z w = 0) :
    ∃ r > 0, ∃ v ∈ InstantonKnot.weightedPaths hT (-r) r,
      InstantonKnot.SolvesPath (freeOperator hn) (fun t => pairTerm hn hq.isSmoothMap
        (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) 0 v ∧
      ∃ F : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily F ∧
        (∀ t y, HasDerivAt (fun s => F s y) ((extendedSection.symm (v t)).1 y) t) ∧
        ∀ t, w t = (extendedSection.symm (v t)).2 + orbitDirection e.isFrame u (z t) (F t) := by
  obtain ⟨hws, ⟨f, hf, hl⟩, f', hf', hr⟩ := hw
  have hzt := isSmoothField_slice hz.smooth
  -- a path of functions with the limits of the variation
  set F : ℝ → Y → ℝ := fun t y => f y + Real.smoothTransition t * (f' y - f y) with hF
  have hFs : FarTopology.InstantonClosed.IsSmoothFamily F :=
    (hf.comp contMDiff_snd).add ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
      ((hf'.sub hf).comp contMDiff_snd))
  have hS := isSmoothFamily_orbitDirection (e := e) hn hz.smooth hFs
  have hl0 : ∀ t ≤ 0, F t = f := fun t ht => funext fun y => by
    simp [hF, Real.smoothTransition.zero_of_nonpos ht]
  have hr0 : ∀ t, 1 ≤ t → F t = f' := fun t ht => funext fun y => by
    simp [hF, Real.smoothTransition.one_of_one_le ht]
  have hlim : ∀ {l : Filter ℝ} {x : MonopoleFloer.Field Y} {f : Y → ℝ}, IsSmoothField x →
      TendsToField e.toFun l z x → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → (∀ᶠ t in l, F t = f) →
        TendsToField e.toFun l w (orbitDirection e.isFrame u x f) →
          TendsToField e.toFun l (fun t => w t - orbitDirection e.isFrame u (z t) (F t)) 0 :=
    fun {l x f} hx hlx hf h1 hl => by
      have h2 := tendsToField_orbitDirection hn hzt hx hlx
        (FarTopology.InstantonClosed.contMDiff_slice hFs) hf fun L ε hε => by
          filter_upwards [h1] with t ht y
          rwa [ht, sub_self, norm_zero]
      have hSf := isSmoothField_orbitDirection (he := e.isFrame) hf hn hx
      simpa only [sub_self] using tendsToField_sub e.isFrame (isSmoothField_slice hws)
        (isSmoothField_slice hS) hSf hSf hl h2
  set w' : ℝ → MonopoleFloer.Field Y := fun t => w t - orbitDirection e.isFrame u (z t) (F t)
  have hws' : IsSmoothFamily w' := ⟨hws.1.sub hS.1, hws.2.sub hS.2⟩
  have hg := FarTopology.InstantonClosed.contMDiff_timeDeriv hFs
  have hg0 : ∀ t, 2 ≤ |t| → (fun y => deriv (fun s => F s y) t) = 0 := fun t ht => by
    have key : ∀ {f : Y → ℝ}, (∀ᶠ s in 𝓝 t, F s = f) → (fun y => deriv (fun s => F s y) t) = 0 :=
      fun {f} h => funext fun y => (EventuallyEq.deriv_eq (f := fun _ => f y)
        (h.mono fun s hs => congrFun hs y)).trans (deriv_const t _)
    rcases le_abs'.1 ht with h1 | h1
    · exact key ((eventually_lt_nhds (show t < 0 by linarith)).mono fun s hs => hl0 s hs.le)
    · exact key ((eventually_gt_nhds (show 1 < t by linarith)).mono fun s hs => hr0 s hs.le)
  have hwg : ∀ t, pairFlow e.isFrame u q z w' t =
      -orbitDirection e.isFrame u (z t) (fun y => deriv (fun s => F s y) t) := fun t => by
    have h1 := pairFlow_add hn hq.isSmoothMap hzt hws' hS t
    rw [pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow hFs] at h1
    refine eq_neg_of_add_eq_zero_left (h1.symm.trans ?_)
    simp only [w', sub_add_cancel]
    exact congrFun h0 t
  obtain ⟨θ, hθ, r, hr', v, hv, hs, hvp⟩ := hz.exists_gaugeFixing hu hu0 hT hq hx hy hws'
    (hlim hx.1.smooth hz.tendsto_atBot hf ((eventually_le_atBot 0).mono hl0) hl)
    (hlim hy.1.smooth hz.tendsto_atTop hf' ((eventually_ge_atTop 1).mono hr0) hr) hg hg0 hwg
  refine ⟨r, hr', v, hv, hs, fun t => F t + θ t, hFs.add hθ, fun t y => ?_, fun t => ?_⟩
  · rw [hvp]
    exact (FarTopology.InstantonClosed.hasDerivAt_timePartial hFs t y).add
      (FarTopology.InstantonClosed.hasDerivAt_timePartial hθ t y)
  · have h1 := orbitDirection_add_smul (e := e) (u := u) (x := z t)
      (FarTopology.InstantonClosed.contMDiff_slice hFs t)
      (FarTopology.InstantonClosed.contMDiff_slice hθ t) 1
    rw [one_smul, one_smul] at h1
    rw [hvp, h1]
    simp only [w']
    abel

end FurtherProofs.MonopoleKnot
