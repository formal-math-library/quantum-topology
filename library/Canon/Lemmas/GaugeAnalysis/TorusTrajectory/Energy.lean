/-
No decaying solution along the diagonal without constant part.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantKernel
import Canon.Lemmas.GaugeAnalysis.TorusTrajectory.OperatorBound

/-!
# Solutions without constant part

Let `L₀` be the extended Hessian of the trivial connection of the flat torus and `w` solve
`w' = σ L(t) w`, `σ = ± 1`, with `L(t)` the Hessian at a diagonal connection and `w t` orthogonal
to the constants.  Then `σ ⟪L₀ w, w⟫` increases at least as `2/3 ‖L₀ w‖²`, as `L(t) - L₀` is at
most `4` and `L₀` at least `6`, so it is zero if it tends to zero at both ends.

## Main results

* `GaugeAnalysis.TorusTrajectory.eq_zero_of_isMeanZero_path`: such a solution vanishes.
* `GaugeAnalysis.TorusTrajectory.eq_zero_of_isMeanZero_kernel`: nor has the Hessian such a kernel.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open MeasureTheory Set Filter
open Manifold (FlatTorus)
open InstantonFloer.Closed
open FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis.TorusTrajectory

/-- The derivative of the pairing of two smooth paths of fields. -/
theorem hasDerivAt_inner_path {v v' w w' : ℝ → PairFields torusModel}
    (hv : IsSmoothPairPath fun t => toPair (v t))
    (hv' : ∀ t, timeDeriv (fun t => toPair (v t)) t = toPair (v' t))
    (hw : IsSmoothPairPath fun t => toPair (w t))
    (hw' : ∀ t, timeDeriv (fun t => toPair (w t)) t = toPair (w' t)) (s : ℝ) :
    HasDerivAt (fun r => ⟪v r, w r⟫) (⟪v' s, w s⟫ + ⟪v s, w' s⟫) s := by
  have hn : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × FlatTorus 3 => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h := hasDerivAt_inner_reflect hv hv' (w := fun t => w (-t)) (w' := fun t => -w' (-t))
    ⟨hw.1.comp hn, fun a => (hw.2 a).comp hn⟩ (fun t => by
      rw [map_neg, ← hw' (-t)]
      exact Prod.ext (funext fun x => deriv_comp_neg (f := fun s => (toPair (w s)).1 x) t)
        (funext fun a => funext fun x => deriv_comp_neg (f := fun s => (toPair (w s)).2 a x) t))
    0 s
  simpa using h

/-- The extended Hessian of the trivial connection along a smooth path. -/
theorem timeDeriv_extendedHessianEnd_zero {v v' : ℝ → PairFields torusModel}
    (hv : IsSmoothPairPath fun t => toPair (v t))
    (hv' : ∀ t, timeDeriv (fun t => toPair (v t)) t = toPair (v' t)) :
    let L := extendedHessianEnd (e := torusModel) (isConnection_diagForm 0)
    IsSmoothPairPath (fun t => toPair (L (v t))) ∧
      ∀ t, timeDeriv (fun t => toPair (L (v t))) t = toPair (L (v' t)) := by
  intro L
  have hL : ∀ u, toPair (L u) =
      (fun x => -∑ a, Manifold.frameDeriv torusModel.toFun a ((toPair u).2 a) x,
        fun a x => Manifold.frameDeriv torusModel.toFun a (toPair u).1 x +
          (Manifold.frameDeriv torusModel.toFun (a + 1) ((toPair u).2 (a + 2)) x -
            Manifold.frameDeriv torusModel.toFun (a + 2) ((toPair u).2 (a + 1)) x)) := fun u => by
    rw [toPair_extendedHessianEnd]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, diagForm, torusModel_frameDivergence, Ring.lie_def,
        OrientedFrame.deriv]
    · simp [extendedHessian, covDeriv, starCovCurl, diagForm, torusModel_structureFunction,
        Ring.lie_def, OrientedFrame.deriv]
  have hd1 := contMDiff_deriv_family torusModel (F := fun t => (toPair (v t)).1) hv.1
  have hd2 := fun c a => contMDiff_deriv_family torusModel (F := fun t => (toPair (v t)).2 c)
    (hv.2 c) a
  simp only [hL]
  refine ⟨⟨(contMDiff_finsetSum fun a _ => hd2 a a).neg,
    fun a => (hd1 a).add ((hd2 (a + 2) (a + 1)).sub (hd2 (a + 1) (a + 2)))⟩, fun t => ?_⟩
  rw [← hv' t]
  exact Prod.ext
    (funext fun x => ((HasDerivAt.fun_sum fun a _ =>
      hasDerivAt_deriv_family torusModel (hv.2 a) a t x).neg).deriv)
    (funext fun a => funext fun x => ((hasDerivAt_deriv_family torusModel hv.1 a t x).add
      ((hasDerivAt_deriv_family torusModel (hv.2 (a + 2)) (a + 1) t x).sub
        (hasDerivAt_deriv_family torusModel (hv.2 (a + 1)) (a + 2) t x))).deriv)

variable {P : PerturbationFamily torusModel} {π : P.Element}

/-- The pairing of the trivial Hessian with the Hessian on the diagonal is positive. -/
theorem le_inner_hessianEnd_diag (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) {w : PairFields torusModel} (hw : IsMeanZero w) :
    1 / 3 * ‖extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w‖ ^ 2 ≤
      ⟪extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w,
        hessianEnd P π (isConnection_diagForm s) w⟫ := by
  set a := extendedHessianEnd (e := torusModel) (isConnection_diagForm 0) w with ha
  set b := hessianEnd P π (isConnection_diagForm s) w
  have h1 : ‖b - a‖ ≤ 4 * ‖w‖ := norm_hessianEnd_diag_sub_le h hs w
  have h2 : 6 * ‖w‖ ≤ ‖a‖ := le_norm_extendedHessianEnd_zero hw
  have h3 := abs_real_inner_le_norm a (b - a)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h3
  nlinarith [neg_le_of_abs_le h3, norm_nonneg a, norm_nonneg (b - a)]

/-- The Hessian on the diagonal has no kernel orthogonal to the constants. -/
theorem eq_zero_of_isMeanZero_kernel (h : IsAxisPerturbation P π) {s : ℝ}
    (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) {w : PairFields torusModel} (hw : IsMeanZero w)
    (h0 : hessianEnd P π (isConnection_diagForm s) w = 0) : w = 0 := by
  have h1 := le_inner_hessianEnd_diag h hs hw
  rw [h0, inner_zero_right] at h1
  have h2 := le_norm_extendedHessianEnd_zero hw
  exact norm_le_zero_iff.1 (by nlinarith)

/-- **A decaying solution without constant part vanishes.** -/
theorem eq_zero_of_isMeanZero_path (h : IsAxisPerturbation P π) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s : ℝ → ℝ} (hs : ∀ t, s t ∈ Icc (1 / 16 : ℝ) (1 / 8)) {w : ℝ → PairFields torusModel}
    (hw : IsSmoothPairPath fun t => toPair (w t))
    (hd : ∀ t, timeDeriv (fun t => toPair (w t)) t =
      toPair (σ • hessianEnd P π (isConnection_diagForm (s t)) (w t)))
    (hmz : ∀ t, IsMeanZero (w t))
    (hlim : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → Tendsto (fun t => ‖w t‖) l (𝓝 0) ∧
      Tendsto (fun t => ‖hessianEnd P π (isConnection_diagForm (s t)) (w t)‖) l (𝓝 0)) :
    ∀ t, w t = 0 := by
  set L := extendedHessianEnd (e := torusModel) (isConnection_diagForm 0)
  set H := fun t => hessianEnd P π (isConnection_diagForm (s t)) (w t)
  obtain ⟨hLs, hLd⟩ := timeDeriv_extendedHessianEnd_zero hw hd
  set Q : ℝ → ℝ := fun t => σ * ⟪L (w t), w t⟫
  have hQ : ∀ t, HasDerivAt Q (2 * ⟪L (w t), H t⟫) t := fun t => by
    refine ((hasDerivAt_inner_path hLs hLd hw hd t).const_mul σ).congr_deriv ?_
    rw [isSymmetric_extendedHessianEnd (isConnection_diagForm 0) _ (w t),
      real_inner_comm (L (w t)), inner_smul_right]
    show σ * (σ * ⟪L (w t), H t⟫ + σ * ⟪L (w t), H t⟫) = _
    rcases hσ with rfl | rfl <;> ring
  have hpos : ∀ t, 1 / 3 * ‖L (w t)‖ ^ 2 ≤ ⟪L (w t), H t⟫ := fun t =>
    le_inner_hessianEnd_diag h (hs t) (hmz t)
  have hmono : Monotone Q := monotone_of_hasDerivAt_nonneg hQ fun t => by
    show (0 : ℝ) ≤ 2 * ⟪L (w t), H t⟫
    nlinarith [hpos t, sq_nonneg ‖L (w t)‖]
  have htend : ∀ l : Filter ℝ, l = atBot ∨ l = atTop → Tendsto Q l (𝓝 0) := fun l hl => by
    obtain ⟨h1, h2⟩ := hlim l hl
    refine squeeze_zero_norm (fun t => ?_)
      (by simpa using (h2.add (h1.const_mul 4)).mul h1)
    have hLw : ‖L (w t)‖ ≤ ‖H t‖ + 4 * ‖w t‖ := by
      refine (norm_le_insert (H t) (L (w t))).trans (add_le_add le_rfl ?_)
      exact norm_hessianEnd_diag_sub_le h (hs t) (w t)
    calc ‖Q t‖ = |⟪L (w t), w t⟫| := by
          rcases hσ with rfl | rfl <;> simp [Q]
      _ ≤ _ := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hLw (norm_nonneg _))
  have h0 : ∀ t, Q t = 0 := fun t => le_antisymm
    (ge_of_tendsto (htend atTop (.inr rfl)) (eventually_atTop.2 ⟨t, fun r hr => hmono hr⟩))
    (le_of_tendsto (htend atBot (.inl rfl)) (eventually_atBot.2 ⟨t, fun r hr => hmono hr⟩))
  intro t
  have h1 : 2 * ⟪L (w t), H t⟫ = 0 := (hQ t).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (.of_forall h0))
  have h2 : ‖L (w t)‖ ^ 2 ≤ 0 := by linarith [hpos t]
  have h3 := le_norm_extendedHessianEnd_zero (hmz t)
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (L (w t))])

end GaugeAnalysis.TorusTrajectory

end
