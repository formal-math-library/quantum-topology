/-
The solid tori at the end are asymptotic to the cone over the unit conormal.
-/
import Canon.Lemmas.Geometry.Conifold.Conormal
import Canon.Lemmas.Geometry.Conifold.EndTorus

/-!
# Asymptotics of the solid tori at the end

In the coordinates at the ends the point `(θ, e^{σ + iφ})` of a solid torus is the point
`(θ, 0, σ, e^{iφ})` up to an error that decays exponentially in `σ` with all derivatives.  Moved
back by the radial flow it therefore converges exponentially to the image of the point
`(θ, 0, 0, e^{iφ})` of the unit conormal, with all derivatives.

## Main results

* `ConifoldTransition.IsKnotFrame.isAsymptoticToCone_endChart`,
  `ConifoldTransition.IsKnotFrame.isAsymptoticToCone_endTorus`: the asymptotics.
-/

open scoped ContDiff RealInnerProductSpace
open Real Set

noncomputable section

namespace ConifoldTransition

/-- The limit point is linear plus periodic in the angle. -/
theorem endLimit_eq (x : ℝ × ℝ × ℝ) :
    endLimit x = (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℝ × ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x +
      (0, 0, 0, Complex.exp (x.2.1 * Complex.I)) := by
  simp [endLimit]

theorem contDiff_endLimit : ContDiff ℝ ∞ endLimit := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => Complex.exp (x.2.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp
  exact contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_const.prodMk h))

/-- A linear map plus the angular part of the limit point has bounded derivatives. -/
theorem derivBoundOn_fderiv_add_angle (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ × ℝ × ℂ) (N : ℕ)
    (S : Set (ℝ × ℝ × ℝ)) : DerivBoundOn N (fun _ => 1)
      (fderiv ℝ fun x => L x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))) S := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      ((0, 0, 0, Complex.exp (x.2.1 * Complex.I)) : ℝ × ℂ × ℝ × ℂ) :=
    contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp))
  refine DerivBoundOn.fderiv_add_periodic L h
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_singleton))
    (K := {(0 : ℝ)} ×ˢ (Icc 0 (2 * π) ×ˢ {(0 : ℝ)})) (fun x _ => ?_) N
  refine ⟨(x.1, toIcoDiv two_pi_pos 0 x.2.1 * (2 * π), x.2.2), ⟨by simp, ?_, by simp⟩, fun y => ?_⟩
  · have h := toIcoMod_mem_Ico two_pi_pos 0 x.2.1
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
    exact Ico_subset_Icc_self h
  · simp [add_mul, Complex.exp_add]
    rw [mul_assoc]
    exact Complex.exp_int_mul_two_pi_mul_I _

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

namespace IsKnotFrame

variable (hF : IsKnotFrame γ T e₁ e₂)
include hF

variable {ℓ : (ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ} {ε τ : ℝ} {φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}

/-- The end tori in the chart, moved back by the Liouville flow, converge exponentially with all
derivatives to the unit conormal. -/
theorem isAsymptoticToCone_endChart (hℓ : ∀ x, ℓ x = x.2.2.1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) (hφe : ∀ x, φ (x + (2 * π, 0, 0, 0)) = φ x + (2 * π, 0, 0, 0))
    (hφb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => φ x - x) univ) :
    IsAsymptoticToCone (unitConormal γ)
      (fun x => chartMap γ T e₁ e₂ (φ (endPoint τ (x.1, exp (-τ) • x.2)))) := by
  obtain ⟨hper, hZimm, hZinj⟩ := hF.unitConormalTorus_facts
  refine ⟨_, fun r => ⟨r, subset_rfl, subset_rfl⟩, 1, one_pos,
    fun x _ => ⟨(hF.chartMap_mem _).1, hF.chartMap_snd_ne_zero _⟩,
    fun t v _ => by rw [endPoint_periodic, hφe, hF.chartMap_periodic],
    ((hF.contDiff_chartMap.comp hφ).comp ((contDiff_endPoint τ).comp
      (contDiff_fst.prodMk (contDiff_snd.const_smul (exp (-τ)))))).contDiffOn,
    ε, unitConormalTorus γ e₁ e₂, hε,
    hF.contDiff_unitConormalTorus, hper, hZimm, hZinj, hF.unitConormalTorus_mem,
    hF.liouvilleOneForm_unitConormalTorus, hF.range_unitConormalTorus, fun k => ?_⟩
  have hlim : ∀ a b : ℝ, unitConormalTorus γ e₁ e₂ (a, b) =
      chartMap γ T e₁ e₂ (endLimit (a, b, 0)) := fun a b => by
    simp only [endLimit, hF.chartMap_unit, unitConormalTorus]
  simp only [hlim]
  -- the decay: write the coordinates as the limit point plus a small displacement
  set S : Set (ℝ × ℝ × ℝ) := {x | 0 ≤ x.2.2}
  set d : ℝ × ℝ × ℝ → ℝ × ℂ × ℝ × ℂ := fun x => endDeviation (x.2.1, exp τ * exp (-x.2.2))
  set L' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℂ × ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℂ).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0))
  set m : ℝ × ℝ × ℝ → ℝ × ℂ × ℝ × ℂ := fun x =>
    (L' x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))) + d x
  have hm : ∀ x, m x = endPoint τ (x.1, exp (-τ) • Complex.exp (x.2.2 + x.2.1 * Complex.I)) :=
    fun x => by
      rw [endPoint_exp]
      simp [m, d, L', endLimit]
  have hd : ContDiff ℝ ∞ d := by
    have h : d = fun x => endPoint τ (x.1, exp (-τ) • Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
        endLimit x - (0, 0, x.2.2, 0) := funext fun x => by
      rw [endPoint_exp]
      simp only [d]
      abel
    rw [h]
    exact (((contDiff_endPoint τ).comp (contDiff_fst.prodMk ((contDiff_const (c := exp (-τ))).smul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp))).sub
      contDiff_endLimit).sub
      (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_snd.snd.prodMk contDiff_const)))
  have hlin : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      L' x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I)) :=
    L'.contDiff.add (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp)))
  have hmc : ContDiff ℝ ∞ m := hlin.add hd
  set w : ℝ × ℝ × ℝ → ℝ := fun x => exp (-ε * x.2.2)
  have hw : ∀ x ∈ S, 0 ≤ w x := fun x _ => (exp_pos _).le
  have hw1 : ∀ x ∈ S, w x ≤ 1 := fun x hx =>
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε.le) hx)
  have hdb : ∀ M, DerivBoundOn M w d S := fun M =>
    (derivBoundOn_endDeviation τ M).mono_weight (fun x _ => (exp_pos _).le) (K := 1) fun x hx => by
      rw [one_mul]
      exact exp_le_exp.2 (by nlinarith [show 0 ≤ x.2.2 from hx])
  have hmd : ∀ M, DerivBoundOn M (fun _ => 1) (fderiv ℝ m) S := fun M => by
    refine (DerivBoundOn.add isOpen_univ (subset_univ _)
      (hlin.fderiv_right (m := ∞) (by simp)).contDiffOn
      (hd.fderiv_right (m := ∞) (by simp)).contDiffOn (derivBoundOn_fderiv_add_angle L' M S)
      ((hdb (M + 1)).fderiv.mono_weight hw (K := 1) fun x hx => by simpa using hw1 x hx)
      ).congr_eventuallyEq fun x _ => Filter.Eventually.of_forall fun y => ?_
    exact fderiv_fun_add (hlin.differentiable (by simp) y) (hd.differentiable (by simp) y)
  set g : ℝ × ℝ × ℝ → ℝ × ℂ × ℝ × ℂ := fun x => d x + (φ (m x) - m x)
  have hgc : ContDiff ℝ ∞ g := hd.add ((hφ.sub contDiff_id).comp hmc)
  have hgb : ∀ M, DerivBoundOn M w g S := fun M => by
    refine DerivBoundOn.add isOpen_univ (subset_univ _) hd.contDiffOn
      ((hφ.sub contDiff_id).comp hmc).contDiffOn (hdb M) ?_
    refine DerivBoundOn.comp (v := FlowDecay.weight ε ℓ) (T := univ) isOpen_univ (subset_univ _)
      isOpen_univ Subset.rfl (hφ.sub contDiff_id).contDiffOn hmc.contDiffOn (mapsTo_univ _ _)
      (mapsTo_univ _ _) (fun y _ => FlowDecay.weight_nonneg ε ℓ y) (K := 1) (fun x hx => ?_)
      (hφb M) (hmd M)
    have hs : x.2.2 ≤ ℓ (m x) := by
      have h : 0 ≤ log (1 + (exp τ * exp (-x.2.2)) ^ 2) / 2 :=
        div_nonneg (log_nonneg (le_add_of_nonneg_right (sq_nonneg _))) two_pos.le
      simpa [hℓ, m, L', d, endDeviation] using h
    rw [one_mul]
    exact exp_le_exp.2 (mul_le_mul_of_nonpos_left (hs.trans (le_max_left _ _))
      (neg_nonpos.2 hε.le))
  obtain ⟨C, hC0, hC⟩ := (hgb 0).exists_le hw
  have hb2 : ∀ x, ‖(endLimit x).2‖ ≤ 1 := fun x => by
    simp [endLimit, Prod.norm_def, Complex.norm_exp_ofReal_mul_I]
  have key := DerivBoundOn.comp_add_sub_comp (b := endLimit) (g := g) (w := w)
    isOpen_univ (subset_univ S) isOpen_univ
    (subset_univ (univ ×ˢ Metric.closedBall (0 : ℂ × ℝ × ℂ) (1 + C)))
    (convex_univ.prod (convex_closedBall _ _)) contDiff_endLimit.contDiffOn hgc.contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun x _ => ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hb2 x).trans (le_add_of_nonneg_right hC0)⟩)
    (fun x hx => ⟨mem_univ _, by
      rw [Metric.mem_closedBall, dist_zero_right, Pi.add_apply, Prod.snd_add]
      refine (norm_add_le _ _).trans (add_le_add (hb2 x) ((norm_snd_le _).trans ?_))
      have h := hC 0 le_rfl x hx
      rw [norm_iteratedFDeriv_zero] at h
      exact h.trans (mul_le_of_le_one_right hC0 (hw1 x hx))⟩)
    hw hw1 (N := k)
    (by
      rw [show endLimit = fun x => (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℝ × ℂ)).comp
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))
        from funext endLimit_eq]
      exact derivBoundOn_fderiv_add_angle _ k S)
    (hgb (k + 1)) (chartMap γ T e₁ e₂) hF.contDiff_chartMap.contDiffOn
    (derivBoundOn_periodicTube hF.contDiff_chartMap hF.chartMap_periodic (1 + C) (k + 1))
  obtain ⟨C', hC'⟩ := key.exists_bound k le_rfl
  refine ⟨C', fun θ a s hs => le_of_eq_of_le ?_ (hC' (θ, a, s) (one_lt_exp_iff.1 hs).le)⟩
  congr 2
  funext x
  rw [← chartMap_add_radial, ← hm]
  congr 2
  have h1 : (0, 0, -x.2.2, 0) =
      endLimit x - (L' x + (0, 0, 0, Complex.exp (x.2.1 * Complex.I))) := by
    simp [L', endLimit]
  rw [h1]
  simp only [g, m]
  abel

/-- The end tori are asymptotic in the resolved conifold to the cone over the unit conormal. -/
theorem isAsymptoticToCone_endTorus (hℓ : ∀ x, ℓ x = x.2.2.1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) (hφe : ∀ x, φ (x + (2 * π, 0, 0, 0)) = φ x + (2 * π, 0, 0, 0))
    (hφb : ∀ N, DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => φ x - x) univ) :
    IsAsymptoticToConeInConifold (unitConormal γ)
      (fun x => endTorus γ T e₁ e₂ φ τ (x.1, exp (-τ) • x.2)) :=
  ⟨_, hF.isAsymptoticToCone_endChart hℓ hε hε1 hφ hφe hφb, 0, fun _ _ => rfl⟩

end IsKnotFrame

end ConifoldTransition
