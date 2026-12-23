/-
Local inverses of the projection to a cobordism, and functions whose composition with it is smooth.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smoothness over the complement of a surface

A manifold over an open part of `ℝ × S³` is locally diffeomorphic to it.  So a function is smooth
over this part if it is a smooth section over the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.exists_section`: local inverses.
* `FurtherProofs.InstantonKnot.IsCobordismReading.contDiffAt_of_isSmoothAt`,
  `FurtherProofs.InstantonKnot.IsCobordismReading.isSmoothOver_of_isSmoothAt`: smoothness.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set SingularInstanton Module

noncomputable section

namespace FurtherProofs.InstantonKnot.IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]} {y : N}

variable [I.Boundaryless]

/-- A local inverse of the projection, extended to be constant along rays. -/
theorem exists_section (h : IsCobordismReading W G A₀ R F p) (hy : (p y).2 ∈ W (p y).1) :
    ∃ Ψ : ℝ × ℍ[ℝ] → E, ContDiffAt ℝ ∞ Ψ (p y) ∧ (∀ᶠ z in 𝓝 y, Ψ (p z) = extChartAt I y z) ∧
      ∀ᶠ x in 𝓝 (p y), p ((extChartAt I y).symm (Ψ x)) = (x.1, ‖x.2‖⁻¹ • x.2) := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  set z₀ := extChartAt I y y
  set q : E → ℝ × ℍ[ℝ] := p ∘ (extChartAt I y).symm
  have hq0 : q z₀ = p y := congrArg p (extChartAt_to_inv y)
  have hq : ContDiffAt ℝ ∞ q z₀ := (h.contMDiff.contMDiffAt.comp z₀
    ((contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y))).contDiffAt
  let B : Basis (Fin 4) ℝ E := (T.isLocalFrameOn k).toBasisAt hk
  have hB (μ : Fin 4) : fderiv ℝ q z₀ (B μ) = (R (p y).1 (p y).2 μ 0,
      ∑ a : Fin 3, R (p y).1 (p y).2 μ a.succ • ((p y).2 * imUnit a)) := by
    have h2 : B μ = T.frame μ y := by
      refine (IsLocalFrameOn.toBasisAt_coe _ hk μ).trans ?_
      simp [(h1 y hk).2.1, Matrix.one_apply]
    have h3 := (h.contMDiff.mdifferentiableAt (x := y) (by simp)).mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at h3
    rw [← h.mfderiv_frame μ hy, h3, h2]
    rfl
  have hE : FiniteDimensional ℝ E := .of_basis B
  let L : ℝ × E →L[ℝ] ℝ × ℍ[ℝ] := (ContinuousLinearMap.fst ℝ ℝ E).smulRight ((0 : ℝ), (p y).2) +
    fderiv ℝ q z₀ ∘L ContinuousLinearMap.snd ℝ ℝ E
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨s, v⟩ hv => ?_
    set c : Fin 4 → ℝ := ⇑(B.repr v) with hc
    set w := c ᵥ* R (p y).1 (p y).2 with hw
    have h2 : fderiv ℝ q z₀ v = (w 0, (p y).2 * ∑ a : Fin 3, w a.succ • imUnit a) := by
      conv_lhs => rw [← B.sum_repr v]
      simp only [map_sum, map_smul, hB]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, hw, Matrix.vecMul, dotProduct, hc]
      · simp only [Prod.snd_sum, Prod.smul_snd, Finset.smul_sum, smul_smul, Finset.mul_sum,
          mul_smul_comm, hw, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
    have h3 : ((0 : ℝ), s • (p y).2) + (w 0, (p y).2 * ∑ a : Fin 3, w a.succ • imUnit a) = 0 := by
      rw [← h2]
      refine Eq.trans ?_ hv
      simp [L]
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
    have h6 : s • 1 + ∑ a : Fin 3, w a.succ • imUnit a = 0 := by
      refine (mul_eq_zero.1 (?_ : (p y).2 * _ = 0)).resolve_left
        (norm_ne_zero_iff.1 (by simp [h.norm_eq_one y]))
      rw [mul_add, mul_smul_comm, mul_one]
      exact h5
    have h7 : s = 0 := by
      simpa [Fin.sum_univ_three, re_imUnit] using congrArg (fun r : ℍ[ℝ] => r.re) h6
    rw [h7, zero_smul, zero_add] at h6
    have h8 := norm_sq_sum_smul_mul_imUnit (x := 1) norm_one fun a : Fin 3 => w a.succ
    simp only [one_mul] at h8
    rw [h6, norm_zero, zero_pow two_ne_zero] at h8
    have h9 : w = 0 := funext (Fin.cases (by simpa using h4)
      (congrFun (dotProduct_self_eq_zero.1 h8.symm)))
    have h10 := Matrix.eq_zero_of_vecMul_eq_zero (h.det_pos hy).ne' h9
    have h11 : v = 0 := B.repr.map_eq_zero_iff.1 (DFunLike.coe_injective h10)
    rw [h7, h11]
    rfl
  have hn : finrank ℝ (ℝ × E) = finrank ℝ (ℝ × ℍ[ℝ]) := by
    rw [finrank_prod, finrank_prod, finrank_eq_card_basis B, Fintype.card_fin,
      Quaternion.finrank_eq_four]
  let e : (ℝ × E) ≃L[ℝ] ℝ × ℍ[ℝ] :=
    (LinearEquiv.ofInjectiveOfFinrankEq L hL hn).toContinuousLinearEquiv
  have hΦ : ContDiffAt ℝ ∞ (fun r : ℝ × E => ((q r.2).1, r.1 • (q r.2).2)) (1, z₀) := by
    have h2 := ContDiffAt.comp (g := q) ((1, z₀) : ℝ × E) hq contDiffAt_snd
    exact h2.fst.prodMk (contDiffAt_fst.smul h2.snd)
  have he : HasFDerivAt (fun r : ℝ × E => ((q r.2).1, r.1 • (q r.2).2))
      (e : ℝ × E →L[ℝ] ℝ × ℍ[ℝ]) (1, z₀) := by
    have h2 : HasFDerivAt (fun r : ℝ × E => q r.2) (fderiv ℝ q z₀ ∘L .snd ℝ ℝ E) (1, z₀) :=
      HasFDerivAt.comp (g := q) _ (hq.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
    refine (h2.fst.prodMk ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 : ℝ), z₀))).smul
      h2.snd)).congr_fderiv (ContinuousLinearMap.ext fun r => ?_)
    show ((fderiv ℝ q z₀ r.2).1, (1 : ℝ) • (fderiv ℝ q z₀ r.2).2 + r.1 • (q z₀).2) =
      r.1 • ((0 : ℝ), (p y).2) + fderiv ℝ q z₀ r.2
    rw [one_smul, hq0]
    exact Prod.ext (by simp) (add_comm _ _)
  have h2 : ((q z₀).1, (1 : ℝ) • (q z₀).2) = p y := by rw [one_smul, hq0]
  have h3 := hΦ.to_localInverse he (by simp)
  have h4 := hΦ.localInverse_apply_image he (by simp)
  have h5 := (hΦ.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
  simp only [h2] at h3 h4 h5
  refine ⟨fun x => (hΦ.localInverse he (by simp) x).2, contDiffAt_snd.comp (p y) h3, ?_, ?_⟩
  · have h6 := (continuousAt_const (y := (1 : ℝ))).prodMk (continuousAt_extChartAt (I := I) y)
    filter_upwards [h6.eventually (hΦ.hasStrictFDerivAt' he (by simp)).eventually_left_inverse,
      extChartAt_source_mem_nhds (I := I) y] with z hz hz'
    have h7 : ((q (extChartAt I y z)).1, (1 : ℝ) • (q (extChartAt I y z)).2) = p z := by
      rw [one_smul]
      exact congrArg p ((extChartAt I y).left_inv hz')
    exact congrArg Prod.snd (h7 ▸ hz)
  have h6 : ∀ᶠ x in 𝓝 (p y), 0 < (hΦ.localInverse he (by simp) x).1 :=
    (contDiffAt_fst.comp (p y) h3).continuousAt.eventually_const_lt (by simp [h4])
  filter_upwards [h5, h6] with x hx hx0
  set r := hΦ.localInverse he (by simp) x
  have h7 : ((q r.2).1, r.1 • (q r.2).2) = x := hx
  have h8 : ‖x.2‖ = r.1 := by
    rw [← h7, norm_smul, Real.norm_of_nonneg hx0.le]
    exact (congrArg _ (h.norm_eq_one _)).trans (mul_one _)
  rw [h8, ← h7, inv_smul_smul₀ hx0.ne']
  rfl

/-- **Smoothness downstairs** at one point. -/
theorem contDiffAt_of_isSmoothAt (h : IsCobordismReading W G A₀ R F p) (hy : (p y).2 ∈ W (p y).1)
    {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : F.IsSmoothAt (fun z => g (p z).1 (p z).2) y) {q : ℝ × ℍ[ℝ]}
    (hq : (q.1, ‖q.2‖⁻¹ • q.2) = p y) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℍ[ℝ] => g x.1 (‖x.2‖⁻¹ • x.2)) q := by
  have hq0 : q.2 ≠ 0 := fun h0 => by
    have := h.norm_eq_one y
    simp [← hq, h0] at this
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.exists_section hy
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => g (p z).1 (p z).2) y := by
    refine ((MetricBundle.isSmoothAt_iff hk).1 hg).congr_of_eventuallyEq ?_
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using ((h1 z hz).2.2.1 _).symm
  have h3 : ContDiffAt ℝ ∞ ((fun z => g (p z).1 (p z).2) ∘ (extChartAt I y).symm) (Ψ (p y)) := by
    rw [hΨ0.self_of_nhds]
    refine (ContMDiffAt.comp (g := fun z => g (p z).1 (p z).2) _ ?_
      ((contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y))).contDiffAt
    rwa [extChartAt_to_inv]
  have h4 : ContDiffAt ℝ ∞ (fun x : ℝ × ℍ[ℝ] => g x.1 (‖x.2‖⁻¹ • x.2)) (p y) :=
    (h3.comp (p y) hΨ).congr_of_eventuallyEq
      (hΨ1.mono fun x hx => congrArg (fun r : ℝ × ℍ[ℝ] => g r.1 r.2) hx.symm)
  rw [← hq] at h4
  refine (ContDiffAt.comp (f := fun z : ℝ × ℍ[ℝ] => (z.1, ‖z.2‖⁻¹ • z.2)) q h4
    (contDiffAt_fst.prodMk ((contDiffAt_inv_norm_smul hq0).comp q contDiffAt_snd))
      ).congr_of_eventuallyEq (.of_forall fun x => ?_)
  obtain hx | hx := eq_or_ne x.2 0
  · simp [hx]
  · simp [norm_inv_norm_smul hx]

/-- **Smoothness downstairs.** -/
theorem isSmoothOver_of_isSmoothAt (h : IsCobordismReading W G A₀ R F p)
    (hW : ∀ t, ∀ x ∈ W t, (t, x) ∈ range p) {g : ℝ → ℍ[ℝ] → ℍ[ℝ]}
    (hg : ∀ y, (p y).2 ∈ W (p y).1 → F.IsSmoothAt (fun z => g (p z).1 (p z).2) y) :
    IsSmoothOver W g := fun q hq => by
  obtain ⟨y, hy⟩ := hW _ _ hq
  have hyW : (p y).2 ∈ W (p y).1 := hy ▸ hq
  exact (h.contDiffAt_of_isSmoothAt hyW (hg y hyW) hy.symm).contDiffWithinAt

end FurtherProofs.InstantonKnot.IsCobordismReading
