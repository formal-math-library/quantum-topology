/-
Norms of pairs, and functions whose composition with the projection is smooth.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.Sections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Norms and smoothness over the complement of a link

The norm of a pair for the Gram matrices is its length in the orthonormal frame.  The manifold is
locally diffeomorphic to the sphere over the given part, so a function is smooth there if it is a
smooth section over the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.norm_readPair`: norms.
* `FurtherProofs.InstantonKnot.IsReading.smoothOn_of_isSmoothAt`: smoothness.
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace
open Set SingularInstanton Manifold Filter Topology Module

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

/-- The turning matrices determine the inverse of the Gram matrix. -/
theorem transpose_mul_self (h : IsReading V G A₀ R F p) {x : ℍ[ℝ]} (hx : x ∈ V) :
    (R x)ᵀ * R x = (G x)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have h1 := h.mul_mul_transpose hx
  rwa [Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc] at h1

/-- **The norm of a pair** is its length in the orthonormal frame. -/
theorem norm_readPair (h : IsReading V G A₀ R F p) (u : Pair) (hy : p y ∈ V) :
    ‖readPair R p u y‖ = pairNorm G u (p y) := by
  rw [pairNorm, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  refine congrArg Real.sqrt (congrArg₂ (· + ·) rfl ?_)
  have h1 (a d : Fin 3) : (G (p y))⁻¹ a d = ∑ i, R (p y) i a * R (p y) i d := by
    rw [← h.transpose_mul_self hy, Matrix.mul_apply]
    rfl
  show ‖readForm R p u.2 y‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [readForm, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  ring

variable [I.Boundaryless]

/-- A local inverse of the projection, extended to be constant along rays. -/
theorem exists_section (h : IsReading V G A₀ R F p) (hy : p y ∈ V) : ∃ Ψ : ℍ[ℝ] → E,
    ContDiffAt ℝ ∞ Ψ (p y) ∧ (∀ᶠ z in 𝓝 y, Ψ (p z) = extChartAt I y z) ∧
      ∀ᶠ x in 𝓝 (p y), p ((extChartAt I y).symm (Ψ x)) = ‖x‖⁻¹ • x := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  set z₀ := extChartAt I y y
  set q : E → ℍ[ℝ] := p ∘ (extChartAt I y).symm
  have hq0 : q z₀ = p y := congrArg p (extChartAt_to_inv y)
  have hq : ContDiffAt ℝ ∞ q z₀ := (h.contMDiff.contMDiffAt.comp z₀
    ((contMDiffOn_extChartAt_symm y).contMDiffAt (extChartAt_target_mem_nhds y))).contDiffAt
  let B : Basis (Fin 3) ℝ E := (T.isLocalFrameOn k).toBasisAt hk
  have hB (i : Fin 3) : fderiv ℝ q z₀ (B i) = ∑ a, R (p y) i a • (p y * imUnit a) := by
    have h2 : B i = T.frame i y := by
      refine (IsLocalFrameOn.toBasisAt_coe _ hk i).trans ?_
      simp [(h1 y hk).2.1, Matrix.one_apply]
    have h3 := (h.contMDiff.mdifferentiableAt (x := y) (by simp)).mfderiv
    rw [I.range_eq_univ, fderivWithin_univ] at h3
    rw [← h.mfderiv_frame i hy, h3, h2]
    rfl
  have hE : FiniteDimensional ℝ E := .of_basis B
  let L : ℝ × E →L[ℝ] ℍ[ℝ] := (ContinuousLinearMap.fst ℝ ℝ E).smulRight (p y) +
    fderiv ℝ q z₀ ∘L ContinuousLinearMap.snd ℝ ℝ E
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun ⟨s, v⟩ hv => ?_
    set c : Fin 3 → ℝ := ⇑(B.repr v) with hc
    have h2 : fderiv ℝ q z₀ v = p y * ∑ a, (c ᵥ* R (p y)) a • imUnit a := by
      conv_lhs => rw [← B.sum_repr v]
      simp only [map_sum, map_smul, hB, Finset.smul_sum, smul_smul, Finset.mul_sum, mul_smul_comm,
        Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    have h3 : p y * (s • 1 + ∑ a, (c ᵥ* R (p y)) a • imUnit a) = 0 := by
      rw [mul_add, ← h2, mul_smul_comm, mul_one]
      exact hv
    have h4 := (mul_eq_zero.1 h3).resolve_left (norm_ne_zero_iff.1 (by simp [h.norm_eq_one y]))
    have h5 : s = 0 := by
      simpa [Fin.sum_univ_three, re_imUnit] using congrArg (fun r : ℍ[ℝ] => r.re) h4
    rw [h5, zero_smul, zero_add] at h4
    have h6 := norm_sq_sum_smul_mul_imUnit (x := 1) norm_one (c ᵥ* R (p y))
    simp only [one_mul] at h6
    rw [h4, norm_zero, zero_pow two_ne_zero] at h6
    have h7 := Matrix.eq_zero_of_vecMul_eq_zero (h.det_pos hy).ne'
      (dotProduct_self_eq_zero.1 h6.symm)
    have h8 : v = 0 := B.repr.map_eq_zero_iff.1 (DFunLike.coe_injective h7)
    rw [h5, h8]
    rfl
  have hn : finrank ℝ (ℝ × E) = finrank ℝ ℍ[ℝ] := by
    rw [finrank_prod, finrank_self, finrank_eq_card_basis B, Fintype.card_fin,
      Quaternion.finrank_eq_four]
  let e : (ℝ × E) ≃L[ℝ] ℍ[ℝ] := (LinearEquiv.ofInjectiveOfFinrankEq L hL hn).toContinuousLinearEquiv
  have hΦ : ContDiffAt ℝ ∞ (fun r : ℝ × E => r.1 • q r.2) (1, z₀) :=
    contDiffAt_fst.smul (ContDiffAt.comp (g := q) (1, z₀) hq contDiffAt_snd)
  have he : HasFDerivAt (fun r : ℝ × E => r.1 • q r.2) (e : ℝ × E →L[ℝ] ℍ[ℝ]) (1, z₀) := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1 : ℝ), z₀))).smul
      ((hq.differentiableAt (by simp)).hasFDerivAt.comp (1, z₀) hasFDerivAt_snd)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun r => ?_)
    show (1 : ℝ) • fderiv ℝ q z₀ r.2 + r.1 • q z₀ = r.1 • p y + fderiv ℝ q z₀ r.2
    rw [one_smul, hq0, add_comm]
  have h2 : (1 : ℝ) • q z₀ = p y := by rw [one_smul, hq0]
  have h3 := hΦ.to_localInverse he (by simp)
  have h4 := hΦ.localInverse_apply_image he (by simp)
  have h5 := (hΦ.hasStrictFDerivAt' he (by simp)).eventually_right_inverse
  simp only [h2] at h3 h4 h5
  refine ⟨fun x => (hΦ.localInverse he (by simp) x).2, contDiffAt_snd.comp (p y) h3, ?_, ?_⟩
  · have h6 := (continuousAt_const (y := (1 : ℝ))).prodMk (continuousAt_extChartAt (I := I) y)
    filter_upwards [h6.eventually (hΦ.hasStrictFDerivAt' he (by simp)).eventually_left_inverse,
      extChartAt_source_mem_nhds (I := I) y] with z hz hz'
    have h7 : (1 : ℝ) • q (extChartAt I y z) = p z :=
      (one_smul ℝ _).trans (congrArg p ((extChartAt I y).left_inv hz'))
    exact congrArg Prod.snd (h7 ▸ hz)
  have h6 : ∀ᶠ x in 𝓝 (p y), 0 < (hΦ.localInverse he (by simp) x).1 :=
    (contDiffAt_fst.comp (p y) h3).continuousAt.eventually_const_lt (by simp [h4])
  filter_upwards [h5, h6] with x hx hx0
  set r := hΦ.localInverse he (by simp) x
  have h7 : r.1 • q r.2 = x := hx
  have h8 : ‖x‖ = r.1 := by
    rw [← h7, norm_smul, Real.norm_of_nonneg hx0.le]
    exact (congrArg _ (h.norm_eq_one _)).trans (mul_one _)
  rw [h8, ← h7, inv_smul_smul₀ hx0.ne']
  rfl

/-- **Smoothness downstairs.** -/
theorem smoothOn_of_isSmoothAt (h : IsReading V G A₀ R F p) (hV : V ⊆ range p) {g : ℍ[ℝ] → ℍ[ℝ]}
    (hg : ∀ y, p y ∈ V → F.IsSmoothAt (g ∘ p) y) : SmoothOn g V := by
  intro x hx
  obtain ⟨y, hy⟩ := hV hx
  have hyV : p y ∈ V := hy ▸ hx
  have hx0 : x ≠ 0 := fun h0 => by
    have := h.norm_eq_one y
    simp [hy, h0] at this
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hyV
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.exists_section hyV
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (g ∘ p) y := by
    refine ((MetricBundle.isSmoothAt_iff hk).1 (hg y hyV)).congr_of_eventuallyEq ?_
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using ((h1 z hz).2.2.1 _).symm
  have h3 : ContDiffAt ℝ ∞ (g ∘ p ∘ (extChartAt I y).symm) (Ψ (p y)) := by
    rw [hΨ0.self_of_nhds]
    refine (ContMDiffAt.comp (g := g ∘ p) _ ?_ ((contMDiffOn_extChartAt_symm y).contMDiffAt
      (extChartAt_target_mem_nhds y))).contDiffAt
    rwa [extChartAt_to_inv]
  have h4 : ContDiffAt ℝ ∞ (fun x => g (‖x‖⁻¹ • x)) (p y) :=
    (h3.comp (p y) hΨ).congr_of_eventuallyEq (hΨ1.mono fun x hx => congrArg g hx.symm)
  rw [hy] at h4
  refine ((ContDiffAt.comp (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) x h4 (contDiffAt_inv_norm_smul hx0)
    ).congr_of_eventuallyEq (.of_forall fun x => ?_)).contDiffWithinAt
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · simp [norm_inv_norm_smul hx]

end FurtherProofs.InstantonKnot.IsReading
