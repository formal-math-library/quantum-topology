/-
Structures of a family converge when the parameters do.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields

/-!
# Limits in a family of structures

The sums of the fields of a family of almost complex structures converge with all derivatives off
the zero section when the coefficients converge, and so do the varied structures.

## Main results

* `KnotContact.IsVariedFamily.tendstoNear_combine`: the sums converge.
* `KnotContact.IsVariedFamily.tendstoNear_vary`: the structures converge.
* `KnotContact.tendstoSmoothlyOn_of_tendstoNear`: the two readings of smooth convergence.
-/

open Set Filter Topology SmoothConvergence
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (fibreScaling punctured isOpen_punctured TendstoSmoothlyOn)

/-- Maps that converge with all derivatives near each point of an open set converge smoothly on
it. -/
theorem tendstoSmoothlyOn_of_tendstoNear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E → F} {g : E → F} {D : Set E}
    (h : ∀ x ∈ D, TendstoNear atTop f g x) : TendstoSmoothlyOn univ D f g := by
  intro k U hU x hx
  obtain ⟨V, hV, hlim⟩ := (h x hx.1).tendstoUniformlyOn_iteratedFDeriv
  simp only [iteratedFDerivWithin_univ]
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hlim k U hU⟩

namespace IsVariedFamily

variable {J W : Phase → Phase →L[ℝ] Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase} {ι : Type*}
  {l : Filter ι} {t : ι → Parameters} {t₀ : Parameters} {x : Phase}

/-- The sums of the fields of a family converge when the coefficients do. -/
theorem tendstoNear_combine (h : IsVariedFamily J W μ) (ht : Tendsto t l (𝓝 t₀)) (hx : x.2 ≠ 0) :
    TendstoNear l (fun i => combine μ (t i)) (combine μ t₀) x := by
  set c : ℝ := ‖x.2‖
  have hc : 0 < c := norm_pos_iff.2 hx
  set V : Set Phase := {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}
  have hV : ∀ y ∈ V, (scaleFibre c y).2 ≠ 0 := fun y hy => smul_ne_zero hc.ne'
    (norm_pos_iff.1 (by linarith [hy.1]))
  have hb (k : ℕ) := exists_norm_iteratedFDerivWithin_tsum_le (μ := fun i => rescale c (μ i))
    (h.bound.comp_index fun i : ℕ => (some i, (⟨c, hc⟩ : Ioi (0 : ℝ)))) isOpen_shell k
  have hs (s : Parameters) : ContDiffOn ℝ ∞ (rescale c (combine μ s)) V := by
    obtain ⟨C, hC⟩ := hb 0
    exact (hC s).1.congr fun x _ => rescale_combine hc.ne' s x
  -- the fields seen after scaling converge near covectors of length one
  have key : TendstoNear l (fun i => rescale c (combine μ (t i))) (rescale c (combine μ t₀))
      (fibreScaling c⁻¹ x) := by
    have h1 : ‖(scaleFibre c⁻¹ x).2‖ = 1 := norm_smul_inv_norm hx
    have h1' : scaleFibre c⁻¹ x ∈ V := by
      rw [mem_ofPred_eq, h1]
      norm_num
    refine ⟨V, isOpen_shell, h1', .of_forall fun i => hs (t i), hs t₀, fun k j _ ε hε => ?_⟩
    obtain ⟨C, hC⟩ := hb j
    have h2 : Tendsto (fun i => C * ‖t i - t₀‖) l (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 ht).const_mul C
    filter_upwards [h2.eventually_lt_const hε] with i hi y hy
    refine lt_of_eq_of_lt ?_ (((hC (t i - t₀)).2 y hy).trans_lt hi)
    rw [← iteratedFDerivWithin_of_isOpen j isOpen_shell hy]
    refine congrArg norm (iteratedFDerivWithin_congr (fun z hz => ?_) hy j)
    have h3 := h.combine_add t₀ (t i - t₀) (hV z hz)
    rw [add_sub_cancel] at h3
    refine Eq.trans ?_ (rescale_combine hc.ne' (t i - t₀) z)
    simp only [rescale, Pi.sub_apply, h3, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, add_sub_cancel_left]
  have h2 := (key.comp_right isOpen_univ (mem_univ x) (fibreScaling c⁻¹).contDiff.contDiffOn).comp
    isOpen_univ (Φ := fun B : Phase →L[ℝ] Phase => (fibreScaling c).comp
      (B.comp (fibreScaling c⁻¹))) (by fun_prop) (mem_univ _)
  exact h2.congr univ_mem (.of_forall fun i y _ => eq_rescale _ hc.ne' y) fun y _ =>
    eq_rescale _ hc.ne' y

/-- The structures of a family converge when the parameters do. -/
theorem tendstoNear_vary (h : IsVariedFamily J W μ) (ht : Tendsto t l (𝓝 t₀)) (ht₀ : ‖t₀‖ < 1)
    (hx : x.2 ≠ 0) : TendstoNear l (fun i => vary J (W + combine μ (t i)))
      (vary J (W + combine μ t₀)) x := by
  have h0 := tendstoNear_const (l := l) isOpen_punctured hx h.isCylindrical.contDiffOn
  have h1 := (tendstoNear_const (l := l) isOpen_punctured hx h.contDiffOn_base).prodMk
    (h.tendstoNear_combine ht hx)
  have ho : IsOpen {p : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) |
      (ContinuousLinearMap.id ℝ Phase - (p.2.1 + p.2.2)).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (by fun_prop)
  refine (h0.prodMk h1).comp ho (Φ := fun p => uncayley p.1 (p.2.1 + p.2.2))
    (fun p ⟨e, he⟩ => ContDiffAt.contDiffWithinAt ?_)
    (h.isContraction t₀ ht₀ x hx).isInvertible_sub
  have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      (ContinuousLinearMap.id ℝ Phase - (p.2.1 + p.2.2)) := he ▸ contDiffAt_map_inverse e
  have h3 : ContDiff ℝ ∞ fun p : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) =>
      p.2.1 + p.2.2 := by fun_prop
  exact (h2.comp p (contDiff_const.sub h3).contDiffAt).clm_comp
    ((contDiff_const.add h3).contDiffAt.clm_comp contDiffAt_fst)

end IsVariedFamily

end KnotContact

end
