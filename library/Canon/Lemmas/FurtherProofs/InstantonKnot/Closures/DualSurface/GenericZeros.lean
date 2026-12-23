/-
Linear families of functions, most of which have regular zeros only.
-/
import Canon.Lemmas.Analysis.Sard
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Linear families of functions with regular zeros

To a function one adds a combination of finitely many others, one of which does not vanish at any
point of a compact set.  For almost all coefficients the zeros of the sum on the compact set are
regular.  When all coefficients but one are fixed, the zeros are a level of a quotient, and Sard's
theorem applies.

## Main results

* `InstantonKnot.ae_forall_fderiv_ne_zero`: regular zeros for almost all coefficients.
-/

open MeasureTheory Set Topology
open scoped ContDiff

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  {W Q : Set E} {f : E → ℝ} {h : ι → E → ℝ}

/-- The differential of a combination. -/
theorem hasFDerivAt_add_sum (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) W) (a : ι → ℝ) {z : E} (hz : z ∈ W) :
    HasFDerivAt (fun z => f z + ∑ j, a j * h j z) (fderiv ℝ f z + ∑ j, a j • fderiv ℝ (h j) z) z :=
  ((hf.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.add
    (HasFDerivAt.fun_sum fun j _ => (((hh j).contDiffAt (hW.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.const_mul (a j))

/-- The coefficients for which the sum has only regular zeros on a compact set are an open set. -/
theorem isOpen_setOf_forall_fderiv_ne_zero (hW : IsOpen W) (hQ : IsCompact Q) (hQW : Q ⊆ W)
    (hf : ContDiffOn ℝ ∞ f W) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) W) :
    IsOpen {a : ι → ℝ | ∀ z ∈ Q, f z + ∑ j, a j * h j z = 0 →
      fderiv ℝ (fun z => f z + ∑ j, a j * h j z) z ≠ 0} := by
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have hq : Continuous fun p : (ι → ℝ) × Q => (p.2 : E) :=
    continuous_subtype_val.comp continuous_snd
  have hm : ∀ p : (ι → ℝ) × Q, (p.2 : E) ∈ W := fun p => hQW p.2.2
  have ha : ∀ j, Continuous fun p : (ι → ℝ) × Q => p.1 j := fun j =>
    (continuous_apply j).comp continuous_fst
  have h1 : Continuous fun p : (ι → ℝ) × Q => f p.2 + ∑ j, p.1 j * h j p.2 :=
    (hf.continuousOn.comp_continuous hq hm).add (continuous_finsetSum _ fun j _ =>
      (ha j).mul ((hh j).continuousOn.comp_continuous hq hm))
  have h2 : Continuous fun p : (ι → ℝ) × Q =>
      fderiv ℝ f (p.2 : E) + ∑ j, p.1 j • fderiv ℝ (h j) (p.2 : E) :=
    ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).comp_continuous hq hm).add
      (continuous_finsetSum _ fun j _ => (ha j).smul
        (((hh j).continuousOn_fderiv_of_isOpen hW (by simp)).comp_continuous hq hm))
  have hcl := isClosedMap_fst_of_compactSpace _
    ((isClosed_singleton.preimage h1).inter (isClosed_singleton.preimage h2) :
      IsClosed ((fun p : (ι → ℝ) × Q => f p.2 + ∑ j, p.1 j * h j p.2) ⁻¹' {0} ∩
        (fun p => fderiv ℝ f (p.2 : E) + ∑ j, p.1 j • fderiv ℝ (h j) (p.2 : E)) ⁻¹' {0}))
  convert! hcl.isOpen_compl using 1
  ext a
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and, Prod.forall]
  refine ⟨fun H a' z hz e => ?_, fun H z hz h0 hd => ?_⟩
  · subst e
    exact H z z.2 hz.1 ((hasFDerivAt_add_sum hW hf hh _ (hQW z.2)).fderiv.trans hz.2)
  · exact H a ⟨z, hz⟩ ⟨h0, (hasFDerivAt_add_sum hW hf hh a (hQW hz)).fderiv.symm.trans hd⟩ rfl

/-- **Regular zeros for almost all coefficients.** -/
theorem ae_forall_fderiv_ne_zero [FiniteDimensional ℝ E] (hW : IsOpen W) (hQ : IsCompact Q)
    (hQW : Q ⊆ W) (hf : ContDiffOn ℝ ∞ f W) (hh : ∀ i, ContDiffOn ℝ ∞ (h i) W) {i : ι}
    (hi : ∀ z ∈ Q, h i z ≠ 0) :
    ∀ᵐ a : ι → ℝ, ∀ z ∈ Q, f z + ∑ j, a j * h j z = 0 →
      fderiv ℝ (fun z => f z + ∑ j, a j * h j z) z ≠ 0 := by
  classical
  refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (ι → ℝ) (Pi.single i 1))
    volume volume (isOpen_setOf_forall_fderiv_ne_zero hW hQ hQW hf hh).measurableSet fun a => ?_
  -- the quotient, whose critical values are to be avoided
  set F : E → ℝ := fun z => f z + ∑ j, a j * h j z with hF
  set V : Set E := W ∩ h i ⁻¹' {0}ᶜ
  have hV : IsOpen V := (hh i).continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hFs : ContDiffOn ℝ ∞ F W :=
    hf.add (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hh j))
  have hR : ContDiffOn ℝ ∞ (fun z => -F z / h i z) V :=
    (hFs.mono inter_subset_left).neg.div ((hh i).mono inter_subset_left) fun z hz => hz.2
  filter_upwards [compl_mem_ae_iff.2 (Sard.volume_image_setOf_fderiv_eq_zero hV hR)] with t ht
  intro z hz h0 hd
  have hsum : ∀ z, f z + ∑ j, (a + LinearMap.toSpanSingleton ℝ (ι → ℝ) (Pi.single i 1) t) j *
      h j z = F z + t * h i z := fun z => by
    simp [hF, add_mul, Finset.sum_add_distrib, Pi.single_apply, add_assoc]
  simp only [hsum] at h0 hd
  have hzV : z ∈ V := ⟨hQW hz, hi z hz⟩
  have hFd := ((hFs.contDiffAt (hW.mem_nhds (hQW hz))).differentiableAt (by simp)).hasFDerivAt
  have hhd := (((hh i).contDiffAt (hW.mem_nhds (hQW hz))).differentiableAt
    (by simp)).hasFDerivAt
  rw [(hFd.fun_add (hhd.const_mul t)).fderiv] at hd
  have hRz : -F z / h i z = t := by
    rw [div_eq_iff (hi z hz)]
    linarith
  have hRd := ((hR.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hFd.fun_add (hRd.fun_mul hhd)).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ)) <| by
    filter_upwards [hV.mem_nhds hzV] with y hy
    rw [div_mul_cancel₀ _ hy.2, add_neg_cancel]
  have h2 := h1.unique (hasFDerivAt_const (0 : ℝ) z)
  rw [hRz, ← add_assoc, hd, zero_add] at h2
  exact ht ⟨z, ⟨hzV, (smul_eq_zero.1 h2).resolve_left (hi z hz)⟩, hRz⟩

end FurtherProofs.InstantonKnot
