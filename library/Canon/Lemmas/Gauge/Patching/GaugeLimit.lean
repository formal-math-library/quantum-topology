/-
Gauge transforms of convergent connection forms by gauge functions tending to one.
-/
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Gauge functions tending to one do not change limits of connections

If the connection forms `a i` tend to `b` and the gauge functions `h i` to `1` with all
derivatives near a point, the transformed forms `v ↦ h a(v) h⁻¹ - dh(v) h⁻¹` tend to `b`.

## Main results

* `SmoothConvergence.TendstoNear.fderiv`: the differentials converge.
* `GaugePatching.tendstoNear_gaugeTransform`: the transformed forms converge to the same limit.
-/

open Filter Set
open scoped Topology ContDiff Ring

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {g : E → F} {x : E}

/-- Convergence with all derivatives passes to the differentials. -/
theorem TendstoNear.fderiv (h : TendstoNear l f g x) :
    TendstoNear l (fun i => _root_.fderiv ℝ (f i)) (_root_.fderiv ℝ g) x := by
  obtain ⟨V, hV, hx, hfV, hgV, hd⟩ := h
  exact ⟨V, hV, hx, hfV.mono fun i hi => hi.fderiv_of_isOpen hV (by simp),
    hgV.fderiv_of_isOpen hV (by simp),
    fun k => ((derivsTendsto_succ_iff hV hfV hgV).1 (hd (k + 1))).2⟩

end SmoothConvergence

namespace GaugePatching

open SmoothConvergence ContinuousLinearMap

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] {h : ι → E → 𝔸} {a : ι → E → E →L[ℝ] 𝔸} {b : E → E →L[ℝ] 𝔸} {x : E}

/-- Forms transformed by gauge functions that tend to one tend to the limit of the forms. -/
theorem tendstoNear_gaugeTransform (hh : TendstoNear l h (fun _ => 1) x)
    (ha : TendstoNear l a b x) :
    TendstoNear l
      (fun i y => (ContinuousLinearMap.mul ℝ 𝔸 (h i y)).comp
          (((ContinuousLinearMap.mul ℝ 𝔸).flip (h i y)⁻¹ʳ).comp (a i y)) -
        ((ContinuousLinearMap.mul ℝ 𝔸).flip (h i y)⁻¹ʳ).comp (_root_.fderiv ℝ (h i) y))
      b x := by
  have hW : IsOpen {p : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸) | IsUnit p.1} :=
    Units.isOpen.preimage continuous_fst
  have hinv : ContDiffOn ℝ ∞ (fun p : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸) => p.1⁻¹ʳ)
      {p | IsUnit p.1} := by
    rintro p ⟨u, hu⟩
    have h1 : ContDiffAt ℝ ∞ Ring.inverse p.1 := hu ▸ contDiffAt_ringInverse ℝ u
    exact (h1.comp p contDiffAt_fst).contDiffWithinAt
  have hflip : ContDiffOn ℝ ∞
      (fun p : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸) => (ContinuousLinearMap.mul ℝ 𝔸).flip p.1⁻¹ʳ)
      {p | IsUnit p.1} := (ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.comp_contDiffOn hinv
  have hΦ : ContDiffOn ℝ ∞
      (fun p : 𝔸 × (E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸) =>
        (ContinuousLinearMap.mul ℝ 𝔸 p.1).comp
            (((ContinuousLinearMap.mul ℝ 𝔸).flip p.1⁻¹ʳ).comp p.2.1) -
          ((ContinuousLinearMap.mul ℝ 𝔸).flip p.1⁻¹ʳ).comp p.2.2)
      {p | IsUnit p.1} :=
    (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp_contDiffOn contDiffOn_fst).clm_comp
      (hflip.clm_comp (contDiff_fst.comp contDiff_snd).contDiffOn)).sub
      (hflip.clm_comp (contDiff_snd.comp contDiff_snd).contDiffOn)
  refine ((hh.prodMk (ha.prodMk hh.fderiv)).comp hW hΦ isUnit_one).congr univ_mem
    (Eventually.of_forall fun i y _ => rfl) fun y _ => ?_
  ext v
  simp

end GaugePatching
