/-
The operators `∂ξ/∂s + i ∂ξ/∂t + S ξ` of the proofs and the official Cauchy-Riemann operators.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel

/-!
# Cauchy-Riemann operators with real boundary values

The proof that moduli spaces of discs can be oriented writes the operator of a potential `S` twice:
as a formula for smooth maps on the strip, and as a bounded map from the sections of class `W^{1,4}`
with real boundary values to `L⁴`.  Both are the official Cauchy-Riemann operator with the term `S`
of order zero.

## Main results

* `Published2.Links.FloerAnalysis.isCauchyRiemannOperator_iff_eq_modelMap`: the bounded map.
* `Published2.Links.FloerAnalysis.ae_eq_modelOperator`: the formula for smooth maps.
* `Published2.Links.FloerAnalysis.ae_eq_modelOperator_emb`: the formula for decaying sections.
-/

open MeasureTheory Set
open scoped ENNReal
open FloerAnalysis.Orientation

noncomputable section

namespace Published2.Links.FloerAnalysis

variable {d : ℕ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- Multiplication by an essentially bounded measurable coefficient is pointwise. -/
theorem coeffMap_ae_eq_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {L : ℝ × ℝ → E →L[ℝ] F} (hL : MemLp L ⊤ stripVolume)
    (f : Lp E p stripVolume) :
    ⇑(_root_.FloerAnalysis.CR.coeffMap L f) =ᵐ[stripVolume] fun x => L x (f x) := by
  rw [_root_.FloerAnalysis.CR.coeffMap, dif_pos hL]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := p) (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (hL.toLp L) f, hL.coeFn_toLp] with x h₁ h₂
  rw [ContinuousLinearMap.holderL_apply_apply, h₁, h₂]
  rfl

/-- The coefficient of the operator of an essentially bounded potential is essentially bounded. -/
theorem memLp_linJet (hS : MemLp S ⊤ stripVolume) :
    MemLp (fun x => _root_.FloerAnalysis.TR.linJet (_root_.FloerAnalysis.Gauge.mulI d) (S x)) ⊤
      stripVolume := by
  have hc : Continuous fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      _root_.FloerAnalysis.TR.linJet (_root_.FloerAnalysis.Gauge.mulI d) A :=
    continuous_const.add (continuous_id.clm_comp continuous_const)
  exact MemLp.mono' ((memLp_top_const (1 + ‖_root_.FloerAnalysis.Gauge.mulI d‖)).add hS.norm)
    (hc.comp_aestronglyMeasurable hS.1)
    (ae_of_all _ fun x => _root_.FloerAnalysis.TR.norm_linJet_le _ (S x))

/-- The bounded map `FloerAnalysis.Orientation.modelMap` of a potential `S` is an official
Cauchy-Riemann operator with the term `S`, for every measurable and essentially bounded `S`. -/
theorem isCauchyRiemannOperator_modelMap (hS : MemLp S ⊤ stripVolume) :
    _root_.FloerAnalysis.IsCauchyRiemannOperator S (modelMap d S) := fun ξ =>
  (coeffMap_ae_eq_of_memLp (memLp_linJet hS) (_root_.FloerAnalysis.CR.jet ξ)).trans
    (Filter.Eventually.of_forall fun _ => _root_.FloerAnalysis.TR.linJet_apply _ _ _)

/-- **The operators agree.**  For a measurable and essentially bounded potential `S` the official
Cauchy-Riemann operator with the term `S`, from the sections of class `W^{1,4}` with real boundary
values to `L⁴`, is the map `FloerAnalysis.Orientation.modelMap`. -/
theorem isCauchyRiemannOperator_iff_eq_modelMap (hS : MemLp S ⊤ stripVolume)
    {D : StripW d →L[ℝ] StripE d} :
    _root_.FloerAnalysis.IsCauchyRiemannOperator S D ↔ D = modelMap d S :=
  ⟨fun h => _root_.FloerAnalysis.CR.isCauchyRiemannOperator_unique h
    (isCauchyRiemannOperator_modelMap hS), fun h => h ▸ isCauchyRiemannOperator_modelMap hS⟩

/-- **The formula for smooth maps.**  Let `D` be an official Cauchy-Riemann operator with the term
`S`, for any totally real boundary values and any exponent.  On a section that is given by a map `f`
differentiable up to the edges its value is `FloerAnalysis.Orientation.modelOperator S f`. -/
theorem ae_eq_modelOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {D : _root_.FloerAnalysis.stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p stripVolume}
    (hD : _root_.FloerAnalysis.IsCauchyRiemannOperator S D) {f : ℝ × ℝ → Fin d → ℂ}
    {ξ : _root_.FloerAnalysis.stripBoundarySpace F₀ F₁ p}
    (hξ : ⇑(_root_.FloerAnalysis.CR.jet ξ) =ᵐ[stripVolume]
      _root_.FloerAnalysis.TR.classicalJet f) :
    ⇑(D ξ) =ᵐ[stripVolume] modelOperator S f := by
  filter_upwards [hD ξ, hξ, _root_.FloerAnalysis.CR.ae_mem_strip] with x h₁ h₂ hx
  rw [h₁, modelOperator, fieldOperator, if_pos (show x ∈ HeegaardFloer.strip from hx),
    show (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p stripVolume) x = _ from h₂]
  rfl

/-- On the decaying smooth sections with real boundary values, which lie in `W^{1,4}`, the official
Cauchy-Riemann operator with the term `S` is `FloerAnalysis.Orientation.modelOperator S`. -/
theorem ae_eq_modelOperator_emb {D : StripW d →L[ℝ] StripE d}
    (hD : _root_.FloerAnalysis.IsCauchyRiemannOperator S D) (u : sectionSubmodule d) :
    ⇑(D ((realisation d).emb u)) =ᵐ[stripVolume] modelOperator S (u : ℝ × ℝ → Fin d → ℂ) :=
  ae_eq_modelOperator hD (jet_sectionEmb four_ne_top u)

end Published2.Links.FloerAnalysis
