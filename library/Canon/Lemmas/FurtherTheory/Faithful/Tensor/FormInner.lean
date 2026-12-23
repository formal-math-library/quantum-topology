/-
The symplectic form of the moduli space and the inner product of twisted holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.PeriodPairing
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.Rotation

/-!
# The symplectic form as an inner product

## Main result

* `FurtherTheory.Faithful.form_eq_formInner`
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory
open scoped ComplexConjugate Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {ρ : IrreducibleRep g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))} {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- **The symplectic form** is a multiple of the imaginary part of the inner product of the
holomorphic forms. -/
theorem form_eq_formInner (hh : IsTeichmullerPoint h) (hχ : IsCutoff (markingHom h) χ)
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ f')
    (hv : letI := Q.charted; IsTangentForm h ρ v f)
    (hv' : letI := Q.charted; IsTangentForm h ρ v' f') :
    Q.form ρ.toModuli v v' = ampleMultiple n d / π ^ 2 * (formInner χ f f').im := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨L, -, -, hL, -⟩ := id hv
  have hper : ∀ {f} (hf : IsAdjointDifferential h ρ f), ∃ c : ρ.tangentCocycles, ∀ x,
      c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)) := fun hf => by
    obtain ⟨c, hc⟩ := exists_periodCocycle hg hh hf
    exact ⟨c, fun x => by rw [hc, FreeGroup.map.of]; rfl⟩
  obtain ⟨c, hc⟩ := hper hf
  obtain ⟨c', hc'⟩ := hper hf'
  rw [← hv.eq_of_period hg hh hf hL hc, ← hv'.eq_of_period hg hh hf' hL hc']
  refine (IsAtiyahBottForm.apply_tangentMap hL Q.symplecticForm_eq c c').trans ?_
  rw [atiyahBottPairing_harmonicPeriod hg hh (markingHom_of hg hh)
    (isProperCocompact_markingHom hg hh) hχ hf hf' hc hc']
  have h1 : ∫ z, χ z * (inner ℂ (toVec (f' z)) (toVec (f z))).im = -(formInner χ f f').im := by
    have h2 : Integrable fun z => χ z • inner ℂ (toVec (f' z)) (toVec (f z)) :=
      integrable_cutoff hχ (((toVecCLM n).continuous.comp_continuousOn hv'.continuousOn).inner
        ((toVecCLM n).continuous.comp_continuousOn hv.continuousOn))
    rw [← conj_im, conj_formInner, formInner_eq_integral]
    exact Eq.trans (by simp) (imCLM.integral_comp_comm h2)
  rw [h1]
  field_simp

end FurtherTheory.Faithful

end
