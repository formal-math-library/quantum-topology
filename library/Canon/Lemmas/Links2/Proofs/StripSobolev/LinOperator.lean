import Canon.Lemmas.Links2.Proofs.FloerAnalysis.CauchyRiemann
import Canon.Published2.CauchyRiemannType

/-!
# Linearised operators on the strip

The proofs write the linearised equation of a strip as the bounded operator
`ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + A ξ` on the sections of class `W^{1,p}` with boundary conditions.  For
essentially bounded coefficients it is the official real linear Cauchy-Riemann operator.

## Main results

* `linOperator_ae_eq_of_memLp`: the operator acts by the formula almost everywhere.
* `isRealCauchyRiemann_iff_eq_linOperator`: it is the only official Cauchy-Riemann operator with the
  coefficients `J` and `A`.
-/

open MeasureTheory Set FloerAnalysis FloerAnalysis.TR Published2.CauchyRiemannType
open scoped ENNReal

namespace Published2.Links.StripSobolev

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
  {J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- For measurable and essentially bounded coefficients the operator of the proofs is
`ξ ↦ ∂ξ/∂s + J ∂ξ/∂t + A ξ` almost everywhere. -/
theorem linOperator_ae_eq_of_memLp
    (hJ : MemLp J ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hA : MemLp A ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (ξ : stripBoundarySpace F₀ F₁ p) :
    ⇑(linOperator J A ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
      (CR.jet ξ x).2.1 + J x (CR.jet ξ x).2.2 + A x (CR.jet ξ x).1 := by
  have h₁ : Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => linJet L 0 :=
    (continuous_const.add (continuous_id.clm_comp continuous_const)).add continuous_const
  have h₂ : Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      L.comp (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))) :=
    continuous_id.clm_comp continuous_const
  have hm : AEStronglyMeasurable (fun x => linJet (J x) (A x))
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    ((h₁.comp_aestronglyMeasurable hJ.1).add (h₂.comp_aestronglyMeasurable hA.1)).congr
      (ae_of_all _ fun x => ContinuousLinearMap.ext fun v => by simp)
  have hb : MemLp (fun x => 1 + ‖J x‖ + ‖A x‖) ⊤
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
    ((memLp_top_const (1 : ℝ)).add hJ.norm).add hA.norm
  have h := hb.mono' hm (ae_of_all _ fun x => norm_linJet_le _ _)
  exact (FloerAnalysis.coeffMap_ae_eq_of_memLp h (CR.jet ξ)).trans
    (Filter.Eventually.of_forall fun _ => linJet_apply _ _ _)

/-- Let `J` and `A` be measurable and essentially bounded on the strip and let `J` have square `-1`.
A bounded operator from the sections of class `W^{1,p}` with boundary conditions to `L^p` is an
official real linear Cauchy-Riemann operator with the coefficients `J` and `A` exactly when it is
the operator of the proofs. -/
theorem isRealCauchyRiemann_iff_eq_linOperator
    (hJ : MemLp J ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hA : MemLp A ⊤ (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))
    (hJ2 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, J x (J x v) = -v)
    (D : stripBoundarySpace F₀ F₁ p →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) :
    IsRealCauchyRiemann J A D ↔ D = linOperator J A := by
  constructor
  · intro h
    exact ContinuousLinearMap.ext fun ξ =>
      Lp.ext ((h.2.2 ξ).trans (linOperator_ae_eq_of_memLp hJ hA ξ).symm)
  · rintro rfl
    exact ⟨fun ξ hξ => hξ.1, hJ2, fun ξ => linOperator_ae_eq_of_memLp hJ hA ξ⟩

end Published2.Links.StripSobolev
