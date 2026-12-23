/-
Holomorphic maps and charts of surfaces, read on the conjugate surfaces.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateSurface

/-!
# Local maps of conjugate surfaces

A map that is holomorphic at a point is holomorphic at the same point between the conjugate
surfaces, its differential being the given one between two conjugations, and the pulled back
conjugate chart has the same discs about its centre as the chart.

## Main results

* `HeegaardFloer.Conjugation.mdifferentiableAt_toConj_comp`: holomorphic maps.
* `HeegaardFloer.Conjugation.hasMFDerivAt_toConj_comp`: real differentials.
* `HeegaardFloer.Conjugation.antiChart_symm_image_closedBall`: the discs of a conjugate chart.
-/

open Set Topology Filter
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

/-- A conjugate chart has the same closed discs about its centre. -/
theorem antiChart_symm_image_closedBall {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (h : S ≃ₜ S') (ψ : OpenPartialHomeomorph S' ℂ) (r : ℝ) :
    (antiChart h ψ).symm '' Metric.closedBall 0 r =
      h.symm '' (ψ.symm '' Metric.closedBall 0 r) := by
  ext x
  simp only [mem_image, antiChart_symm_apply, mem_closedBall_zero_iff, exists_exists_and_eq_and]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨conj z, by simpa using hz, e⟩,
    fun ⟨z, hz, e⟩ => ⟨conj z, by simpa using hz, by simpa using e⟩⟩

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace T]
  [ChartedSpace ℂ T] {f : S → T} {p : S}

/-- A map that is holomorphic at a point is so between the conjugate surfaces. -/
theorem mdifferentiableAt_toConj_comp (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (toConj T ∘ f ∘ (toConj S).symm) (toConj S p) := by
  obtain ⟨hc, hd⟩ := (mdifferentiableAt_iff _ _).1 hf
  refine (mdifferentiableAt_iff _ _).2 ⟨hc, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at hd ⊢
  show DifferentiableAt ℂ
    (conj ∘ (chartAt ℂ (f p) ∘ f ∘ (chartAt ℂ p).symm) ∘ conj) (conj (chartAt ℂ p p))
  refine differentiableAt_conj_conj_iff.2 ?_
  rw [Complex.conj_conj]
  simpa using hd

/-- Between the conjugate surfaces the differential is the given one between two conjugations. -/
theorem hasMFDerivAt_toConj_comp [RiemannSurface S] {L : ℂ →L[ℝ] ℂ}
    (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p L) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj T ∘ f ∘ (toConj S).symm) (toConj S p)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (L.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))) := by
  have hs : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj S).symm (toConj S p)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    refine ⟨(toConj S).symm.continuous.continuousAt, HasFDerivAt.hasFDerivWithinAt ?_⟩
    refine (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ (toConj S p)).open_target.mem_nhds
      ((chartAt ℂ (toConj S p)).map_source (mem_chart_source ℂ (toConj S p)))] with z hz
    show chartAt ℂ p ((chartAt ℂ p).symm (conj z)) = conj z
    refine (chartAt ℂ p).right_inv ?_
    obtain ⟨-, hz'⟩ := hz
    exact hz'
  exact (hasMFDerivAt_toConj _).comp _ (hf.comp _ hs)

end Conjugation
end HeegaardFloer
