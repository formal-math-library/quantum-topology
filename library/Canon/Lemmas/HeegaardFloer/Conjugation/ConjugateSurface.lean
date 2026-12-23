/-
A Riemann surface with the opposite complex structure.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The conjugate of a Riemann surface

The charts of a Riemann surface followed by complex conjugation make the same topological space
into a Riemann surface, the conjugate one, and the identity into an antiholomorphic map.

## Main definitions

* `HeegaardFloer.Conjugation.ConjSurface S`: the conjugate surface.
* `HeegaardFloer.Conjugation.toConj S`: the identity, from the surface to its conjugate.

## Main results

* `HeegaardFloer.Conjugation.isAntiBiholomorphic_toConj`: the identity is antiholomorphic.
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

/-- The conjugate of a surface: the same points, to carry the opposite complex structure. -/
def ConjSurface (S : Type*) : Type _ := S

namespace ConjSurface

variable {S : Type*}

/-- The topology of the conjugate surface is that of the surface. -/
instance [TopologicalSpace S] : TopologicalSpace (ConjSurface S) := ‹TopologicalSpace S›

/-- The conjugate of a nonempty surface is nonempty. -/
instance [Nonempty S] : Nonempty (ConjSurface S) := ‹Nonempty S›

/-- The conjugate of a Hausdorff surface is Hausdorff. -/
instance [TopologicalSpace S] [T2Space S] : T2Space (ConjSurface S) := ‹T2Space S›

/-- The charts of the conjugate surface: those of the surface followed by conjugation. -/
noncomputable instance [TopologicalSpace S] [ChartedSpace ℂ S] :
    ChartedSpace ℂ (ConjSurface S) where
  atlas := (fun c : OpenPartialHomeomorph S ℂ => c ≫ₕ conjChart) '' atlas ℂ S
  chartAt p := chartAt ℂ (M := S) p ≫ₕ conjChart
  mem_chart_source p := ⟨mem_chart_source ℂ (M := S) p, mem_univ _⟩
  chart_mem_atlas p := mem_image_of_mem _ (chart_mem_atlas ℂ (M := S) p)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The values of the chart at a point of the conjugate surface. -/
theorem chartAt_apply (p q : ConjSurface S) :
    chartAt ℂ p q = conj (chartAt ℂ (M := S) p q) := rfl

/-- The values of the inverse of the chart at a point of the conjugate surface. -/
theorem chartAt_symm_apply (p : ConjSurface S) (z : ℂ) :
    (chartAt ℂ p).symm z = ((chartAt ℂ (M := S) p).symm (conj z) : S) := rfl

variable [RiemannSurface S]

/-- The conjugate of a Riemann surface is a Riemann surface. -/
instance : RiemannSurface (ConjSurface S) where
  toIsManifold := by
    refine isManifold_of_contDiffOn 𝓘(ℂ) ω (ConjSurface S) ?_
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    have h := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ)) hc hc'
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
    have h1 : DifferentiableOn ℂ (c.symm ≫ₕ c') (c.symm ≫ₕ c').source := by
      have h2 : ContDiffOn ℂ ω (c.symm ≫ₕ c') (c.symm ≫ₕ c').source := by
        simpa [contDiffPregroupoid] using h.1
      exact h2.differentiableOn (by simp)
    refine DifferentiableOn.contDiffOn (fun z hz => ?_) ?_
    · have hw : conj z ∈ (c.symm ≫ₕ c').source := ⟨hz.1.1.2, hz.1.2.1⟩
      refine DifferentiableAt.differentiableWithinAt ?_
      have h3 : DifferentiableAt ℂ (conj ∘ (c.symm ≫ₕ c') ∘ conj) z :=
        differentiableAt_conj_conj_iff.2
          ((h1 _ hw).differentiableAt ((c.symm ≫ₕ c').open_source.mem_nhds hw))
      exact h3
    · simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
        preimage_id_eq, id_eq]
      exact OpenPartialHomeomorph.open_source _
  toT2Space := inferInstance

end ConjSurface

variable (S : Type*) [TopologicalSpace S]

/-- The identity, from a surface to its conjugate. -/
def toConj : S ≃ₜ ConjSurface S := Homeomorph.refl S

variable {S}

/-- The identity into the conjugate surface does not move points. -/
@[simp] theorem toConj_apply (p : S) : toConj S p = (p : ConjSurface S) := rfl

variable [ChartedSpace ℂ S]

/-- Read in the charts, the identity into the conjugate surface is complex conjugation. -/
theorem writtenInExtChartAt_toConj (p : S) {z : ℂ} (hz : z ∈ (chartAt ℂ p).target) :
    writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (toConj S) z = conj z := by
  show conj (chartAt ℂ p ((chartAt ℂ p).symm z)) = conj z
  rw [(chartAt ℂ p).right_inv hz]

/-- The differential of the identity into the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_toConj (p : S) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toConj S) p (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ⟨(toConj S).continuous.continuousAt, HasFDerivAt.hasFDerivWithinAt ?_⟩
  refine (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  exact writtenInExtChartAt_toConj p hz

/-- The identity into the conjugate surface is smooth. -/
theorem contMDiff_toConj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (toConj S) := by
  intro p
  refine contMDiffAt_iff.2 ⟨(toConj S).continuous.continuousAt, ContDiffAt.contDiffWithinAt ?_⟩
  refine (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  exact writtenInExtChartAt_toConj p hz

/-- **The identity into the conjugate surface is antiholomorphic**, in both directions. -/
theorem isAntiBiholomorphic_toConj : IsAntiBiholomorphic (toConj S) where
  apply := ⟨contMDiff_toConj, fun p v => by
    rw [(hasMFDerivAt_toConj p).mfderiv]
    show conj (Complex.I * v) = -(Complex.I * conj v)
    simp⟩
  injective_mfderiv p := by
    rw [(hasMFDerivAt_toConj p).mfderiv]
    exact Complex.conjCLE.injective

end Conjugation
end HeegaardFloer
