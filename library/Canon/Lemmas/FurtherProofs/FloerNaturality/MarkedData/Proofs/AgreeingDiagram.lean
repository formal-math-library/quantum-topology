/-
Diagrams that agree up to the complex structure, as marked surfaces.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.Continuity.SideIsotopy
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.Proofs.MarkedRecord

/-!
# Diagrams that agree up to the complex structure

Two diagrams with analytic data that present one embedded diagram with the same area form have the
same surface with two complex structures.  The identity between them is a diffeomorphism that keeps
the orientation, since both metrics are Hermitian.  So the second surface is a marked surface of the
first.

## Main definition

* `FurtherProofs.FloerNaturality.markedSurface`: the marked surface.

## Main result

* `FurtherProofs.FloerNaturality.contMDiff_of_isImageDiagram`: the identity is smooth.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}

/-- The identity between the surfaces of two records of one embedded diagram is smooth. -/
theorem contMDiff_of_isImageDiagram
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm := by
  have h1 : E.inclusion ∘ h = D.inclusion := hI.2.2.2.1
  have h2 : D.inclusion ∘ h.symm = E.inclusion := by
    rw [← h1]
    exact funext fun x => congrArg E.inclusion (h.apply_symm_apply x)
  exact ⟨MOV.contMDiff_of_smoothEmbedding_comp (isSmoothEmbedding_inclusion E)
    (h1 ▸ (isSmoothEmbedding_inclusion D).contMDiff),
    MOV.contMDiff_of_smoothEmbedding_comp (isSmoothEmbedding_inclusion D)
    (h2 ▸ (isSmoothEmbedding_inclusion E).contMDiff)⟩

/-- The metric of a diagram with analytic data is Hermitian. -/
theorem metric_mul_I (E : AnalyticDiagram X.orientation) : IsInvariantI E.metric := by
  obtain ⟨J, hJ⟩ := E.exists_isNearlySymmetric
  exact hJ.1.2.2.2.2.2.2

/-- The surface of a diagram that agrees with `D` up to the complex structure, marked by the
surface of `D`. -/
@[simps Carrier]
def markedSurface (hA : AgreeUpToStructure D E h F) : MarkedSurface D.Surface where
  Carrier := E.Surface
  map := ⟨h.toEquiv, (contMDiff_of_isImageDiagram hA.1).1, (contMDiff_of_isImageDiagram hA.1).2⟩
  isOrientationPreservingOn x _ := by
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x with hL
    have h1 : E.metric.inner (h x) (Complex.I * L 1) (L Complex.I) =
        D.metric.inner x (Complex.I * 1) Complex.I := hA.2.2.2.2 x 1 Complex.I
    have h2 := inner_I_mul_eq (g := E.metric) (metric_mul_I E) (h x) (L 1) (L Complex.I)
    have h3 := inner_I_mul_eq (g := D.metric) (metric_mul_I D) x 1 Complex.I
    refine lt_of_lt_of_eq ?_ (det_eq_im_conj_mul L).symm
    refine pos_of_mul_pos_right (lt_of_lt_of_eq ?_ (h2.symm.trans (h1.trans h3)).symm)
      (inner_one_pos _).le
    exact mul_pos (inner_one_pos x) (by simp)

end FurtherProofs.FloerNaturality
