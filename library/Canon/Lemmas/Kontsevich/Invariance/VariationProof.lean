/-
The variation formula for the Kontsevich integral along a regular family of pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.RegularVariation
import Canon.Lemmas.Kontsevich.Invariance.VariationWords
import Canon.Lemmas.Kontsevich.Invariance.TermHolonomy
import Canon.Lemmas.Kontsevich.Invariance.LevelsExist

/-!
# The variation formula

Along a regular family of pictures whose end levels keep their order, the part of degree `m` of
the Kontsevich integral has a derivative in the parameter, and the derivative consists of the
boundary terms: the terms in which one chord sits at an end of the common interval of heights
of its two edges.

The part of degree `m` of the integral is the image under the closing map of the part of degree
`m` of the holonomy of the picture in the completed algebra of chord diagrams on its edges.
The holonomy is a product of holonomies of slabs, on each of which the connection is flat, and
its derivative is a sum over the levels of the jumps of the connection, which are the boundary
terms.

## Main results

* `PictureFamily.IsRegularOn.hasDerivAt_term`: the variation formula.
-/

open scoped ContDiff

open ChordDiagram KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ}

/-- Along a regular family whose end levels keep their order, the part of degree `m` of the
integral has a derivative in the parameter, and the derivative consists of the boundary terms. -/
theorem IsRegularOn.hasDerivAt_term (hU : IsOpen U) (h : Q.IsRegularOn U)
    (ho : Q.HasConstantOrderOn U) (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) {ξ : ℝ} (hξ : ξ ∈ U) :
    HasDerivAt (fun x => ℓ ((Q.pic x).term m)) (ℓ (Q.termVariation m ξ)) ξ := by
  obtain ⟨n, lev, top, bot, hl⟩ := h.exists_hasLevelsOn ho
  have h1 := h.dHasDerivAt_hol hl hU hξ m
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • (ℓ ∘ₗ kappa ℂ Q.up))
  rw [h.component_sum_levels hl hU hξ m] at h1
  rw [Q.termVariation_eq_kappa m ξ]
  have h2 : (fun x => ℓ ((Q.pic x).term m)) = fun y =>
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • (ℓ ∘ₗ kappa ℂ Q.up))
        (GradedCompletion.component _ m (Q.hol y)) := by
    funext x
    rw [(Q.pic x).term_eq_kappa_hol m]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    rfl
  rw [h2]
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul] using h1

end PictureFamily

end Invariance

end Kontsevich

end
