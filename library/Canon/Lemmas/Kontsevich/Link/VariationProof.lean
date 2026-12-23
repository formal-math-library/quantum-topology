/-
The variation formula for the Kontsevich integral along a regular family of link pictures.
-/
import Canon.Lemmas.Kontsevich.Link.Kappa
import Canon.Lemmas.Kontsevich.Link.Variation
import Canon.Lemmas.Kontsevich.Invariance.VariationProof

/-!
# The variation formula for link pictures

Along a regular family of link pictures whose end levels keep their order, the part of degree
`m` of the Kontsevich integral has a derivative in the parameter, and the derivative consists of
the boundary terms: the terms in which one chord sits at an end of the common interval of
heights of its two edges.

The holonomy of a link picture is that of its underlying picture, so that its derivative is the
one computed for pictures; the closing map onto the circles of the components carries it to
the integral.

## Main results

* `LinkPictureFamily.termVariation_eq_kappa`: the boundary terms through the closing map.
* `LinkPictureFamily.hasDerivAt_term`: the variation formula.
-/

open scoped ContDiff

open ChordDiagram KZAssociator

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

namespace LinkPictureFamily

variable {Q : LinkPictureFamily k} {U : Set ℝ}

/-- The boundary terms of the variation along a family of link pictures, through the closing
map of the link picture at the parameter. -/
theorem termVariation_eq_kappa (Q : LinkPictureFamily k)
    (ho : ∀ e i, e ∈ Q.order i ↔ Q.comp e = i) (hnd : ∀ i, (Q.order i).Nodup) (m : ℕ) (ξ : ℝ) :
    Q.termVariation m ξ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      kappa ℂ (Q.pic ξ) (∑ w : Fin m → Fin Q.c × Fin Q.c,
        Q.wordVariation w ξ • wordProd (chordLetter Q.c) (List.ofFn w)) :=
  (congrArg (fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • x)
    (kappa_sum_wordProd (Q.pic ξ) ho hnd fun w => Q.wordVariation w ξ)).symm

/-- Along a regular family of link pictures whose end levels keep their order, the part of
degree `m` of the integral has a derivative in the parameter, and the derivative consists of
the boundary terms. -/
theorem hasDerivAt_term (hmem : ∀ e i, e ∈ Q.order i ↔ Q.comp e = i)
    (hnd : ∀ i, (Q.order i).Nodup) (hU : IsOpen U) (h : Q.IsRegularOn U)
    (ho : Q.HasConstantOrderOn U) (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) {ξ : ℝ} (hξ : ξ ∈ U) :
    HasDerivAt (fun x => ℓ ((Q.pic x).term m)) (ℓ (Q.termVariation m ξ)) ξ := by
  obtain ⟨n, lev, top, bot, hl⟩ := h.exists_hasLevelsOn ho
  -- the closing map does not depend on the parameter
  let κ : StrandChord.ChordAlgebra ℂ (Fin Q.c) →ₗ[ℂ] ReducedSpace ℂ k := kappa ℂ (Q.pic ξ)
  have h1 := h.dHasDerivAt_hol hl hU hξ m
    (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • (ℓ ∘ₗ κ))
  rw [h.component_sum_levels hl hU hξ m] at h1
  have h3 : Q.termVariation m ξ = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      κ (∑ w : Fin m → Fin Q.c × Fin Q.c,
        Q.wordVariation w ξ • wordProd (chordLetter Q.c) (List.ofFn w)) :=
    Q.termVariation_eq_kappa hmem hnd m ξ
  have h2 : (fun x => ℓ ((Q.pic x).term m)) = fun y =>
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • (ℓ ∘ₗ κ))
        (GradedCompletion.component _ m (Q.hol y)) := by
    funext x
    have h4 : (Q.pic x).term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
        κ (GradedCompletion.component _ m (Q.hol x)) :=
      (Q.pic x).term_eq_kappa_hol hmem hnd m
    rw [h4]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
  rw [h2, h3]
  simpa only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul] using h1

end LinkPictureFamily

end LinkInvariance

end Kontsevich

end
