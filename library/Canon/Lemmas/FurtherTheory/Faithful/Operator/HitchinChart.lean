import Canon.Lemmas.FurtherTheory.Faithful.Hormander.QuantumDensity
import Canon.Lemmas.FurtherTheory.Faithful.Operator.DensityForm

/-!
# The data of Hitchin's operator in a holomorphic chart

On a Kähler manifold with a density whose logarithm has a multiple of the metric as Levi form every
holomorphic chart has the properties that Hitchin's operator needs, as soon as the variation of the
complex structure is given by a holomorphic tensor and the function of the operator solves its
equation.

## Main definitions

* `FurtherTheory.Faithful.IsVariationTensor`: the tensor of a variation of the complex structure.
* `FurtherTheory.Faithful.SolvesPotentialEquation`: the equation for the function.

## Main results

* `FurtherTheory.Faithful.IsHolomorphicChart.isHitchinChart`
-/

open Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]

section Defs

variable (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  (c : OpenPartialHomeomorph M (Fin r → ℂ)) (G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ))

/-- In the chart `c` the variation `J'` of the complex structure is given by the symmetric
holomorphic tensor `G`. -/
structure IsVariationTensor (J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    Prop where
  contDiffOn : ∀ a b, ContDiffOn ℝ ∞ (G a b) c.target
  symm : ∀ a b, G a b = G b a
  holomorphic : ∀ x ∈ c.target, ∀ a b e,
    typePart Complex.I (fderiv ℝ (G a b) x) (Pi.single e 1) = 0
  variation : ∀ x ∈ c.source, ∀ v d, rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x (J' x v) d =
    ∑ a, conj (rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c x v a) *
      variationMatrix (chartForm Ω c) G (c x) a d

/-- In the chart `c` the function `ψ` solves the equation of type `(0, 1)` that the density `φ` and
the tensor `G` give. -/
def SolvesPotentialEquation (φ : M → ℝ) (ψ : M → ℂ) : Prop :=
  ∀ x ∈ c.target, ∀ e,
    typePart Complex.I (fderiv ℝ (fun x => ψ (c.symm x)) x) (Pi.single e 1) =
      -Complex.I * ∑ a, (typePart (-Complex.I)
        (fderiv ℝ (fun x => variationMatrix (chartForm Ω c) G x e a) x) (Pi.single a 1) +
          densityForm (chartForm Ω c) (fun x => φ (c.symm x)) a x *
            variationMatrix (chartForm Ω c) G x e a)

end Defs

variable [IsManifold (𝓡 m) ∞ M] {J : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {φ : M → ℝ} {ψ : M → ℂ}
  {c : OpenPartialHomeomorph M (Fin r → ℂ)} {G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)} {l : ℕ}
  {J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}

/-- **A holomorphic chart** has the properties that Hitchin's operator needs. -/
theorem IsHolomorphicChart.isHitchinChart (hc : IsHolomorphicChart (𝓡 m) (fun x => J x) c)
    (h : IsKahlerForm (𝓡 m) J Ω₀) (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
    (hφ : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ φ) (hψ : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ ψ)
    (hl : ∀ x ∈ c.target, levi (logDensity (𝓡 m) Ω₀ φ c.symm) x =
      (-2 * l : ℂ) • kahlerMatrix (𝓡 m) Ω₀ c.symm x)
    (hG : IsVariationTensor Ω c G J') (hψ' : SolvesPotentialEquation Ω c G φ ψ) :
    IsHitchinChart Ω (fun x => J x) J' φ ψ l c G where
  contMDiffOn x hx := (contMDiffAt_pi_space.2 fun a => (hc.holomorphic x hx a).1).contMDiffWithinAt
  contMDiffOn_symm := hc.contMDiffOn_symm
  complexStructure x hx v := hc.rawDeriv_J hx v
  variation := hG.variation
  datum :=
    { isOpen := c.open_target
      contDiffOn_density := contMDiffOn_iff_contDiffOn.1 (hφ.comp_contMDiffOn hc.contMDiffOn_symm)
      contDiffOn_function := contMDiffOn_iff_contDiffOn.1 (hψ.comp_contMDiffOn hc.contMDiffOn_symm)
      contDiffOn_tensor := hG.contDiffOn
      invariant x hx v w := by
        simp only [chartForm, ContinuousLinearMap.bilinearComp_apply, hc.rawDeriv_symm_I_smul hx,
          hΩ, h.map_J]
      nondegenerate x hx v hv := by
        by_contra h0
        have h1 : rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x v ≠ 0 := fun h1 =>
          h0 ((hc.isHolomorphicParam hx).bijective.1 (h1.trans (map_zero _).symm))
        have h2 := hv (Complex.I • v)
        simp only [chartForm, ContinuousLinearMap.bilinearComp_apply, hc.rawDeriv_symm_I_smul hx,
          hΩ] at h2
        exact (h.pos _ _ h1).ne' ((mul_eq_zero.1 h2).resolve_left (by positivity))
      tensor_symm := hG.symm
      holomorphic := hG.holomorphic
      ricci x hx a b := h.dbar_densityForm hΩ hφ (hc.isHolomorphicParam hx) (hl x hx) a b
      dbar_function := hψ' }

end FurtherTheory.Faithful
