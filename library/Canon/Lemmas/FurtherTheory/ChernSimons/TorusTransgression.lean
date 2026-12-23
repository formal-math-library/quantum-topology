/-
The transgression of circle connections on the three-torus against a constant classifying map.
-/
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.FurtherTheory.ChernSimons.TransgressionIndependence
import Canon.Lemmas.Manifold.FundamentalCyclePushDense

/-!
# The transgression on the three-torus

For the connection of amplitude `c` on the trivial circle bundle over the three-torus and a
classifying map over a constant map of bases, the universal cochain vanishes on the torus and the
transgression form integrates to `c² / (2π)`, both modulo the integers.

## Main results

* `FurtherTheory.Transgression.exists_constantMap_torus`: the data and the two values.
-/

open Bundle MulOpposite Manifold Set
open scoped Manifold ContDiff Real
open ChernSimons.TrivialisedFields (product isSmooth_product)
open ChernSimons ChernSimons.CircleAction

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.Transgression

attribute [local instance] PrincipalBundle.rightMulAction

variable {lam : AlgebraicTopology.singularCohomologyB ℤ (MilnorJoin.Base Circle) ℤ 4}
  (D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle) lam)

/-- A classifying map over a constant, a connection's forms for it, and a fundamental cycle with
the two values. -/
theorem exists_constantMap_torus (hD : D.form = CircleLevel.levelForm) (c : ℝ) :
    ∃ (F : (product Circle (FlatTorus 3)).E → D.bundle.E) (b : D.B)
      (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ)
      (Ω : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 4]→L[ℝ] ℝ),
      ContMDiff ((𝓡 3).prod (𝓡 1)) D.IP ∞ F ∧ (∀ (g : Circle) p, F (op g • p) = op g • F p) ∧
      (∀ p, b = D.bundle.proj (F p)) ∧
      pullback ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj η =
        LieGroup.chernSimonsForm (k := 1) (𝒜 := ⊤) D.form
          ⟨fun p => D.connection (F p) ∘L mfderiv ((𝓡 3).prod (𝓡 1)) D.IP F p,
            AffineSubspace.mem_top _ _ _⟩
          ⟨torusConnection c, AffineSubspace.mem_top _ _ _⟩ ∧
      pullback ((𝓡 3).prod (𝓡 1)) (𝓡 3) (product Circle (FlatTorus 3)).proj Ω =
        LieGroup.invariantForms.chernWeilForm (𝓡 1) ((𝓡 3).prod (𝓡 1)) D.form
          (torusConnection c) ∧
      ∃ x : SmoothFundamentalCycle (FlatTorus.orientation 3) 3,
        chainBoundary 2 x.chain = 0 ∧
        (D.cochain (pushChain (f := fun _ : FlatTorus 3 => b) contMDiff_const 3 x.chain) :
          AddCircle (1 : ℝ)) = 0 ∧
        (chainIntegral (𝓡 3) η x.chain : AddCircle (1 : ℝ)) =
          ((c ^ 2 / (2 * π) : ℝ) : AddCircle (1 : ℝ)) := by
  have hv := isClosedActionValue_torusConnection D hD c
  obtain ⟨F₁, x, f₁, hf₁, hfF₁⟩ := hv.2.1
  obtain ⟨F, b, η, Ω, hF, hFg, hb, hη, hΩ, h⟩ := exists_constantMap D
    (isConnection_torusConnection c) (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≤ 3 by simp)
    (F₁.1 (unitSection 0)) contMDiff_unitSection fun _ => rfl
  exact ⟨F, b, η, Ω, hF, hFg, hb, hη, hΩ, x, x.chainBoundary_eq_zero,
    (h F₁ f₁ hf₁ hfF₁ x.chain x.chainBoundary_eq_zero).1,
    (h F₁ f₁ hf₁ hfF₁ x.chain x.chainBoundary_eq_zero).2.trans (hv.2.2 F₁ x f₁ hf₁ hfF₁)⟩

end FurtherTheory.Transgression

end
