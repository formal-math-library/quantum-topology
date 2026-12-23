/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AffineAction
import Canon.Lemmas.KTheory.FHT.PointRestrict

/-!
# Weights and elements that normalise the torus

An element `g` with `a (A y) = g * a y * g⁻¹` moves the splitting classes.  A map of twistings
over points that lies over the translation by `g` pulls a class with given weights, for the moved
class of splittings, back to the class with the weights composed with `A`.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.hasPointWeights_conj`: the pull-back.
-/

noncomputable section

open scoped ZeroAtInfty

namespace KTheory.CompactOperatorBundle.IsBundleMapAlong

variable {ι G X P Γ Δ X₀ X₁ H P₀ P₁ : Type*} [Fintype ι] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
  [TopologicalSpace X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀] [Subsingleton X₀]
  [TopologicalSpace X₁] [MulAction Δ X₁] [ContinuousSMul Δ X₁] [Subsingleton X₁]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [T2Space Δ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₀] [MulAction Γ P₀] [TopologicalSpace P₁] [MulAction Δ P₁]
  {τ : CompactOperatorBundle G X H P} {τ₀ : CompactOperatorBundle Γ X₀ H P₀}
  {τ₁ : CompactOperatorBundle Δ X₁ H P₁} {ψ : Δ →* Γ} {f : X₁ → X₀} {F' : P₁ → P₀}
  {a : (ι → ℝ) → G} {g : G} {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} {hg : ∀ y, a (A y) = g * a y * g⁻¹}
  {hA : ∀ m : ι → ℤ, ∃ m' : ι → ℤ, A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)}
  {inc₀ : Γ →* G} {inc₁ : Δ →* G} {F₀ : P₀ → P} {F₁ : P₁ → P}

/-- **The pull-back along a translation composes the weights with the automorphism.** -/
theorem hasPointWeights_conj (hb : IsBundleMapAlong ψ τ₁ τ₀ f F') (hψ : Continuous ψ)
    (hf : IsProperMap f) {q : P₁} (hinc : ∀ k, inc₀ (ψ k) = g * inc₁ k * g⁻¹)
    (hF : F₀ (F' q) = g • F₁ q) {C₀ C₁ : τ.SplittingClass a} (hC : C₁.map g A hg hA = C₀)
    {μ : (ι → ℤ) → (ι → ℤ)}
    (hμ : ∀ ν y, LieStrata.weightForm (μ ν) y = LieStrata.weightForm ν (A y))
    {j m : ℕ} (hj : j = 2 * m)
    {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0} {w : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C₀ inc₀ F₀ (F' q) (τ₀.pointEquiv (F' q) hj x).1 w) :
    HasPointWeights a C₁ inc₁ F₁ q (τ₁.pointEquiv q hj
      (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
        (EuclideanSpace ℝ (Fin j)) x)).1 (w.mapDomain μ) := fun S hS hSf e z he hr => by
  rw [hb.character_pointEquiv_pullback hψ hf q hj x e,
    h (S.map g A hg hA) (by rw [← hC, ← hS, SplittingClass.map_toClass])
      (show g • S.frame = F₀ (F' q) by rw [hSf, hF]) (hb.frameExtensionAlong q e) (A z)
      (show inc₀ (ψ (τ₁.frameHom q e)) = a (A z) by rw [hinc, he, hg]) ?_,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  · refine Finsupp.sum_congr fun ν _ => ?_
    simp only [weightExp, hμ]
  · rw [TorusSplitting.map_rep, A.symm_apply_apply]
    exact hr

end KTheory.CompactOperatorBundle.IsBundleMapAlong
