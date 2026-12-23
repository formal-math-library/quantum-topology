/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.PushPull
import Canon.Lemmas.KTheory.HomotopyInvariance.TubeClasses

/-!
# Push-pull depends on the identification over the middle space only

A correspondence `Z ← X → Y` takes twisted classes of `Z` to twisted classes of `Y`, once the two
twistings that `X` receives are identified.  The identification is needed over `X` alone.

## Main results

* `KTheory.KOrientation.existsUnique_pushPull`: the map of an identification over `X`.
-/

noncomputable section

namespace KTheory.KOrientation

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G K X Y Z H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [MulAction K Z] [ContinuousSMul K Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction K P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b) {φ : G →ₜ* K}
  (h : EquivariantMap G X (Along φ Z))
  {σ : CompactOperatorBundle K Z H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}

/-- **The map `f_* ∘ h^*` belongs to an identification of the twistings over `X`.**  Every Morita
equivalence `e` of `h^*σ` and `f^*τ` over `X` comes from identifications on the tubular
neighbourhood, and all of them give one map from the twisted `K`-theory of `Z` to that of `Y`. -/
theorem existsUnique_pushPull
    (e : MoritaEquivalence ((σ.along φ).pullback h) (τ.pullback f)) :
    ∃! F : σ.TwistedKDegree a →+ τ.TwistedKDegree b, ∃ θ : O.Identification h σ τ,
      ((O.restrict θ).pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv =
        (e.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv ∧
      O.pushPull h θ = F := by
  obtain ⟨θ, hθ⟩ := O.exists_restrict_eq e
  refine ⟨O.pushPull h θ, ⟨θ, hθ, rfl⟩, ?_⟩
  rintro _ ⟨θ', h', rfl⟩
  exact congrArg (AddMonoidHom.comp · (σ.pullbackClass φ h a))
    (O.pushforward_eq_of_restrict (h'.trans hθ.symm))

end KTheory.KOrientation
