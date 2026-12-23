/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples

/-!
# Products with a class at a point and classes that are zero at an element

The product of a twisted class with the class of the trivial representation in a twisting of a point
is zero at an element of a commutative group if and only if the class is.

## Main results

* `KTheory.CompactOperatorBundle.isZeroAlong_iff_of_isProduct`: products with the trivial class.
-/

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {K G X H P P' Q : Type} [Group K] [TopologicalSpace K] [IsMulCommutative K] [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle G X H P'}
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q}

/-- A product with a class at a point is pulled back to the points that `t` fixes. -/
theorem Pairing.exists_isProduct_fixed (ν : Pairing τ σ₀ τ' EquivariantMap.fst) (φ : K →ₜ* G)
    (t : K) : ∃ (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction K Q')
      (σ : CompactOperatorBundle K (WithTrivialAction K PUnit.{1}) H Q')
      (F : Q' → Q) (hσ : IsBundleMapAlong φ.toMonoidHom σ σ₀ (fun _ => default) F)
      (μ : Pairing ((τ.along φ).pullback (fixedInclusion (X := Along φ X) t)) σ
        ((τ'.along φ).pullback (fixedInclusion (X := Along φ X) t)) EquivariantMap.fst),
      ∀ {y c y'}, ν.IsProduct y c y' → μ.IsProduct
        ((τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ X) t) (map_continuous φ) y)
        (hσ.pullClass (isProperMap_of_unique _) (map_continuous φ) c)
        ((τ'.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)).pullClass
          (isProperMap_fixedInclusion (X := Along φ X) t) (map_continuous φ) y') := by
  let e : EquivariantMap K (WithTrivialAction K PUnit.{1})
      (Along φ (WithTrivialAction G PUnit.{1})) :=
    ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  have hi := isProperMap_fixedInclusion (X := Along φ X) t
  have hσ := σ₀.isBundleMapAlong_pullback φ e
  have hτ := τ.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)
  have hτ' := τ'.isBundleMapAlong_pullback φ (fixedInclusion (X := Along φ X) t)
  refine ⟨_, _, _, (σ₀.along φ).pullback e, _, hσ, ν.pullAlong hτ hσ fun _ => rfl,
    fun {y c y'} h => ?_⟩
  exact Pairing.IsProduct.restrict (map_continuous φ) (Pairing.isPairingMap_of_comp rfl rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
      (Homeomorph.prodUnique _ _).isHomeomorph (hτ.pullSections_translate hi)
        (hσ.pullSections_translate (isProperMap_of_unique _)) (hτ'.pullSections_translate hi) h

variable [IsTopologicalGroup K] [CompactSpace K] [IsTopologicalGroup G] [CompactSpace G]
  {φ : K →ₜ* G} {t : K} {f : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ))} {y : equivariantK0 τ.action}
  {y' : equivariantK0 τ'.action} {c₀ : equivariantK0 σ₀.action}

/-- The **product with the class of the trivial representation** at a point does not change that a
class is zero at `t`: over the fixed points it is injective and linear over the representations. -/
theorem isZeroAlong_iff_of_isProduct
    (hc₀ : σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    (ν : Pairing τ σ₀ τ' EquivariantMap.fst) (hy : y ∈ τ.twistedK) (h : ν.IsProduct y c₀ y') :
    τ'.IsZeroAlong φ t f y' ↔ τ.IsZeroAlong φ t f y := by
  obtain ⟨Q', _, _, σ, F, hσ, μ, hμ⟩ := ν.exists_isProduct_fixed φ t
  have hc : σ.IsSplitRepresentationClass (1 : K →* Matrix (Fin 1) (Fin 1) ℂ)
      (hσ.pullClass (isProperMap_of_unique _) (map_continuous φ) c₀) :=
    hc₀.pullClass hσ (isProperMap_of_unique _) (map_continuous φ)
  have hk := (τ.isBundleMapAlong_pullback φ
    (fixedInclusion (X := Along φ X) t)).augmentation_pullClass
      (isProperMap_fixedInclusion (X := Along φ X) t) (map_continuous φ) hy
  refine isZeroAlong_iff.trans (Iff.trans (exists_congr fun e => and_congr_right fun _ => ?_)
    isZeroAlong_iff.symm)
  have hp := ((hμ h).repAct f).repAct e
  have h₁ := μ.isProduct_zero_left hp.isHomeomorph hp.augmentation_right
  refine ⟨fun h₀ => ?_, fun h₀ => ?_⟩
  · exact (existsUnique_isProduct_point μ hc (zero_mem _)).unique
      ⟨repAct_mem_twistedK (repAct_mem_twistedK hk f) e,
        (congrArg (fun z => μ.IsProduct _ _ z) h₀).mp hp⟩ ⟨zero_mem _, h₁⟩
  · exact ((congrArg (fun z => μ.IsProduct z _ _) h₀).mp hp).unique h₁

end KTheory.CompactOperatorBundle
