/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.MoritaTube
import Canon.Lemmas.KTheory.PushForward.ProductsAlong
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting

/-!
# Multiplication by twistings of a point

Multiplication by the class of the trivial representation at a point is injective, also when the
space is changed by a homeomorphism.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_multiplication`: the injective map.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X X' H F K P Q R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R]
  [MulAction G R] {τ : CompactOperatorBundle G X H P}
  {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) F Q}
  {τ' : CompactOperatorBundle G X' K R}

/-- **Multiplication by the class of the trivial representation** at a point is injective. -/
theorem Pairing.exists_multiplication {e : EquivariantMap G X X'} (he : IsHomeomorph e.1)
    (ρ : Pairing τ σ τ' (e.compMap EquivariantMap.fst)) {u : equivariantK0 σ.action}
    (hu : σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u) :
    ∃ E : τ.twistedK →+ τ'.twistedK, Function.Injective E ∧
      ∀ x z, E x = z ↔ ρ.IsProduct x.1 u z.1 := by
  have hfst : IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  let c : σ.twistedK := ⟨u, hu.augmentation_eq_zero⟩
  let E := (ρ.exteriorProduct (he.comp hfst)).flip c
  have hE : ∀ x z, E x = z ↔ ρ.IsProduct x.1 u z.1 := fun x z =>
    ρ.exteriorProduct_eq_iff (he.comp hfst) x c z
  let ρ' := ρ.toPullback e EquivariantMap.fst fun _ => rfl
  have hρ : ∀ x, ρ'.IsProduct x.1 u ((τ'.isBundleMapAlong_pullback_id e).pullClass
      he.homeomorph.isProperMap continuous_id (E x).1) := fun x =>
    ((hE x _).1 rfl).pullClass_eq (h₁ := τ.isBundleMap_id.isBundleMapAlong_id)
      (hg₁ := isProperMap_id) (h₂ := σ.isBundleMap_id.isBundleMapAlong_id) (hg₂ := isProperMap_id)
      (h₀ := τ'.isBundleMapAlong_pullback_id e) (hg := he.homeomorph.isProperMap)
      (hψ := continuous_id) (μ' := ρ') hfst rfl rfl (fun _ _ => rfl) (pullClass_self _ _)
      (pullClass_self _ _) rfl
  refine ⟨E, fun x y hxy => Subtype.ext ?_, hE⟩
  exact (existsUnique_isProduct_point ρ' hu (hρ y).augmentation_product).unique
    ⟨x.2, by rw [← hxy]; exact hρ x⟩ ⟨y.2, hρ y⟩

end KTheory.CompactOperatorBundle
