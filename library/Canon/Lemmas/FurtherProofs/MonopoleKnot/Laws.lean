/-
What the monopole Floer groups of closed three-manifolds obey when the first Chern class is not
torsion.
-/
import Canon.Lemmas.MonopoleFloer.HomologySum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Laws of monopole Floer homology

All that the theorems on sutured monopole homology need of the monopole groups of closed
three-manifolds: they exist, they are carried along by diffeomorphisms, they vanish where the first
Chern class is larger on a surface than the genus allows, that of the product of a surface with the
circle is `ℤ` in the top degree, and two manifolds may be cut along a surface each and glued
crosswise.

A surface is given by a map to the circle dual to it.

## Main definitions

* `MonopoleKnot.structuresWith o η θ k a`: the spin-c structures with given values on two surfaces.
* `MonopoleKnot.Laws`: the laws.
-/

open scoped Manifold ContDiff Polynomial TensorProduct
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (IsCrossGluing IsDual)
open PropertyP (IsCircleMap)

/-- The spin-c structures whose first Chern class takes the value `k` on the surface dual to `η` and
the value `a` on the surface dual to `θ`. -/
def structuresWith {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (η θ : Y → ℂ) (k a : ℤ) : Set (Manifold.VectorFieldClass (𝓡 3) Y) :=
  {s | HasChernValue o s η k} ∩ {s | HasChernValue o s θ a}

/-- The laws of the monopole groups of closed connected oriented three-manifolds, in the spin-c
structures with a first Chern class that is not torsion. -/
structure Laws : Prop where
  /-- The groups exist. -/
  exists_isCheckHomology : ∀ {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {θ : Y → ℂ} {k : ℤ}, k ≠ 0 → HasChernValue o s θ k → ∃ V : ModuleCat.{0} ℤ[X],
      IsCheckHomology o s V
  /-- They depend only on the structure, and are carried along by diffeomorphisms. -/
  nonempty_equiv_of_diffeomorph : ∀ {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
    [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y'] {o : Manifold.Orientation (𝓡 3) Y}
    {o' : Manifold.Orientation (𝓡 3) Y'} (f : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'), o.Preserves o' f →
    ∀ {η θ : Y' → ℂ} {k a : ℤ}, k ≠ 0 → ∀ {V V' : ModuleCat.{0} ℤ},
      IsHomologySum o (structuresWith o (η ∘ f) (θ ∘ f) k a) V →
      IsHomologySum o' (structuresWith o' η θ k a) V' → Nonempty (V ≃ₗ[ℤ] V')
  /-- They vanish where the first Chern class is larger on a surface than its genus allows. -/
  subsingleton_of_lt_abs : ∀ {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {θ : Y → ℂ} {h : ℕ} {k : ℤ}, Surface.IsOfType {y | θ y = 1} h 0 0 → 1 ≤ h →
    (∀ y, θ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) → HasChernValue o s θ k → 2 * h - 2 < |k| →
    ∀ {V : ModuleCat.{0} ℤ[X]}, IsCheckHomology o s V → Subsingleton V
  /-- In the top degree the group of the product of a surface with the circle is `ℤ`. -/
  nonempty_equiv_int_of_product : ∀ {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ}, Surface.IsOfType S g 0 0 → 2 ≤ g →
    ∀ {η : Y → ℂ} {f : S × ℝ → Y}, IsCircleMap η →
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f → (∀ p t, f (p, t + 1) = f (p, t)) →
    BijOn f (univ ×ˢ Ico 0 1) univ → (∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) →
    ∀ {V : ModuleCat.{0} ℤ}, IsHomologySum o (structuresWith o η η (2 * g - 2) (2 * g - 2)) V →
      Nonempty (V ≃ₗ[ℤ] ℤ)
  /-- Two manifolds are cut along a surface each and glued crosswise.  The maps `θ₁`, `θ₂` and `θ`
  are dual to a surface that crosses the cuts, and `a` and `b` are the largest degrees. -/
  excision : ∀ {S Y₁ Y₂ Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S]
    [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
    [T2Space Y₁] [CompactSpace Y₁] [ConnectedSpace Y₁]
    [TopologicalSpace Y₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₂] [IsManifold (𝓡 3) ∞ Y₂]
    [T2Space Y₂] [CompactSpace Y₂] [ConnectedSpace Y₂]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o₂ : Manifold.Orientation (𝓡 3) Y₂}
    {o : Manifold.Orientation (𝓡 3) Z} {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z}
    {Ψ : Y₁ ⊕ Y₂ ≃ Z} {g : ℕ}, Surface.IsOfType S g 0 0 → 2 ≤ g →
    IsCrossGluing o₁ o₂ o u₁ u₂ v₁ v₂ Ψ →
    ∀ {η₁ θ₁ : Y₁ → ℂ} {η₂ θ₂ : Y₂ → ℂ} {η θ : Z → ℂ},
    IsDual η₁ u₁ → IsDual η₂ u₂ → IsDual η v₁ →
    IsCircleMap η₁ → IsCircleMap η₂ → IsCircleMap η → IsCircleMap θ₁ → IsCircleMap θ₂ →
    IsCircleMap θ →
    (∀ y ∉ range fun p => u₁ (p, 0), θ (Ψ (.inl y)) = θ₁ y) →
    (∀ y ∉ range fun p => u₂ (p, 0), θ (Ψ (.inr y)) = θ₂ y) →
    ∀ {a b : ℤ},
    (∀ a', a < a' → ∀ s ∈ structuresWith o₁ η₁ θ₁ (2 * g - 2) a', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₁ s A → Subsingleton A) →
    (∀ b', b < b' → ∀ s ∈ structuresWith o₂ η₂ θ₂ (2 * g - 2) b', ∀ A : ModuleCat.{0} ℤ[X],
      IsCheckHomology o₂ s A → Subsingleton A) →
    ∀ {V₁ V₂ V : ModuleCat.{0} ℤ},
    IsHomologySum o₁ (structuresWith o₁ η₁ θ₁ (2 * g - 2) a) V₁ →
    IsHomologySum o₂ (structuresWith o₂ η₂ θ₂ (2 * g - 2) b) V₂ →
    IsHomologySum o (structuresWith o η θ (2 * g - 2) (a + b)) V →
      (Nonempty (V₂ ≃ₗ[ℤ] ℤ) → Nonempty (V ≃ₗ[ℤ] V₁)) ∧
      (Nonempty (V ≃ₗ[ℤ] ℤ) → Nonempty (V₁ ≃ₗ[ℤ] ℤ)) ∧
      (Nontrivial (ℂ ⊗[ℤ] V) → Nontrivial (ℂ ⊗[ℤ] V₁))

end FurtherProofs.MonopoleKnot
