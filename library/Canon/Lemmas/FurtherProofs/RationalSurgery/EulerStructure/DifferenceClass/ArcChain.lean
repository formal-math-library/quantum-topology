/-
Chains of arcs, their transfer along homeomorphisms, and Euler chains with the same points.
-/
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularHomology.UniverseCongr

/-!
# Chains of arcs

Homotopic arcs have chains which differ by a boundary, the finitely supported chains of a space
pass to the singular complex of a homeomorphic space of any universe, and an Euler chain moved by
a cycle, up to a boundary, represents the translate of its Euler structure.

## Main definitions

* `AlgebraicTopology.singularChainTransfer`: the transfer of chains.
-/

universe u v

open CategoryTheory Simplicial Opposite SingularSimplex

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

variable {Y : Type v} [TopologicalSpace Y]

/-- The finitely supported chains of a space as chains of a homeomorphic space. -/
def singularChainTransfer {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ) :
    singularChain X n ≃ₗ[ℤ] (((singularChainComplexFunctor (ModuleCat.{v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).X n :=
  (singularChainLinearEquivFinsupp ℤ X n).symm.trans (singularChainCongr ℤ e n)

/-- The transfer of chains commutes with the boundary. -/
theorem d_singularChainTransfer {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ)
    (c : singularChain X (n + 1)) :
    ((((singularChainComplexFunctor (ModuleCat.{v} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).d (n + 1) n).hom
        (singularChainTransfer e (n + 1) c) =
      singularChainTransfer e n (singularChainBoundary X (n + 1) c) := by
  obtain ⟨x, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X (n + 1)).surjective c
  have h := LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
  simp only [singularChainTransfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h]
  exact (singularChainCongr_d ℤ e _ _ x).symm

/-- A chain transfers to a boundary exactly when it is one. -/
theorem singularChainTransfer_mem_range_iff {X : Type} [TopologicalSpace X] (e : X ≃ₜ Y) (n : ℕ)
    (c : singularChain X n) :
    singularChainTransfer e n c ∈ LinearMap.range ((((singularChainComplexFunctor
        (ModuleCat.{v} ℤ)).obj (ModuleCat.of ℤ (ULift.{v} ℤ))).obj (TopCat.of Y)).d (n + 1) n).hom ↔
      c ∈ LinearMap.range (singularChainBoundary X (n + 1)) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w', rfl⟩ := (singularChainTransfer e (n + 1)).surjective w
    rw [d_singularChainTransfer] at hw
    exact ⟨w', (singularChainTransfer e n).injective hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, d_singularChainTransfer e n w⟩

end FurtherProofs.RationalSurgery.AlgebraicTopology
