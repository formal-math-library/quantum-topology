/-
From an isometry of hyperbolic manifolds to the equality of their invariants.
-/
import Canon.Lemmas.Riemannian.VolumePullback
import Canon.Riemannian.Complete
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.Isometry
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Homotopy.Equiv

/-!
# Geometric invariants of isometric hyperbolic manifolds

A homotopy equivalence of path connected spaces gives an isomorphism of their fundamental groups
at any base points, and isometric manifolds have the same volume and the same value of every
isometry invariant.

## Main results

* `Hyperbolic.nonempty_fundamentalGroup_mulEquiv`: an isomorphism of fundamental groups from a
  homeomorphism or a homotopy equivalence.
* `Hyperbolic.isometric_and_invariants_eq_of_isIsometry`: the conclusion from an isometry.
-/

open scoped Manifold ContDiff ContinuousMap
open Bundle Riemannian

universe u w

noncomputable section

namespace Hyperbolic

/-- Homotopy equivalent path connected spaces have isomorphic fundamental groups. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace Y] (e : X ≃ₕ Y) (x : X) (y : Y) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y y) :=
  let E : FundamentalGroupoid X ≌ FundamentalGroupoid Y :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  ⟨(E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ y)⟩

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- Path connected spaces with isomorphic fundamental groups or that are homeomorphic or homotopy
equivalent have isomorphic fundamental groups at any base points. -/
theorem nonempty_fundamentalGroup_mulEquiv [PathConnectedSpace N] (x : M) (y : N)
    (hMN : Nonempty (FundamentalGroup M x ≃* FundamentalGroup N y) ∨ Nonempty (M ≃ₜ N) ∨
      Nonempty (M ≃ₕ N)) : Nonempty (FundamentalGroup M x ≃* FundamentalGroup N y) := by
  rcases hMN with h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact h
  · exact nonempty_fundamentalGroup_mulEquiv_of_homotopyEquiv e.toHomotopyEquiv x y
  · exact nonempty_fundamentalGroup_mulEquiv_of_homotopyEquiv e x y

/-- Isometric complete hyperbolic manifolds have the same volume and the same value of every
quantity that takes equal values on isometric hyperbolic manifolds. -/
theorem isometric_and_invariants_eq_of_isIsometry [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : N => TangentSpace (𝓡 n) x))
    (hgc : IsComplete g) (hg : HasConstantCurvature g (-1))
    (hhc : IsComplete h) (hh : HasConstantCurvature h (-1))
    {f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N} (hf : IsIsometry g h f) :
    (∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsIsometry g h f) ∧
    Riemannian.volume g = Riemannian.volume h ∧
    ∀ (V : Type w)
      (I : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X],
        ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : X => TangentSpace (𝓡 n) x) → V),
      (∀ (X Y : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
          [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
          [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
          [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
          (a : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
            (fun x : X => TangentSpace (𝓡 n) x))
          (b : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
            (fun x : Y => TangentSpace (𝓡 n) x)),
          IsComplete a → HasConstantCurvature a (-1) → IsComplete b →
          HasConstantCurvature b (-1) → (∃ f : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, IsIsometry a b f) →
          I X a = I Y b) →
      I M g = I N h :=
  ⟨⟨f, hf⟩, hf.volume_eq, fun _ _ hI => hI M N g h hgc hg hhc hh ⟨f, hf⟩⟩

end Hyperbolic
