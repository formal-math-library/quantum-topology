/-
What is asked of a Floer theory that measures surfaces in closed three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Theories that measure surfaces

Instanton homology with its operators for the surfaces of a closed three-manifold gives functions
that assign a number to each map to the circle: the eigenvalue of the operator of its fibre on a
common eigenvector.  Monopole homology gives the values of the first Chern classes of the structures
with non-zero group.  The laws of these functions are collected here.

## Main definitions

* `FurtherProofs.InstantonKnot.IsAdditive`
* `FurtherProofs.InstantonKnot.IsConnectedFibre`
* `FurtherProofs.InstantonKnot.IsSurfaceTheory`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

section Maps

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The function `K` is a homomorphism from the classes of maps to the circle. -/
structure IsAdditive {A : Type*} [AddCommGroup A] (K : (N → ℂ) → A) : Prop where
  mul : ∀ {E E' : N → ℂ}, IsCircleMap E → IsCircleMap E' → K (fun x => E x * E' x) = K E + K E'
  exp : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → K (fun x => exp (f x * I)) = 0

/-- The fibre of the map `E` to the circle over `1` is regular, connected and of genus at least
two. -/
structure IsConnectedFibre (E : N → ℂ) : Prop extends IsCircleMap E where
  mfderiv_ne_zero : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0
  isConnected : IsConnected {x | E x = 1}
  hasDualCurves : HasDualCurves {x | E x = 1} 3

/-- The value of `K` on the map `E` is an integer, and at most the complexity of the fibre. -/
def IsBounded (K : (N → ℂ) → ℂ) (E : N → ℂ) : Prop :=
  ∃ n : ℤ, K E = n ∧ n ≤ complexity E

end Maps

/-- The laws for the functions `K` that a theory `B` has for a closed oriented three-manifold and a
closed curve `w` in it.  They are homomorphisms, bounded on connected surfaces on which the curve is
odd; the bound is taken for surface bundles; and if it is taken on the double of the complement of a
fibre, for a curve that is odd on a given surface, then it is taken on the manifold. -/
structure IsSurfaceTheory
    (B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop)
    (odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop) : Prop where
  isAdditive : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {K : (N → ℂ) → ℂ}, B N o w K → IsAdditive K
  odd_of_mul : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {w : Set N} {E F : N → ℂ} {f : N → ℝ}, IsCircleMap E → IsCircleMap F →
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → odd N w (fun x => E x * (F x ^ 2 * exp (f x * I))) → odd N w E
  isBounded : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {K : (N → ℂ) → ℂ} {E : N → ℂ}, B N o w K →
    IsConnectedFibre E → odd N w E → IsBounded K E
  of_mfderiv_ne_zero : ∀ {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {w : Set N} {E : N → ℂ},
    IsConnectedFibre E → odd N w E → (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) →
    ∃ K, B N o w K ∧ K E = complexity E
  of_double : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) {w : Set N} {E : N → ℂ}, IsConnectedFibre E → odd N w E →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ},
    IsCollar E J ρ → ∀ {r : ℝ} (H : IsFold 3 E r), Real.pi - ρ < r → ConnectedSpace H.Double →
    ∀ {g b : S → ℂ}, IsCrossing g b → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) →
    ∀ {G : H.Double → ℂ} (k : ℕ), IsConnectedFibre G →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (w' : Set H.Double), odd H.Double w' G ∧
      ∀ K, B H.Double o' w' K → ∃ n : ℤ, K H.angle = n ∧ n ≤ complexity E ∧
        (n = complexity E → ∃ K', B N o w K' ∧ K' E = complexity E)

end FurtherProofs.InstantonKnot
