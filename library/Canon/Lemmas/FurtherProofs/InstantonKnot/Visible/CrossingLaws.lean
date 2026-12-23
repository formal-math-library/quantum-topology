/-
What is asked of a Floer theory on three-manifolds that are glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CrossGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws

/-!
# Theories of three-manifolds glued crosswise

Two closed three-manifolds are cut along a surface each and glued crosswise.  If a theory takes the
bound on the surface in the new manifold, for a suitable curve, then it takes the bound in each of
the two.

## Main definition

* `FurtherProofs.InstantonKnot.IsCrossingTheory`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The laws for the functions `K` that a theory `B` has for a closed oriented three-manifold and a
closed curve `w` in it, when two manifolds are cut along a surface each and glued crosswise.  There
are curves in the class of each loop.  If curves are odd on the two surfaces, then there is one in
the new manifold that is odd on maps that come from the second manifold and are constant on the
first one, as the curve there is.  For this curve the functions are bounded on the surface, and if
the bound is taken then it is taken on the first manifold. -/
structure IsCrossingTheory
    (B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop)
    (odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop) : Prop where
  exists_odd : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {c : ℝ → N},
    IsClosedCurve univ c → ∃ w, ∀ {η : N → ℂ} {m : ℤ}, IsCircleMap η → HasDegree η c m → Odd m →
      odd N w η
  exists_curve : ∀ {S N N' Z : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N'] [T2Space N']
    [CompactSpace N'] [ConnectedSpace N'] [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z]
    [ConnectedSpace Z] {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}
    {oZ : Manifold.Orientation (𝓡 3) Z} {u : S × ℝ → N} {u' : S × ℝ → N'} {v v' : S × ℝ → Z}
    {Ψ : N ⊕ N' ≃ Z} {w : Set N} {w' : Set N'} {E : N → ℂ} {E' : N' → ℂ},
    IsCrossGluing o o' oZ u u' v v' Ψ → IsConnectedFibre E → IsDual E u → odd N w E →
    IsCircleMap E' → IsDual E' u' → odd N' w' E' → ∃ κ : Set Z,
      (∀ {η : N' → ℂ} {z : ℂ}, IsCircleMap η → (∀ s, ∀ᶠ x in 𝓝 (s, (0 : ℝ)), η (u' x) = z) →
        odd N' w' η → odd Z κ (Sum.elim (fun _ => z) η ∘ Ψ.symm)) ∧
      ∀ {K : (Z → ℂ) → ℂ} {θ : Z → ℂ}, B Z oZ κ K → IsCircleMap θ → IsDual θ v →
        ∃ n : ℤ, K θ = n ∧ n ≤ complexity E ∧
          (n = complexity E → ∃ K', B N o w K' ∧ K' E = complexity E)

end FurtherProofs.InstantonKnot
