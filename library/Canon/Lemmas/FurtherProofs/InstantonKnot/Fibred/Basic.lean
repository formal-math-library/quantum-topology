/-
Maps to the circle that are homotopic to fibrations, and theories whose top part can be a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Laws

/-!
# Fibred maps and lines

A surface theory detects fibrations when the part on which its bound is taken is a line exactly for
maps homotopic to fibrations.  Here is what is asked of lines.

## Main definitions

* `FurtherProofs.InstantonKnot.IsFibredMap`
* `FurtherProofs.InstantonKnot.IsLineTheory`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- The map `E` to the circle is homotopic to a map without critical points, whose fibre over `1` is
at least as complex as that of `E`. -/
def IsFibredMap {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (E : N → ℂ) : Prop :=
  ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
    (∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => E y * exp (u y * I)) x ≠ 0) ∧
    complexity E ≤ complexity fun y => E y * exp (u y * I)

/-- The laws for a property `line` of a surface theory: the part of the theory in which the map `E`
to the circle has the value `n` has dimension at most one.  Then only one function of the theory has
this value; smaller parts have the property too; and it passes from a manifold to the double of the
complement of a fibre. -/
structure IsLineTheory
    (B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop)
    (odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop)
    (line : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → (N → ℂ) → ℤ → Prop) :
    Prop extends IsSurfaceTheory B odd where
  eq_of_line : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {E : N → ℂ} {n : ℤ}, IsCircleMap E →
    line N o w E n → ∀ {K K' : (N → ℂ) → ℂ}, B N o w K → B N o w K' → K E = n → K' E = n →
    ∀ {F : N → ℂ}, IsCircleMap F → K F = K' F
  line_of_imp : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    {o : Manifold.Orientation (𝓡 3) N} {w : Set N} {E E' : N → ℂ} {n n' : ℤ}, IsCircleMap E →
    IsCircleMap E' → (∀ K, B N o w K → K E' = n' → K E = n) → line N o w E n → line N o w E' n'
  line_double : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) {w : Set N} {E : N → ℂ}, IsConnectedFibre E → odd N w E →
    line N o w E (complexity E) →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ},
    IsCollar E J ρ → ∀ {r : ℝ} (H : IsFold 3 E r), Real.pi - ρ < r → ConnectedSpace H.Double →
    ∀ {g b : S → ℂ}, IsCrossing g b → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) →
    ∀ {G : H.Double → ℂ} (k : ℕ), IsConnectedFibre G →
      (∀ y s, ∀ t ∈ Ioo (-ρ) 0, H.proj y = J (s, t) → G y = g s * H.angle y ^ (2 * k + 1)) →
    ∃ (o' : Manifold.Orientation (𝓡 3) H.Double) (w' : Set H.Double), odd H.Double w' G ∧
      (∀ K, B H.Double o' w' K → ∃ n : ℤ, K H.angle = n ∧ n ≤ complexity E) ∧
      line H.Double o' w' H.angle (complexity E)

end FurtherProofs.InstantonKnot
