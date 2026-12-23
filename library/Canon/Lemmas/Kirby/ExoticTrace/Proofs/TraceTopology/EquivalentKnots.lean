/-
Knot traces of Fenn-Rourke equivalent framed knots.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.FennRourkeSurgery
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.TraceTopology.Homeomorphism

/-!
# Traces of framed knots related by Fenn–Rourke moves

Fenn–Rourke moves keep the oriented boundary, so for framing `±1` they keep the homeomorphism
type of the trace, given the classification of the fillings by Boyer.

## Main results

* `Kirby.ExoticTrace.nonempty_homeomorph_of_fennRourkeEquivalent`.
-/

open AlgebraicTopology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Kirby.ExoticTrace

open SimplyConnectedFour.Forms (H₂)

variable {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) 1 X] {o : Manifold.Orientation (𝓡∂ 4) X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) 1 Y] {o' : Manifold.Orientation (𝓡∂ 4) Y}

/-- **Traces of equivalent framed knots.**  Given the classification by Boyer, two knots with
framing `n = ±1` that isotopies and Fenn–Rourke moves relate have homeomorphic traces. -/
theorem nonempty_homeomorph_of_fennRourkeEquivalent
    (hF : ∀ (X Y M N : Type)
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
      [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
      [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
      [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (oX : Manifold.Orientation (𝓡∂ 4) X) (oY : Manifold.Orientation (𝓡∂ 4) Y)
      (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
      (i : M → X) (j : N → Y) (h : M ≃ₜ N),
      oM.IsBoundary i oX → oN.IsBoundary j oY →
        Manifold3.IsIntegralHomologySphere (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) N →
        oM.HomeomorphPreserves oN h →
      (∃ P, Manifold.IsHomologyIntersectionForm oX (k := 2) P) ∧
        ∀ P Q, Manifold.IsHomologyIntersectionForm oX (k := 2) P →
          Manifold.IsHomologyIntersectionForm oY (k := 2) Q →
          ∀ φ : H₂ X ≃ₗ[ℤ] H₂ Y, (∀ x y, Q (φ x) (φ y) = P x y) →
              ∃ f : X ≃ₜ Y, ∀ m, f (i m) = j (h m))
    (hK : FennRourkeEquivalent (⟨K, fun _ => n⟩ :
        Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ⟨K', fun _ => n⟩)
    (h : IsKnotTrace K n X o) (h' : IsKnotTrace K' n Y o') (hn : n.natAbs = 1) :
    Nonempty (X ≃ₜ Y) :=
  nonempty_homeomorph_of_surgery hF
    (fun _ _ _ _ _ _ _ _ _ _ hM hN => hM.exists_homeomorphPreserves_of_fennRourkeEquivalent hN hK)
    h h' hn

end Kirby.ExoticTrace

end
