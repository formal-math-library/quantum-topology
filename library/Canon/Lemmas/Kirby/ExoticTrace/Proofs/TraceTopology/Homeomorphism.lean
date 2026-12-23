/-
Knot traces with homeomorphic boundaries are homeomorphic.
-/
import Canon.Lemmas.Kirby.ExoticTrace.Proofs.TraceTopology.Form
import Canon.Manifold.OrientedHomeomorphic

/-!
# Homeomorphic knot traces

By the classification of compact simply connected four-manifolds bounded by homology spheres,
two traces with the same framing one or minus one are homeomorphic as soon as the surgeries on
the two knots are homeomorphic preserving orientation: their forms are isometric.

## Main results

* `Kirby.ExoticTrace.nonempty_homeomorph_of_surgery`.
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

/-- **Traces are determined by their boundaries.**  Given the theorem of Boyer (the classification
of compact simply connected smooth four-manifolds with a homology sphere as boundary) and an
orientation preserving homeomorphism between any two surgeries on the two knots with framing
`n = ±1`, the two traces are homeomorphic. -/
theorem nonempty_homeomorph_of_surgery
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
    (hB : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
      (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N),
      IsSurgery ⟨K, fun _ => n⟩ M oM → IsSurgery ⟨K', fun _ => n⟩ N oN →
        ∃ h : M ≃ₜ N, oM.HomeomorphPreserves oN h)
    (h : IsKnotTrace K n X o) (h' : IsKnotTrace K' n Y o') (hn : n.natAbs = 1) :
    Nonempty (X ≃ₜ Y) := by
  have := h.1
  have := h'.1
  have := h.t2Space
  have := h.compactSpace
  have := h.simplyConnectedSpace
  have := h'.t2Space
  have := h'.compactSpace
  have := h'.simplyConnectedSpace
  obtain ⟨M, _, _, _, oM, i, hi, hsM, hM⟩ := h.exists_isBoundary_homologySphere hn
  obtain ⟨N, _, _, _, oN, j, hj, hsN, hN⟩ := h'.exists_isBoundary_homologySphere hn
  obtain ⟨e, he⟩ := hB M oM N oN hsM hsN
  obtain ⟨φ, hφ⟩ := exists_linearEquiv_form h h' hn
  obtain ⟨Q, hQ, -⟩ := SimplyConnectedFour.Forms.exists_unimodular_form_of_homologySphere hj hN
  obtain ⟨⟨P, hP⟩, hiso⟩ := hF X Y M N o o' oM oN i j e hi hj hM hN he
  obtain ⟨f, -⟩ := hiso P Q hP hQ φ (hφ P Q hP hQ)
  exact ⟨f⟩

end Kirby.ExoticTrace

end
