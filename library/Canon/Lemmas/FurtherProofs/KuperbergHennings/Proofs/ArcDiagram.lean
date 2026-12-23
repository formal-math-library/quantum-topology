/-
Framed Heegaard diagrams with the crossings and the numbers of the arcs of a page.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph

/-!
# Heegaard diagrams from the arcs of a page

The arcs of the page of a planar open book give a Heegaard diagram of it. Its lower circles run
through the crossings on the lines above the slots, its upper circles through the crossings on the
images of the lines below the slots. The diagram presents a framing for which the number of a
crossing is the number of half-turns which the image makes up to the crossing, up to even numbers
which depend on the two circles only.

## Main definitions

* `FurtherProofs.KuperbergHennings.HasArcDiagram line image lineList imageList N o`: the manifold
  with the orientation `o` has such a diagram.

## Main results

* `FurtherProofs.KuperbergHennings.HasArcDiagram.map_diffeomorph`: diffeomorphic manifolds have
  the same diagrams.
-/

open scoped ContDiff Manifold
open Kuperberg

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {H M : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M] {n m : ℕ}
  {line image : Fin m → Fin n} {lineList imageList : Fin n → List (Fin m)} {N : Fin m → ℤ}
  {o : Manifold.Orientation J M}

/-- **A Heegaard diagram with the crossings of the arcs of a page.** The lower circle `j` passes the
crossings `lineList j` and the upper circle `k` the crossings `imageList k`, both in the opposite
order. The diagram presents a framing for which both circles turn by half a turn; the first number
of the crossing `x` is `N x`, up to an even number for each of its two circles, and the second
number is a sum of numbers of the two circles. -/
def HasArcDiagram (line image : Fin m → Fin n) (lineList imageList : Fin n → List (Fin m))
    (N : Fin m → ℤ) (o : Manifold.Orientation J M) : Prop :=
  ∃ (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace J p) (H₁ H₂ : Set M)
    (α γ : Fin n → Circle → M) (N' T : Fin m → ℤ) (c c' e e' : Fin n → ℤ),
    IsFramedHeegaardCode o F H₁ H₂ α γ (fun j => (1 / 2, (lineList j).reverse))
      (fun k => (1 / 2, (imageList k).reverse)) N' T ∧
    Integrals.IsFramedValue.IsPresented o F H₁ H₂ α γ ∧
    ∀ x, N' x = N x + 2 * (c (line x) + c' (image x)) ∧ T x = e (line x) + e' (image x)

/-- A diffeomorphism which preserves the orientation carries a Heegaard diagram with the crossings
of the arcs of a page to such a diagram. -/
theorem HasArcDiagram.map_diffeomorph {H' M' : Type*} [TopologicalSpace H']
    {J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace H' M'] [IsManifold J' ∞ M'] {o' : Manifold.Orientation J' M'}
    (h : HasArcDiagram line image lineList imageList N o) (φ : M ≃ₘ^∞⟮J, J'⟯ M')
    (hφ : o.Preserves o' φ) : HasArcDiagram line image lineList imageList N o' := by
  obtain ⟨F, H₁, H₂, α, γ, N', T, c, c', e, e', h₁, h₂, h₃⟩ := h
  obtain ⟨G, hG⟩ := Manifold.exists_frame_map_diffeomorph φ F
  exact ⟨G, φ '' H₁, φ '' H₂, fun i z => φ (α i z), fun i z => φ (γ i z), N', T, c, c', e, e',
    h₁.map_diffeomorph φ hφ hG, h₂.map_diffeomorph φ hφ hG, h₃⟩

end FurtherProofs.KuperbergHennings

end
