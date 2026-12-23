/-
The diagram of a grid diagram is a diagram of every link it presents.
-/
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.Grid.GridLinkRolled
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.GridLinkDiagram

/-!
# The diagram of a presented link

If a grid diagram `G` presents a link, an isotopy takes the rolled link of `G` to it and extends
to a family of diffeomorphisms of the sphere that starts at the identity.  Its last member
preserves orientation and carries the diagram of the transpose of `G` on the Clifford torus to a
diagram of the presented link (Manolescu, Ozsváth and Sarkar, Section 3).

## Main results

* `FloerAnalysis.Grid.exists_linkDiagram_of_presentsAt`: the diagram of a presented link.
* `FloerAnalysis.Grid.exists_knotDiagram_of_presents`: the diagram of a presented knot.
-/

noncomputable section

open Set Metric HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis.Grid
open _root_.Grid (Diagram)
open FurtherProofs.RationalSurgery.Manifold3 (cliffordLowerSide cliffordUpperSide)

variable {n l : ℕ}

/-- **The diagram of a presented link**: for a grid presentation `G` of `K` a diffeomorphism of
the sphere which preserves orientation carries the diagram of the transpose of `G` on the
Clifford torus, with its complex structure, to a diagram of `K`. -/
theorem exists_linkDiagram_of_presentsAt (hn : n ≠ 0) {G : Diagram n} {start : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hK : G.PresentsAt start K) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 n (φ '' cliffordLowerSide)
        (φ '' cliffordUpperSide) (fun i => φ ∘ lowerGridCircle n i)
        (fun i => φ ∘ upperGridCircle n i) (φ ∘ cliffordInclusion ∘ whitePoint G.transpose)
        (φ ∘ cliffordInclusion) ∧
      Manifold3.IsLinkDiagram 1 n (φ '' cliffordLowerSide) (φ '' cliffordUpperSide)
        (fun i => φ ∘ lowerGridCircle n i) (fun i => φ ∘ upperGridCircle n i)
        (φ ∘ cliffordInclusion ∘ whitePoint G.transpose)
        (φ ∘ fun i => cliffordInclusion (squareCentre n i (G.transpose.X i))) K := by
  obtain ⟨L', hL', hiso⟩ := exists_rolled_gridLink_isotopicB (Nat.pos_of_ne_zero hn) hK
  obtain ⟨ψ, hψ, h0, h1⟩ := hiso.exists_diffeomorph_family_sphere
  have hφ := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ h0 1
  exact ⟨ψ 1, hφ,
    (isComplexHeegaardDiagram_cliffordGrid G.transpose hn).map_diffeomorph (ψ 1) hφ,
    (isLinkDiagram_rolled hn ⟨hK.bijective,
      _root_.Grid.Diagram.isGridCurve_gridLink G start hK.bijective.1⟩ hL').map_homeomorph
        (ψ 1).toHomeomorph h1⟩

/-- **The diagram of a presented knot.** -/
theorem exists_knotDiagram_of_presents (hn : n ≠ 0) {G : Diagram n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hK : G.Presents K) :
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) φ ∧
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 n (φ '' cliffordLowerSide)
        (φ '' cliffordUpperSide) (fun i => φ ∘ lowerGridCircle n i)
        (fun i => φ ∘ upperGridCircle n i) (φ ∘ cliffordInclusion ∘ whitePoint G.transpose)
        (φ ∘ cliffordInclusion) ∧
      Manifold3.IsKnotDiagram 1 n (φ '' cliffordLowerSide) (φ '' cliffordUpperSide)
        (fun i => φ ∘ lowerGridCircle n i) (fun i => φ ∘ upperGridCircle n i)
        (φ ∘ cliffordInclusion ∘ whitePoint G.transpose)
        (φ ∘ fun i => cliffordInclusion (squareCentre n i (G.transpose.X i))) K := by
  obtain ⟨start, hstart⟩ := _root_.Grid.Diagram.presents_iff_exists_presentsAt.1 hK
  obtain ⟨φ, hφ, hc, hd⟩ := exists_linkDiagram_of_presentsAt hn hstart
  exact ⟨φ, hφ, hc, isKnotDiagram_of_isLinkDiagram hd⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid
