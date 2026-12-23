/-
The hat homology of nice diagrams is the hat Floer homology of holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.LSP.Proofs.HatRank

/-!
# Polygons and holomorphic discs

`HeegaardFloer.IsHatHomology` counts empty embedded bigons and squares in a nice admissible
diagram.  `HeegaardFloer.hatFloerHomology` counts holomorphic discs in the symmetric product of the
Heegaard surface, for a generic path of nearly symmetric almost complex structures, and needs no
nice diagram.  On a nice diagram the two complexes have the same homology (Sarkar and Wang), and the
second does not depend on the diagram, so the two definitions give the same vector spaces for
every closed oriented three-manifold.

## Main results

* `FurtherTheorems.HatHomology.holdsForGenericPath_hatHomology`: on one nice admissible diagram.
* `FurtherTheorems.HatHomology.isHatHomology_tfae`: for a three-manifold, with all its admissible
  diagrams, or with one.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.HatHomology

/-- **Polygons count holomorphic discs on a nice diagram** (Sarkar and Wang): the homology of the
complex of bigons and squares of a nice admissible diagram is, for a generic path of almost complex
structures, the hat Floer homology of the diagram. -/
theorem holdsForGenericPath_hatHomology {D : PointedDiagram} (A : AnalyticData D) {m : ℕ}
    {w : D.Surface} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin D.d}
    {P : Finset (Fin m × ZMod 4)} (hw : ∀ i, D.w i = w)
    (hcode : IsCellCode (univ : Set D.Surface) (uncurry D.lower) (uncurry D.upper) w edge circ P)
    (hnice : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P) :
    A.HoldsForGenericPath fun J => Nonempty (hatHomology edge circ P ≃ₗ[ZMod 2]
      hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) := by
  have hD := CodeCells.isNiceDiagram_of_isCellCode hcode hw hnice
  exact (BDC.countsPolygons_of_nice D A hD).imp fun G ⟨hG, hd, h⟩ => ⟨hG, hd, fun J hJ =>
    CodeCells.nonempty_equiv_hatFloerHomology hcode hw hnice hadm (h J hJ)
      (CodeCells.realisesIndexOne hD) (CodeCells.indexOneDomainsArePolygons hD)⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A vector space that computes the hat Floer homology of every admissible diagram of a manifold
is isomorphic to every hat homology of its nice diagrams. -/
theorem nonempty_linearEquiv {o : Manifold.Orientation (𝓡 3) M} (hV : IsHatHomology M V)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] (hW : ∀ g, INV.IsHomologyOfDiagrams o g 1 W) :
    Nonempty (V ≃ₗ[ZMod 2] W) :=
  BDC.nonempty_linearEquiv_of_isHomologyOfDiagrams BDC.moveInputs BDC.countsPolygons_of_nice
    (fun _ => CodeCells.indexOneDomainsArePolygons) o hV hW

/-- **Polygons and holomorphic discs give the same hat homology.**  For a space homeomorphic to a
closed connected oriented smooth three-manifold, a vector space over the field with two elements is
the homology of the bigons and squares of a nice admissible diagram exactly when it is the
homology of the holomorphic discs of every admissible diagram with one basepoint, for all data and
a generic path of almost complex structures.  One such diagram with one choice of data is enough. -/
theorem isHatHomology_tfae (o : Manifold.Orientation (𝓡 3) M) (e : Y ≃ₜ M) :
    List.TFAE [IsHatHomology Y V,
      ∀ D : PointedDiagram, D.k = 1 → D.IsDiagramOf o → D.IsAdmissible → ∀ A : AnalyticData D,
        A.HoldsForGenericPath fun J =>
          Nonempty (V ≃ₗ[ZMod 2] hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J),
      ∃ D : PointedDiagram, D.k = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧ ∃ A : AnalyticData D,
        A.HoldsForGenericPath fun J =>
          Nonempty (V ≃ₗ[ZMod 2] hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J)] := by
  obtain ⟨W, _, _, hW⟩ := INV.exists_isHomologyOfDiagrams (o := o) BDC.moveInputs
    (moves_connect_pointed_diagrams_proved o).2.2
  tfae_have 1 → 2 := fun h D hk hD hA A => by
    obtain ⟨f⟩ := nonempty_linearEquiv (BDC.isHatHomology_of_homeomorph e h) hW
    exact (hW _ D rfl hk hD hA A).imp fun G ⟨hG, hd, hJ⟩ =>
      ⟨hG, hd, fun J h => ⟨f.trans (hJ J h).some.symm⟩⟩
  tfae_have 2 → 3 := fun h => by
    obtain ⟨D, hk, hA, hD, ⟨A⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
    exact ⟨D, hk, hD, hA, A, h D hk hD hA A⟩
  tfae_have 3 → 1 := fun ⟨D, hk, hD, hA, A, h⟩ => by
    obtain ⟨J, ⟨f⟩, ⟨g⟩⟩ := INV.exists_and A.toNearlySymmetricData h (hW _ D rfl hk hD hA A)
    obtain ⟨V₀, _, _, h₀⟩ := exists_isHatHomology_of_smooth o
    obtain ⟨k⟩ := nonempty_linearEquiv h₀ hW
    obtain ⟨g', H₁, H₂, a, b, w, m, edge, circ, P, hd, hc, hn, ha, ⟨l⟩⟩ :=
      BDC.isHatHomology_of_homeomorph e.symm h₀
    exact ⟨g', H₁, H₂, a, b, w, m, edge, circ, P, hd, hc, hn, ha,
      ⟨((f.trans g).trans k.symm).trans l⟩⟩
  tfae_finish

end FurtherTheorems.HatHomology

end
