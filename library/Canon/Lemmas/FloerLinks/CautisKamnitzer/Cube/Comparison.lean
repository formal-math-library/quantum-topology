/-
The comparison with Khovanov homology from the exchanges of dots.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.Dots.HasModels
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.CubeComplex
import Canon.Lemmas.FloerLinks.CautisKamnitzer.CrossingExchangesOfLifts
import Canon.Lemmas.FloerLinks.CautisKamnitzer.DotExchanges

/-!
# The comparison with Khovanov homology from exchanges of dots

The layers have models and cubes, so the cohomology of the kernel of a link is its Khovanov
homology, regraded, once the kernels with lifts exchange the dots.

## Main results

* `FloerLinks.LayerCube.exists_regrading_and_invariance_of_lifts`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Diagram

open scoped Manifold

open CautisKamnitzer

namespace FloerLinks.LayerCube

/-- **The whole comparison from the exchange of dots across kernels with lifts.** -/
theorem exists_regrading_and_invariance_of_lifts
    (hlift : ∀ (N : ℕ) {n m : ℕ} (hn : n < N) (hm : m < N) {c : Fin n → ℂ} {c' : Fin m → ℂ}
      {P : (chartPair hn hm 2 ![2, 0]).Modules}
      {Pt : (deformedPair hn hm c c' 2 ![2, 0]).Modules}
      {p : Pt ⟶ (deformedProductImage hn hm c c' 2 ![2, 0]).directImage.obj P},
      IsKernelLift hn hm c c' 2 ![2, 0] p →
        ∀ {A : DerivedCategory (chartDiagram hn.le 2 ![2, 0]).Modules}, isBoundedCoherent _ A →
          ExchangesDots ![2, 0] hn hm ((DerivedCategory.singleFunctor _ 0).obj P) c c' A) :
    (∃ φ : (ℤ × ℤ) ≃ₗ[ℤ] ℤ × ℤ,
      ∀ (n : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∃ D : TangleDiagram [] [], D.IsDiagramOf L) ∧
        ∀ (D : TangleDiagram [] []) (P : Diagram.PD) (o : P.Orientation),
          D.IsDiagramOf L → P.IsDiagramOf o L → ∀ (N : ℕ), D.width ≤ N → ∀ i j : ℤ,
            Nonempty (bigradedCohomology ![2, 0]
              (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
                KhovanovB.homology ℂ P o (φ (i, j)).1 (φ (i, j)).2)) ∧
    ∀ (n : ℕ) (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : TangleDiagram [] []), L.Equivalent L' → D.IsDiagramOf L → D'.IsDiagramOf L' →
        ∀ (N N' : ℕ), D.width ≤ N → D'.width ≤ N' →
          ∀ i j : ℤ, Nonempty (bigradedCohomology ![2, 0]
            (tangleKernel ![2, 0] D N (Nat.zero_le N) (Nat.zero_le N)) i j ≃ₗ[ℂ]
              bigradedCohomology ![2, 0]
                (tangleKernel ![2, 0] D' N' (Nat.zero_le N') (Nat.zero_le N')) i j) :=
  exists_regrading_and_invariance_of_layers (fun N => hasDotExchanges_of_lifts (hlift N))
    (fun N hN => layerFunctors_hasModels hN (hasDotExchanges_of_lifts (hlift N))
      (hasCrossingExchanges_of_lifts (hlift N)))
    fun D N hN hD q => hasLayerCube hN D hD q (hasDotExchanges_of_lifts (hlift N))
      (hasCrossingExchanges_of_lifts (hlift N))

end FloerLinks.LayerCube

end
