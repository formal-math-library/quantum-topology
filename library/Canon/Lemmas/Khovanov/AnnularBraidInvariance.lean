/-
The top annular degree of links isotopic to closed braids in the thickened annulus.
-/
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.Khovanov.AnnularBraidDiagram
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.AnnularInvariance

/-!
# Links annularly isotopic to closed braids

The part of one annular degree of sutured annular Khovanov homology is the same for all diagrams
of annularly isotopic links.  So a link that is annularly isotopic to one whose projection is,
with some components reversed, a closed `n`-braid diagram about the puncture has homology of rank
one in annular degree `n`, whichever diagram is used.

## Main results

* `KhovanovB.nonempty_skhWeightPiece_linearEquiv_of_annularIsotopic`: invariance of one weight.
* `KhovanovB.finrank_skhWeightPiece_eq_one_of_closedBraidProjection`: rank one over a field for
  the links that are annularly isotopic to closed braids.
-/

open scoped Manifold

namespace KhovanovB

open Diagram

/-- **The part of one annular degree depends only on the annular isotopy class of the link.** -/
theorem nonempty_skhWeightPiece_linearEquiv_of_annularIsotopic {R : Type*} [CommRing R] {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.AnnularIsotopic L')
    {A A' : AnnularPD} {o : A.toPD.Orientation} {o' : A'.toPD.Orientation}
    (hA : A.IsDiagramOf o L) (hA' : A'.IsDiagramOf o' L') (k : ℤ) :
    Nonempty (skhWeightPiece R A k ≃ₗ[R] skhWeightPiece R A' k) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_skhPiece_of_planarEquiv (isAnnularWeight_arcSign A)
    (isAnnularWeight_arcSign A') o o' (planarEquiv_of_annularIsotopic (R := R) hL hA hA')
  exact ⟨e.ofSubmodules _ _ (map_skhWeightPiece_of_map_skhPiece e he k)⟩

/-- A link with such a projection has, for each of its diagrams, homology free of rank one in
annular degree `n`. -/
theorem nonempty_linearEquiv_skhWeightPiece_of_closedBraidProjection (R : Type*) [CommRing R]
    {m n : ℕ} {L K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hLK : L.AnnularIsotopic K)
    {P : PlaneDiagram m} (hP : P.IsProjectionOf K) {ε : Fin m → Bool}
    (hD : (P.reorient ε).IsClosedBraidDiagram 0 n) {A : AnnularPD} {o : A.toPD.Orientation}
    (hA : A.IsDiagramOf o L) : Nonempty (R ≃ₗ[R] skhWeightPiece R A n) := by
  have hX : ∀ i t, P i t ≠ 0 := by
    intro i t h0
    obtain ⟨ρ, θ, -, -, hpol⟩ := hD.1 i
    obtain ⟨hρ, he⟩ := hpol (PlaneDiagram.flipParam (ε i) t)
    rw [PlaneDiagram.reorient_apply, PlaneDiagram.flipParam_flipParam, h0] at he
    have := norm_polarPoint_sub 0 hρ.le (θ (PlaneDiagram.flipParam (ε i) t))
    rw [← he, sub_zero, norm_zero] at this
    exact hρ.ne this
  obtain ⟨A₁, o₁, hA₁⟩ := AnnularPD.exists_presents P hX
  obtain ⟨g⟩ := nonempty_skhWeightPiece_linearEquiv_of_isClosedBraidDiagram hA₁ hD R
  have hKK : K.AnnularIsotopic K := hLK.symm.trans hLK
  obtain ⟨e⟩ := nonempty_skhWeightPiece_linearEquiv_of_annularIsotopic (R := R) hLK hA
    (L' := K) ⟨K, P, hKK, hP, hA₁⟩ (n : ℤ)
  exact ⟨g.trans e.symm⟩

/-- Over a field the homology in annular degree `n` of such a link has dimension one. -/
theorem finrank_skhWeightPiece_eq_one_of_closedBraidProjection (R : Type*) [Field R]
    {m n : ℕ} {L K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hLK : L.AnnularIsotopic K)
    {P : PlaneDiagram m} (hP : P.IsProjectionOf K) {ε : Fin m → Bool}
    (hD : (P.reorient ε).IsClosedBraidDiagram 0 n) {A : AnnularPD} {o : A.toPD.Orientation}
    (hA : A.IsDiagramOf o L) : Module.finrank R (skhWeightPiece R A n) = 1 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_skhWeightPiece_of_closedBraidProjection R hLK hP hD hA
  rw [← e.finrank_eq, Module.finrank_self]

end KhovanovB
