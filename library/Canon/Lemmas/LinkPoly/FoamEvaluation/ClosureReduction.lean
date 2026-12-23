/-
The comparison of foam homology with Khovanov–Rozansky homology reduces to closed braids.
-/
import Canon.KhovanovRozansky.LinkHomology
import Canon.LinkPoly.FoamEvaluation.Homology
import Canon.Lemmas.Braid.ClosureDiagram.OfLink
import Canon.Lemmas.KhovanovRozansky.LinkHomologyMoves
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidDrawingCode
import Canon.Lemmas.Reidemeister.Assembly
import Canon.Lemmas.Tangle.LinkCodeMoves

/-!
# Reduction to closed braids

If the foam homology at `x₁ = … = x_N = 0` depends only on the link, then it is the
Khovanov–Rozansky homology of every diagram as soon as it is that of the closure diagram for the
drawn closure of every braid word: a link has a closed braid among its diagrams, by Alexander's
theorem, and the homology of Khovanov and Rozansky does not change along code moves.

## Main results

* `KhovanovRozansky.nonempty_linkHomology_linearEquiv_of_isDiagramOf`: diagrams of one link have
  isomorphic Khovanov–Rozansky homology, for every `n`.
* `GlFoam.exists_closure_isDiagramOf`: every link, the empty one included, has a closure diagram.
* `GlFoam.nonempty_specialHomology_equiv_linkHomology_of_closures`: the reduction.
-/

open scoped Manifold ContDiff

namespace KhovanovRozansky

/-- Two diagrams of one oriented link have isomorphic homology of Khovanov and Rozansky, for
every `n`. -/
theorem nonempty_linkHomology_linearEquiv_of_isDiagramOf (n : ℕ) {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} (h : D.IsDiagramOf o L)
    (h' : D'.IsDiagramOf o' L) (i j : ℤ) :
    Nonempty (linkHomology n D o i j ≃ₗ[ℚ] linkHomology n D' o' i j) :=
  nonempty_linkHomology_linearEquiv_of_eqvGen n o o'
    ((h.planarChain h').eqvGen_isCodeMove (linkOrientation D o).toRaw
      (linkOrientation D' o').toRaw (fun _ => rfl) (fun _ => rfl)) i j

end KhovanovRozansky

namespace GlFoam

/-- Every oriented link of `ℝ³`, the link without components included, has the closure diagram
of a braid word among its diagrams. -/
theorem exists_closure_isDiagramOf {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (m : ℕ) (w : List (Fin (m - 1) × Bool)),
      (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L := by
  cases n with
  | zero =>
    exact ⟨0, [], Braid.IsClosedBraid.isDiagramOf
      ⟨id, fun k => k.elim0, fun c => c.elim0⟩⟩
  | succ n =>
    obtain ⟨m, w, h⟩ := Braid.exists_closureDiagram_isDiagramOf (Nat.succ_pos n) L
    exact ⟨m + 1, w, h⟩

/-- **Reduction to closed braids.**  If two uncoloured drawn diagrams of one link have isomorphic
foam homology at `x₁ = … = x_N = 0`, and the drawn closure of every braid word has the
Khovanov–Rozansky homology of the closure diagram with the degrees multiplied by `a` and `b`,
then so does every drawn diagram of a link. -/
theorem nonempty_specialHomology_equiv_linkHomology_of_closures (N : ℕ) (a b : ℤˣ)
    (hinv : ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      P.IsDiagramOf o L → P'.IsDiagramOf o' L → ∀ i j : ℤ,
        Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ] D'.specialHomology N ℤ ℚ i j))
    (hclosure : ∀ (m : ℕ) (w : List (Fin (m - 1) × Bool)) (i j : ℤ),
      Nonempty ((BraidDrawing.diagram w).specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
        KhovanovRozansky.linkHomology N (Braid.closureDiagram w) (Braid.closureOrientation w)
          (a * i) (b * j)))
    {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram) (hP : P.IsDiagramOf o L)
    (hD : ∀ e, D.colour e = 1) (hc : D.IsCodedBy P o) (i j : ℤ) :
    Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ]
      KhovanovRozansky.linkHomology N P o (a * i) (b * j)) := by
  obtain ⟨m, w, hw⟩ := exists_closure_isDiagramOf L
  obtain ⟨e₁⟩ := hinv L D (BraidDrawing.diagram w) P (Braid.closureDiagram w) o
    (Braid.closureOrientation w) hD (BraidDrawing.colour_diagram w) hc
    (BraidDrawing.diagram_isCodedBy w) hP hw i j
  obtain ⟨e₂⟩ := hclosure m w i j
  obtain ⟨e₃⟩ := KhovanovRozansky.nonempty_linkHomology_linearEquiv_of_isDiagramOf N hw hP
    (a * i) (b * j)
  exact ⟨(e₁.trans e₂).trans e₃⟩

end GlFoam
