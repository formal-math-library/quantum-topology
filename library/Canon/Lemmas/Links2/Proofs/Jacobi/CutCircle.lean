import Canon.Aarhus.Proofs.ClosingPairsParallel
import Canon.Lemmas.Links3.Proofs.Jacobi.CircleCut

/-!
# Cutting the circle of a chord diagram

The proofs on the Århus integral cut the circle of a chord diagram by a connected sum with the line
that carries no diagram (`Aarhus.openLine`).  This is the official way of cutting the circle of a
Jacobi diagram, `Published2.JacobiDiagram.openCircle`, for the Jacobi diagrams that are chord
diagrams.

## Main results

* `Published2.Links.Jacobi.connSum_empty_line`: the connected sum with the empty line.
* `Published2.Links.Jacobi.openCircle_eq_openLine`: the cut chord diagrams.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi TangleDiagram TangleSpace

/-- The connected sum of a diagram on a circle with the line that carries no diagram is the diagram
on the line that one gets by cutting the circle. -/
theorem connSum_empty_line (k : Type*) [CommRing k] [Invertible (2 : k)] (x : ClosedSpace k) :
    connSum k (fun _ : Unit => SiteKind.interval) () (Or.inl rfl) x (of k _ (empty Unit)) =
      lineCut k x := by
  refine lineClosure_injective k (Eq.trans ?_ (lineClosure_lineCut k x).symm)
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [connSum_of_of, lineClosure_of, ← connSum_of_of k (fun _ : Unit => SiteKind.circle) ()
      (Or.inr rfl), connSum_empty_right]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- **Cutting the circle of a chord diagram** in the proofs on the Århus integral is the official
cut of the Jacobi diagram with the same chords. -/
theorem openCircle_eq_openLine (x : ChordDiagram.Space ℂ 1) :
    JacobiDiagram.openCircle ℂ (fun _ : Unit => SiteKind.circle) () rfl (fun _ h => absurd rfl h)
      (ofChordSpace ℂ x) = Aarhus.openLine x :=
  (Published3.Links.openCircle_eq_lineCut ℂ (ofChordSpace ℂ x)).trans
    (connSum_empty_line ℂ (ofChordSpace ℂ x)).symm

end Published2.Links.Jacobi

end
