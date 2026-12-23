import Canon.Lemmas.Jacobi.StrandResolution.Closure
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Published2.StrandCabling
import Canon.Published3.Jacobi.CloseStrands

/-!
# Cabling and closing strands

The proofs cable series of Jacobi diagrams on vertical lines, `Jacobi.Strands.cable`, and close
lines to one circle, `Jacobi.StrandResolution.circleJoin`.  The first is the official cabling of
series of chord diagrams, carried over by the isomorphism of the two completed algebras; the second
is the official closure of strands when there is one circle.

## Main results

* `Published3.Links.StrandClosure.cable_completedDownEquiv`
* `Published3.Links.StrandClosure.circleJoin_eq_closeStrands`
-/

open Jacobi Jacobi.StrandResolution Jacobi.Strands

noncomputable section

namespace Published3.Links.StrandClosure

/-- **Cabling.**  The isomorphism from series of chord diagrams to series of Jacobi diagrams on
lines carries the official cabling to the cabling of the proofs. -/
theorem cable_completedDownEquiv {n n' : ℕ} (f : Fin n' → Option (Fin n))
    (x : StrandChord.CompletedChordAlgebra ℝ (Fin n)) :
    cable f (completedDownEquiv ℝ (Fin n) x) =
      completedDownEquiv ℝ (Fin n') (Published2.StrandCabling.cabling ℝ f x) :=
  (completedDownEquiv_pull f x).symm

/-- **Closure.**  The two closures of lines to one circle are the same map. -/
theorem circleJoin_eq_closeStrands (k : Type*) [CommRing k] {S : Type} [DecidableEq S] {l : List S}
    (hl : l.Nodup) (h : ∀ s, s ∈ l) (hc : IsCutting (fun _ : Unit => l) ∧ ∀ _ : Unit, l ≠ []) :
    circleJoin k hl h = closeStrands k (fun _ : Unit => l) hc :=
  rfl

end Published3.Links.StrandClosure
