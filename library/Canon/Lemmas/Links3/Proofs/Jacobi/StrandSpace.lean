import Canon.Lemmas.Jacobi.Strands.StrandSplit

/-!
# The space of Jacobi diagrams on strands

The proofs about series of diagrams on strands write `Jacobi.Strands.StrandSpace k S` for the space
of Jacobi diagrams whose skeleton is a set `S` of intervals. It is the official space
`Jacobi.TangleSpace`, with every site of the kind `interval`.
-/

namespace Published3.Links

open Jacobi

/-- **Diagrams on strands.** The space of diagrams on the strands `S` is the official space of
diagrams for the sites `S`, all of them intervals. -/
theorem strandSpace_eq_tangleSpace (k : Type*) [CommRing k] (S : Type) :
    Strands.StrandSpace k S = TangleSpace k (fun _ : S => SiteKind.interval) :=
  rfl

end Published3.Links
