import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Canon.Published3.Jacobi.StrandCoproduct

/-!
# Splitting diagrams on strands

The map that splits the components of a diagram on strands in two is the coproduct of Jacobi
diagrams, and as a homomorphism of algebras that of the algebra of diagrams on strands.
-/

namespace Published3.Links

open Jacobi

variable (k : Type*) [CommRing k] (S : Type)

/-- Splitting is the coproduct of the diagrams on a skeleton of strands. -/
theorem splitTensor_eq_tangleCoproduct : Strands.splitTensor k S =
    tangleCoproduct k (fun _ : S => SiteKind.interval) fun _ => by decide := rfl

/-- Splitting as a homomorphism of algebras is the coproduct of the algebra of diagrams. -/
theorem splitHom_eq_strandCoproduct : Strands.splitHom k S = strandCoproduct k S := rfl

end Published3.Links
