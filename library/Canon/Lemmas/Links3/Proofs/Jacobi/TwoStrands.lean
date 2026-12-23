import Canon.Lemmas.Jacobi.TwoLeggedPart.TwoStrands
import Canon.Published3.Jacobi.SymmetrizationEquiv

/-!
# Symmetrization onto two strands

The isomorphism from open diagrams with two colours onto diagrams on two strands is the official
symmetrization isomorphism along both colours.
-/

open Jacobi

namespace Published3.Links.TwoStrands

/-- The isomorphism from diagrams with free legs of two colours onto diagrams on two strands is the
official symmetrization isomorphism. -/
theorem chi_eq_symmetrizationEquiv (k : Type*) [Field k] [CharZero k] :
    TwoStrands.chi k =
      symmetrizationEquiv k (List.finRange 2) TwoStrands.free TwoStrands.lines
        (List.nodup_finRange 2) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht) fun _ h => nomatch h :=
  LinearEquiv.ext fun _ => rfl

end Published3.Links.TwoStrands
