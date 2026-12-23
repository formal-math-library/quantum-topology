import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Morphisms
import Canon.Published2.OperadicNerve.Inert

/-!
# Inert maps between numbers of half planes

A morphism between families of half planes has an index, which gives each source a target or none.
The proofs call it inert if every target has exactly one source. As a map of pointed finite sets,
with the missing target as the base point, it is then inert in the official sense.
-/

namespace Published2.Links.FactorizationHomology

open InfinityCat

/-- **Inert maps.** A map that gives each of `m` half planes one of `n` half planes or none is
inert, as the proofs understand it, exactly if it is officially inert as a map of pointed finite
sets. -/
theorem isInert_halfPlane_iff {m n : ℕ} (p : Fin m → Option (Fin n)) :
    _root_.FactorizationHomology.Bridge.HalfPlane.Mor.IsInert p ↔
      OperadicNerve.IsInert (m := FinPtd.of m) (n := FinPtd.of n) p :=
  Iff.rfl

end Published2.Links.FactorizationHomology
