import Canon.HigherCat.InftyNCat
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# Levelwise weak equivalences of complete spaces

The levelwise weak homotopy equivalences of complete n-fold Segal spaces that the proofs transport
structure along are the official ones.

## Main results

* `Published2.Links.HigherCat.isCompleteEquivalence_iff`
* `Published2.Links.HigherCat.isCompleteEquivalence_hom_iff`
-/

open CategoryTheory HigherCat

namespace Published2.Links.HigherCat

universe u

variable {n : ℕ}

/-- A map of n-uple simplicial spaces is an equivalence of complete spaces in the sense of the
proofs exactly when its source and target are (∞,n)-categories and, as a strict functor between
these, it is one of the official levelwise weak equivalences. -/
theorem isCompleteEquivalence_iff {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y) :
    BraidedDualizability.Transport.IsCompleteEquivalence f ↔
      ∃ (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y),
        levelwiseWeakEquivalences n (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) ⟨f⟩ :=
  ⟨fun h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩, fun ⟨hX, hY, h⟩ => ⟨hX, hY, fun M => h M.unop⟩⟩

/-- On strict functors of (∞,n)-categories the two notions are the same. -/
theorem isCompleteEquivalence_hom_iff {E F : InftyNCat.{u} n} (f : E ⟶ F) :
    BraidedDualizability.Transport.IsCompleteEquivalence f.hom ↔ levelwiseWeakEquivalences n f :=
  ⟨fun h _ => h.2.2 _, fun h => ⟨E.property, F.property, fun M => h M.unop⟩⟩

end Published2.Links.HigherCat
