/-
The colours of a comb that meet at every vertex.
-/
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalCombs
import Canon.Published2.TrivalentColouring

/-!
# The colours of a comb

The proofs about skein modules of handlebodies follow the colours of a comb along its spine, at a
point of a lattice.  They ask that the colours meet at every vertex (`Canon.IsCombPath`).  This says
that the colours of the spine and of the teeth are an official admissible colouring of the comb.
-/

namespace Published2.Links.StrandShift

open Canon.StrandShift

/-- **The colours of a comb meet at every vertex exactly when they are an admissible colouring of
the comb** with `2 g` teeth, for every point `σ` of the lattice and every `l`. -/
theorem isCombPath_iff {g j : ℕ} (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) :
    Canon.IsCombPath σ l ↔
      Sum.elim (fun t : Fin (2 * g + 1) => Canon.combColour σ l t)
        (fun t : Fin (2 * g) => Canon.bundleSize (petalColours σ) t) ∈
          TrivalentColouring.combColourings (2 * g) := by
  refine Iff.trans ?_ (Fin.forall_iff (p := fun v : Fin (2 * g) => _)).symm
  refine forall₂_congr fun t ht => ?_
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  simp [Canon.IsVertex, Nat.even_iff]
  omega

end Published2.Links.StrandShift
