/-
The cosets of vectors up to sign and the irreducible representation of dimension three.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.SymCoset

/-!
# Cosets of `SL(3, ℂ)` given by vectors up to sign

A coset of the upper unitriangular matrices in `SL(2, ℂ)` is given by the first column of its
matrices.  In the proofs a nonzero vector of `ℂ²` up to sign gives a coset in `SL(3, ℂ)`.  This is
the coset of the official irreducible representation `φ₃ : SL(2, ℂ) → SL(3, ℂ)` at any matrix with
the vector as first column.

## Main results

* `Published2.Links.Ptolemy.eq_symCoset_iff`
-/

open DecoratedSimplex FiniteTypeFoundations
open scoped MatrixGroups

namespace Published2.Links.Ptolemy

/-- **Cosets from vectors up to sign.**  The map of the proofs is the only one that takes the first
column of every matrix `g`, up to sign, to the coset of the matrix `φ₃(g)` of the official
irreducible representation. -/
theorem eq_symCoset_iff (f : SignedVec → Ptolemy.Coset 3) :
    f = symCoset ↔ ∀ (g : SL(2, ℂ)) (hg : (g 0 0, g 1 0) ≠ 0),
      f (.mk (g 0 0, g 1 0) hg) = Ptolemy.symPowerRep 3 g := by
  constructor
  · rintro rfl g hg
    exact symCoset_mk g hg
  · refine fun h => funext fun u => ?_
    obtain ⟨g, h0, h1⟩ := exists_firstColumn u.rep_ne_zero
    have hg : (g 0 0, g 1 0) ≠ 0 := by
      rw [h0, h1]
      exact u.rep_ne_zero
    have hu : u = .mk (g 0 0, g 1 0) hg := by
      conv_lhs => rw [← u.mk_rep]
      simp only [h0, h1]
    rw [hu, h, symCoset_mk]

end Published2.Links.Ptolemy
