/-
The parity of the exponent sum of the braid word of a grid diagram.
-/
import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Perm.CycleSign

/-!
# The parity of the exponent sum of the braid of a grid diagram

The link of a planar grid diagram `G` is the closed braid of the braid word of `G`
(`Grid.Diagram.exists_isClosedBraid_isotopic`), a word of exponent sum `e` on `m` strands.  The
permutation of the strands of this word has one cycle for each of the `l` components of the
link, so its sign is `(-1) ^ (m + l)`; it is also `(-1) ^ e`.

* `Grid.Diagram.even_braidStrands_sub_exponentSum_sub`: `m - 1 - e` and `l - 1` have the same
  parity.
-/

open scoped Manifold

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The number of strands minus one of the braid of a grid diagram, minus its exponent sum, has
the parity of the number of components of the link minus one: the permutation of the strands
of the closed braid has one cycle for each component, and its sign is the parity of the length
of the word. -/
theorem even_braidStrands_sub_exponentSum_sub (G : Diagram n) {l : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (start : Fin l → Fin n)
    (hL : G.IsGridLink L start) (hm : 0 < G.braidStrands) :
    Even (((G.braidStrands - 1 : ℕ) : ℤ) -
      Multiplicative.toAdd (Braid.BraidGroup.exponentSum G.braidStrands
        (Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord))) - ((l : ℤ) - 1)) := by
  obtain ⟨C, ⟨f, hf, -⟩, -⟩ := G.exists_isClosedBraid_isotopic L start hL
  have h1 := Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle _ f hf
  rw [ColoredJones.sign_strandPerm] at h1
  have h2 : Even (G.braidWord.length + (G.braidStrands + l)) := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have h3 : ((-1 : ℤˣ) ^ G.braidWord.length) * (-1) ^ (G.braidStrands + l) = -1 := by
      rw [← pow_add]
      exact hodd.neg_one_pow
    rw [h1, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩] at h3
    exact absurd h3 (by decide)
  have h4 := ColoredJones.even_length_sub_wordExponent G.braidWord
  have h5 : Even ((G.braidWord.length : ℤ) + ((G.braidStrands : ℤ) + l)) := by
    exact_mod_cast (Int.even_coe_nat _).mpr h2
  have h6 : (((G.braidStrands - 1 : ℕ) : ℤ)) = (G.braidStrands : ℤ) - 1 := by omega
  rw [h6, Burau.toAdd_exponentSum_mk_eq_wordExponent]
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h5
  exact ⟨b + a - G.braidWord.length - l, by omega⟩

end Diagram

end Grid
