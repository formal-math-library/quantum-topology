/-
Placing an element of a Hecke algebra on a bundle of strands: notions of the proofs, official ones.
-/
import Canon.Lemmas.LMOV.Configuration.Flip.Crossing
import Canon.Published2.HeckeA.Parabolic

/-!
# Elements of Hecke algebras on a bundle of strands

A slot of the proofs places an element of the Hecke algebra on `l` strands on the strands after the
first `o` ones, among `N ≥ o + l` strands.  It is the official map between the Hecke algebras, the
only map of algebras that moves every generator up by `o`.

## Main results

* `Published2.Links.HeckeAlgebra.slotHom_eq_shift`: the two maps agree.
* `Published2.Links.HeckeAlgebra.eq_slotHom_iff`: they are determined by the generators.
-/

namespace Published2.Links.HeckeAlgebra

open LMOV.Configuration.Flip

variable {R : Type*} [CommRing R] (a b : R) {o l N : ℕ}

/-- **Slots of a Hecke algebra.**  For all parameters and all numbers of strands the map that the
proofs use to place an element on the strands after the first `o` ones is the official one. -/
theorem slotHom_eq_shift (h : o + l ≤ N) : slotHom a b h = HeckeA.shift a b h :=
  rfl

/-- The slot after the first `o` strands is the only map of algebras that sends the `i`-th generator
to the `(o + i)`-th one. -/
theorem eq_slotHom_iff (h : o + l ≤ N) (f : HeckeAlgebraB R a b l →ₐ[R] HeckeAlgebraB R a b N) :
    f = slotHom a b h ↔
      ∀ i : Fin (l - 1), f (HeckeAlgebraB.T a b i) =
        HeckeAlgebraB.T a b (⟨o + i, by omega⟩ : Fin (N - 1)) := by
  have key (i : Fin (l - 1)) : slotHom a b h (HeckeAlgebraB.T a b i) =
      HeckeAlgebraB.T a b (⟨o + i, by omega⟩ : Fin (N - 1)) := by
    rw [slotHom, AlgHom.comp_apply, HeckeAlgebraB.shift_T, HeckeAlgebraB.incl_T]
    rfl
  exact ⟨fun hf i => hf ▸ key i, fun hf =>
    HeckeAlgebraB.algHom_ext a b fun i => (hf i).trans (key i).symm⟩

end Published2.Links.HeckeAlgebra
