/-
The identity of an identity web has no annihilator among the scalars.
-/
import Canon.Lemmas.FurtherTheory.Foam.IdentityEnd
import Canon.Lemmas.FoamCategories.SymModel.CyclicColouring
import Canon.Lemmas.FoamCategories.SymModel.Sound

/-!
# Uniqueness of the scalar of a closed foam

With `FurtherTheory.exists_closed_scalar_of_degree_le_zero` this makes the endomorphisms of degree
zero of an identity web one-dimensional.

* `FurtherTheory.foam_identity_unique`: a multiple of the identity that is zero has scalar zero.
-/

universe u

open PresentedBicategory

noncomputable section

namespace FurtherTheory

open FoamCat

/-- A multiple of the identity of an identity web that is zero modulo the relations has the scalar
zero: the colouring model does not kill the identity. -/
theorem foam_identity_unique {k : Type u} [Field k] [CharZero k] {n : ℕ} {s : List ℕ}
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) {c : k} (h : FoamEq k n (some s) [] [] (c • 1) 0) : c = 0 := by
  by_contra hne
  have hl : ∀ a ∈ s, a ≤ n := fun a ha => (hs a ha).2
  obtain ⟨-, t, ht⟩ := SymModel.exists_isPath_cyclic (w := []) (l' := s) hl rfl
  refine SymModel.notMem_ideal_foamRel (x := fun i : Fin n => ((i : ℕ) : k))
    (fun i j e => Fin.ext (Nat.cast_injective e))
    ⟨s, rfl, SymModel.colours_cyclicColouring hl⟩ ht ?_ (by simpa [FoamEq] using h)
  simpa using hne

end FurtherTheory
