import Canon.Lemmas.Skein.TorusPresentationSpan
import Canon.Published.Skein.TorusRelations

/-!
# The relations of the skein algebra of the torus

The four relations of Bullock and Przytycki between three elements of an algebra are written as
equations in `Skein.TorusProductToSum.TorusRelations` and as elements that they set to zero in
`Published.Skein.torusRelators`.

## Main results

* `Published.Links.TorusCommutators.torusRelations_iff`: the equations hold exactly when all these
  elements are zero.
-/

open Skein.TorusProductToSum

namespace Published.Links.TorusCommutators

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B]

/-- The relations `Skein.TorusProductToSum.TorusRelations` hold between three elements of an algebra
exactly when all the elements `Published.Skein.torusRelators` that they give are zero. -/
theorem torusRelations_iff (z : Rˣ) (x y w : B) :
    TorusRelations z x y w ↔ ∀ r ∈ Published.Skein.torusRelators z ![x, y, w], r = 0 := by
  have h : TorusRelations z x y w ↔ _ ∧ _ ∧ _ ∧ _ :=
    ⟨fun h => ⟨h.long, h.comm₀, h.comm₁, h.comm₂⟩, fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩⟩
  rw [h, Published.Skein.torusRelators, Set.forall_mem_insert, Skein.cyclicCommutatorRelators,
    Set.forall_mem_range, Published.Skein.cubicRelator]
  simp [Fin.forall_fin_succ, sub_eq_zero, zp, mul_add]

end Published.Links.TorusCommutators
