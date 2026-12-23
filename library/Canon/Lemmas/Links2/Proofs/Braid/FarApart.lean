import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position

/-!
# Artin generators that are far apart

Two Artin generators of a braid group are far apart exactly when the entry of the Coxeter matrix of
type `A` at their indices is `2`.

## Main results

* `Published2.Links.Braid.farApart_iff_coxeterMatrix`
-/

namespace Published2.Links.Braid

/-- **The two ways of saying that generators are far apart agree.** For every number `m` of strands,
generators with the indices `i` and `j` are far apart in the sense of `TuraevBraid.FarApart` exactly
when the entry of the Coxeter matrix `CoxeterMatrix.A (m - 1)` at `i` and `j` is `2`. -/
theorem farApart_iff_coxeterMatrix {m : ℕ} (i j : Fin (m - 1)) :
    TuraevBraid.FarApart i j ↔ CoxeterMatrix.A (m - 1) i j = 2 := by
  change _ ↔ (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
  simp only [TuraevBraid.FarApart, Fin.ext_iff]
  split_ifs <;> omega

end Published2.Links.Braid
