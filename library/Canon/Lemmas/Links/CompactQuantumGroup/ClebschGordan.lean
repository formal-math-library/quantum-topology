import Canon.Lemmas.Links.CompactQuantumGroup.CorepRepresentatives
import Canon.Lemmas.Links.CompactQuantumGroup.Summand
import Canon.Published.CompactQuantumGroup.ClebschGordan

/-!
# Labellings with the fusion rules of `SU(2)` begin with the trivial corepresentation
-/

open CategoryTheory

universe u

namespace Published.CompactQuantumGroup

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n} {u : ℕ → UnitaryCorep G}

/-- If the irreducible corepresentations are labelled by the natural numbers with the fusion rules
of `SU(2)`, then the first one is trivial. -/
theorem IsClebschGordanSequence.nonempty_iso_trivial (h : IsClebschGordanSequence u) :
    Nonempty (u 0 ≅ UnitaryCorep.trivial G) := by
  refine nonempty_iso_trivial_of_exists_hom h.isRepresentativeSystem fun k => ?_
  obtain ⟨e⟩ := h.nonempty_iso_directSum (k + 1) 1
  let g := inclusion (fun i : Fin (min (k + 1) 1 + 1) => u (k + 1 + 1 - 2 * (i : ℕ)))
    ⟨0, Nat.succ_pos _⟩
  refine ⟨g ≫ e.inv, fun h0 => ?_⟩
  have hg : g = 0 := by
    rw [← Category.comp_id g, ← e.inv_hom_id, ← Category.assoc, h0, Limits.zero_comp]
  exact ne_zero_of_isometry ((isRepresentativeSystem_mat_iff.1 h.isRepresentativeSystem).1 (k + 2)).1
    (inclusion_dagger _ _) hg

end Published.CompactQuantumGroup
