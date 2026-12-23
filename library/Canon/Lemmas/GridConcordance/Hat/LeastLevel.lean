/-
The invariant τ of a grid diagram read from a filtered complex homotopy equivalent to Ĉ(G).
-/
import Canon.Grid.HatTau
import Canon.Lemmas.Grid.HatTauColumn
import Canon.Lemmas.GridConcordance.Algebra.LeastLevel

/-!
# The least level of a model of `Ĉ(G)`

Let `G` be a grid diagram of a knot and `i` a column.  A filtered module over the field with two
elements that is filtered homotopy equivalent to `Ĉ(G)`, taken with the variable of the column
`i`, has the invariant `τ` of `G` as least level with a class that is not zero in homology.

## Main results

* `GridConcordance.isHatTau_iff_atColumn`: for a knot any column computes `τ`.
* `GridConcordance.isHatTau_iff_of_filteredHomotopyEquiv`: any model computes `τ`.
-/

open Grid FilteredComplex

namespace GridConcordance

variable {n : ℕ} {G : Diagram n}

/-- For a knot the invariant `τ` of the diagram may be read with the variable of any column. -/
theorem isHatTau_iff_atColumn (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n) (t : ℤ) :
    G.IsHatTau t ↔ Diagram.IsHatTau.atColumn G i t := by
  have hpos : 0 < n := i.pos
  have h : Diagram.IsHatTau.atColumn G ⟨0, hpos⟩ t ↔ Diagram.IsHatTau.atColumn G i t := by
    have key : ∀ j : Fin n, Diagram.IsHatTau.atColumn G j t ↔
        G.HasHatCycle j t ∧ ¬ G.HasHatCycle j (t - 1) := fun j =>
      G.isLeast_inducedFiltration_mapQ_iff (i := j) (fun _ => Iff.rfl) _ t
    rw [key, key, G.hasHatCycle_iff_of_forall_comp_eq hG ⟨0, hpos⟩ i t,
      G.hasHatCycle_iff_of_forall_comp_eq hG ⟨0, hpos⟩ i (t - 1)]
  exact ⟨fun ⟨_, h'⟩ => h.1 h', fun h' => ⟨hpos, h.2 h'⟩⟩

/-- **A model computes `τ`.**  The invariant `τ` of a diagram of a knot is the least level with a
non-zero class of any filtered module over the field with two elements that is filtered homotopy
equivalent to `Ĉ(G)`. -/
theorem isHatTau_iff_of_filteredHomotopyEquiv (hG : ∀ j j', G.comp j = G.comp j') (i : Fin n)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {δ : V →ₗ[ZMod 2] V}
    {F : ℤ → Submodule (ZMod 2) V}
    (h : FilteredHomotopyEquiv δ F
      ((Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2))
      fun a => (Diagram.IsHatTau.level G i a).restrictScalars (ZMod 2)) (t : ℤ) :
    G.IsHatTau t ↔ IsLeast {k : ℤ | inducedFiltration δ F k ≠ ⊥} t := by
  rw [isHatTau_iff_atColumn hG i, Diagram.IsHatTau.atColumn,
    isLeast_iff_restrictScalars (ZMod 2), isLeast_iff_of_filteredHomotopyEquiv h]

end GridConcordance
