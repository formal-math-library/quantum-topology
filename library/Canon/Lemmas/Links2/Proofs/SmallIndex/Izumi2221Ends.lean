import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Data
import Canon.Published2.Izumi2221.Pair

/-!
# The ends of the vertical edges of Izumi's connection

Izumi's connection is given by a list of fourteen vertical edges with their upper and lower ends.
They are the vertical edges of the official 4-partite graph of the 2221 subfactor.

## Main result

* `Published2.Links.Izumi2221.exists_equiv_edge`
-/

open SmallIndexSubfactors.Izumi2221

namespace Published2.Links.Izumi2221

variable {d : Fin 8 ⊕ Fin 8 → ℝ} (hd : ∀ x, 0 < d x)

/-- As many edges of the list run from one vertex to another as in the 4-partite graph. -/
private theorem card_fiber (p : Fin 8 × Fin 8) :
    Fintype.card {e : Fin 14 // (sourceTable e, targetTable e) = p} =
      Fintype.card ((Published2.Izumi2221.pair.fourGraphs d hd).Edge p.1 p.2) := by
  rw [PrincipalGraphPair.card_edge_fourGraphs]
  revert p
  decide

/-- **The edges of Izumi's connection are the vertical edges of the official 4-partite graph** of
the 2221 subfactor, with the same upper and lower ends. -/
theorem exists_equiv_edge :
    ∃ E : Fin 14 ≃ Σ p : Fin 8 × Fin 8,
        (Published2.Izumi2221.pair.fourGraphs d hd).Edge p.1 p.2,
      ∀ e, (E e).1 = (sourceTable e, targetTable e) :=
  ⟨(Equiv.sigmaFiberEquiv fun e => (sourceTable e, targetTable e)).symm.trans
    (Equiv.sigmaCongrRight fun p => Fintype.equivOfCardEq (card_fiber hd p)), fun _ => rfl⟩

end Published2.Links.Izumi2221
