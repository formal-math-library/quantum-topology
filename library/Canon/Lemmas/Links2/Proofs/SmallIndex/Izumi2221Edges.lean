import Canon.Lemmas.Links2.PrincipalGraphPair.Basic
import Canon.Lemmas.SmallIndexSubfactors.Izumi2221.Counts
import Canon.Published2.Izumi2221.Pair

/-!
# The vertical edges of Izumi's connection

Izumi's connection lives on the official 4-partite graph of the 2221 subfactor: the numbers of its
vertical edges are those of that graph, for all weights.

## Main results

* `Published2.Links.Izumi2221.countTable_eq_card_edge`
* `Published2.Links.Izumi2221.count_conn_eq_card_edge`
-/

open SmallIndexSubfactors.Izumi2221

namespace Published2.Links.Izumi2221

variable {d : Fin 8 ⊕ Fin 8 → ℝ} (hd : ∀ x, 0 < d x) (v w : Fin 8)

/-- The table of the vertical edges lists the edges of the 4-partite graph of the official pair of
principal graphs. -/
theorem countTable_eq_card_edge :
    countTable v w = Fintype.card ((Published2.Izumi2221.pair.fourGraphs d hd).Edge v w) := by
  rw [PrincipalGraphPair.card_edge_fourGraphs]
  revert v w
  decide

/-- **The connection has the vertical edges of the 4-partite graph** of the official pair of
principal graphs. -/
theorem count_conn_eq_card_edge :
    conn.count v w = Fintype.card ((Published2.Izumi2221.pair.fourGraphs d hd).Edge v w) :=
  (count_conn v w).trans (countTable_eq_card_edge hd v w)

end Published2.Links.Izumi2221
