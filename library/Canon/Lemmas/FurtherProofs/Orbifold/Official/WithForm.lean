/-
Connections on the bundle of a marked connection.
-/
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# Connections on one marked bundle

All connections on the bundle of a marked connection are marked connections.

## Main definition

* `InstantonWeb.MarkedConnection.withForm`
-/

namespace InstantonWeb

/-- Another connection on the same marked bundle. -/
def MarkedConnection.withForm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} (c : MarkedConnection A U w)
    (B : {B // c.bundle.IsConnection B}) : MarkedConnection A U w :=
  ⟨c.bundle, B.1, B.2, c.spin, c.isMarking⟩

end InstantonWeb
