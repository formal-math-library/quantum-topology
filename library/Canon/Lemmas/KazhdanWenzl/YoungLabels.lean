import Canon.Lemmas.Hecke.Seminormal.Young
import Canon.Lemmas.KazhdanWenzl.PieriSystem

/-!
# Young diagrams with at most `n` rows among all Young diagrams

The labels of the Pieri systems of type `SL_n` are the Young diagrams with at most `n` rows
(`KazhdanWenzl.YDn n m`); the Specht modules of the Hecke algebra on `m` strands are indexed by
all Young diagrams with `m` cells (`HeckeAlgebraB.Seminormal.YD m`).

* `KazhdanWenzl.YDn.toYD`: forgetting the bound on the number of rows.
* `KazhdanWenzl.YDn.subEquiv`: the diagrams with `m` cells contained in a diagram with `m + 1`
  cells and at most `n` rows are the same in both families.
-/

namespace KazhdanWenzl

open HeckeAlgebraB.Seminormal

/-- A Young diagram with `m` cells and at most `n` rows, as a Young diagram with `m` cells. -/
def YDn.toYD {n m : ℕ} (μ : YDn n m) : YD m :=
  ⟨μ.1, μ.2.1⟩

/-- Forgetting the bound on the number of rows is injective. -/
theorem YDn.toYD_injective (n m : ℕ) : Function.Injective (YDn.toYD (n := n) (m := m)) :=
  fun μ μ' h => Subtype.ext (congrArg (fun ν : YD m => ν.1) h : μ.1 = μ'.1)

/-- A Young diagram contained in another has a first column that is not longer. -/
theorem colLen_zero_le_of_le {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.colLen 0 ≤ ν.colLen 0 := by
  by_contra hcon
  have h1 : (ν.colLen 0, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 hcon)
  exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.1 (h h1))

/-- The diagrams with `m` cells contained in a diagram with `m + 1` cells and at most `n` rows
have at most `n` rows: they are the same among the diagrams with at most `n` rows and among
all diagrams. -/
def YDn.subEquiv {n m : ℕ} (μ : YDn n (m + 1)) :
    {i : YDn n m // YDn.edge n m i μ} ≃ {ν : YD m // ν.1 ≤ μ.toYD.1} where
  toFun i := ⟨i.1.toYD, i.2⟩
  invFun ν := ⟨⟨ν.1.1, ν.1.2, le_trans (colLen_zero_le_of_le ν.2) μ.2.2⟩, ν.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end KazhdanWenzl
