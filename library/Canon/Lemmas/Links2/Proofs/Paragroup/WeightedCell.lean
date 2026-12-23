import Canon.Lemmas.Subfactor.ADE.LadderSum
import Canon.Published2.Paragroup.TemperleyLieb

/-!
# The weighted cells of the proofs and the Temperley–Lieb connection

The proof that a Dynkin diagram carries a flat connection uses weighted cells, which are a function
of the four corners of a cell.  They are the values of the Temperley–Lieb connection for another
normalisation of the paths of length two.

## Main result

* `Published2.Links.Paragroup.weightedCell_eq`
-/

open Subfactor

namespace Published2.Links.Paragroup

open Published2.Paragroup

/-- Let `G` be a bipartite graph without multiple edges, with positive weights `μ`. On every cell of
the square of graphs `G`, with upper left corner `a`, upper right corner `b`, lower left corner `c`
and lower right corner `d`, the weighted cell of the proofs is the value of the Temperley–Lieb
connection, times the square root of `μ c / μ b`: the proofs divide every path of length two by the
square root of the weight of its middle vertex. -/
theorem weightedCell_eq {V : Type} [DecidableEq V] {G : BipartiteMultigraph V}
    (hG : ∀ v w, G.adj v w ≤ 1) {μ : V → ℝ} (hμ : ∀ v, 0 < μ v) (ε : Circle) {a b c d : V}
    (k : Fin (G.adj a b)) (m : Fin (G.adj a c)) (n : Fin (G.adj b d)) (l : Fin (G.adj c d)) :
    CupInsertion.weightedCell μ ε a c b d =
      (√(μ c / μ b) : ℝ) * temperleyLiebConnection G μ hμ ε k m n l := by
  have hs (v w : V) : Subsingleton (Fin (G.adj v w)) :=
    Fin.subsingleton_iff_le_one.2 (hG v w)
  have hdart (x y : G.Dart) : x = y ↔ x.src = y.src ∧ x.dst = y.dst := by
    refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => ?_⟩
    obtain ⟨x, x', i⟩ := x
    obtain ⟨y, y', j⟩ := y
    obtain rfl : x = y := h
    obtain rfl : x' = y' := h'
    rw [Subsingleton.elim i j]
  have ha := hμ a
  have hb := hμ b
  have hc := hμ c
  simp only [CupInsertion.weightedCell, temperleyLiebConnection, hdart,
    BipartiteMultigraph.Dart.rev, true_and, and_true, and_self, mul_add]
  congr 1
  · split_ifs with h
    · rw [h, div_self hb.ne', Real.sqrt_one, Complex.ofReal_one, one_mul]
    · rw [mul_zero]
  · simp only [eq_comm (a := a)]
    split_ifs with h
    · rw [h, mul_left_comm, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
        show μ c / μ b * (μ b * μ c / (μ a * μ a)) = (μ c / μ a) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity)]
    · rw [mul_zero]

end Published2.Links.Paragroup
