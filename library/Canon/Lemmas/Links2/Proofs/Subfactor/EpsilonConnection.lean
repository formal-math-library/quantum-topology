/-
The Temperley–Lieb connection of a graph: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.CellBlock
import Canon.Lemmas.Subfactor.ADE.EpsilonConnection
import Canon.Published2.Paragroup.TemperleyLieb

/-!
# The Temperley–Lieb connection of a graph

For a finite bipartite graph without multiple edges the proofs define the cells
`Subfactor.StringGraph.cell` and, for a complex number of modulus one that fits the eigenvalue, the
connection `Subfactor.StringGraph.EpsilonData.conn`.  Both have the values of the official
Temperley–Lieb connection of the graph.

## Main results

* `Published2.Links.EpsilonConnection.temperleyLiebConnection_eq_cell`
* `Published2.Links.EpsilonConnection.parameterEquiv`
* `Published2.Links.EpsilonConnection.connection_conn`
-/

open Subfactor Published2.Paragroup Published2.Links.CellBlock

noncomputable section

namespace Published2.Links.EpsilonConnection

variable {K : StringGraph}

/-- There is at most one edge between two vertices. -/
private theorem subsingleton_edge (a b : K.V) : Subsingleton (Fin ((bipartite K).adj a b)) :=
  Fin.subsingleton_iff_le_one.2 (by
    change (if K.adj a b then 1 else 0) ≤ 1
    split_ifs <;> simp)

/-- In a graph without multiple edges an edge is given by its ends. -/
private theorem dart_eq_iff {e f : (bipartite K).Dart} : e = f ↔ e.src = f.src ∧ e.dst = f.dst := by
  obtain ⟨a, b, i⟩ := e
  obtain ⟨c, d, j⟩ := f
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨rfl : a = c, rfl : b = d⟩
  rw [(subsingleton_edge a b).elim i j]

variable (K) in
/-- The official square of a graph without multiple edges. -/
abbrev square : FourGraphs K.V K.V := constantSquare (bipartite K) K.μ K.μ_pos

/-- **The cells.**  For every finite bipartite graph with a Perron–Frobenius weight and every
complex number of modulus one, the official connection has on each cell the value of the proofs.
The cell has the upper corners `a`, `b` and the lower corners `c`, `d`. -/
theorem temperleyLiebConnection_eq_cell (ε : Circle) {a b c d : K.V}
    (upper : Fin ((square K).upper.adj a b)) (left : (square K).Edge a c)
    (right : (square K).Edge b d) (lower : Fin ((square K).lower.adj c d)) :
    temperleyLiebConnection (bipartite K) K.μ K.μ_pos ε upper left right lower =
      K.cell ε a c b d := by
  classical
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) ?_
  · rw [dart_eq_iff, dart_eq_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨rfl, h⟩, h, rfl⟩⟩
  · by_cases h : a = d
    · subst h
      rw [if_pos ⟨dart_eq_iff.2 ⟨rfl, rfl⟩, dart_eq_iff.2 ⟨rfl, rfl⟩⟩, if_pos rfl,
        mul_comm (K.μ c), Real.sqrt_div (mul_pos (K.μ_pos b) (K.μ_pos c)).le,
        Real.sqrt_mul_self (K.μ_pos a).le]
    · rw [if_neg fun h' => h (dart_eq_iff.1 h'.1).2.symm, if_neg h]

/-- **The parameters.**  The scalars of the proofs are the points of the unit circle that fit the
eigenvalue of the graph. -/
def parameterEquiv (K : StringGraph) :
    StringGraph.EpsilonData K ≃ {ε : Circle // (K.β : ℂ) + ε ^ 2 + (ε : ℂ)⁻¹ ^ 2 = 0} where
  toFun d := ⟨⟨d.ε, mem_sphere_zero_iff_norm.2 <|
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
      rw [← Complex.ofReal_inj, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, d.conj_eq,
        mul_inv_cancel₀ d.ne_zero, Complex.ofReal_one]⟩, d.rel⟩
  invFun ε := ⟨ε.1, (Circle.coe_inv_eq_conj _).symm.trans (Circle.coe_inv _), ε.1.coe_ne_zero, ε.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The vertical edges between two vertices in the proofs and those of the official square: there
is one edge between neighbours, and none otherwise. -/
def edgeEquiv (d : StringGraph.EpsilonData K) (a c : K.V) :
    (fourGraphs d.conn).Edge a c ≃ (square K).Edge a c where
  toFun e := ⟨0, by
    obtain ⟨e, rfl, rfl⟩ := e
    change 0 < if K.adj _ _ then 1 else 0
    rw [if_pos e.2]
    exact one_pos⟩
  invFun i := ⟨⟨(a, c), by_contra fun h => absurd i.pos (by simp [bipartite, h])⟩, rfl, rfl⟩
  left_inv := by
    rintro ⟨e, rfl, rfl⟩
    rfl
  right_inv i := (subsingleton_edge a c).elim _ i

/-- The lower graph of the connection of the proofs is the official one. -/
theorem lower_fourGraphs (d : StringGraph.EpsilonData K) :
    (fourGraphs d.conn).lower = (square K).lower := by
  simp [fourGraphs, constantSquare, bipartite]

/-- **The connection** of the proofs is the official one, for every finite bipartite graph with a
Perron–Frobenius weight and every parameter that fits the eigenvalue. -/
theorem connection_conn (d : StringGraph.EpsilonData K) {a b c e : K.V}
    (upper : Fin ((fourGraphs d.conn).upper.adj a b)) (left : (fourGraphs d.conn).Edge a c)
    (right : (fourGraphs d.conn).Edge b e) (lower : Fin ((fourGraphs d.conn).lower.adj c e)) :
    connection d.conn upper left right lower =
      temperleyLiebConnection (bipartite K) K.μ K.μ_pos (parameterEquiv K d).1 upper
        (edgeEquiv d a c left) (edgeEquiv d b e right) lower := by
  refine Eq.trans ?_ (temperleyLiebConnection_eq_cell (parameterEquiv K d).1 upper
    (edgeEquiv d a c left) (edgeEquiv d b e right) lower).symm
  obtain ⟨left, rfl, rfl⟩ := left
  obtain ⟨right, rfl, rfl⟩ := right
  rfl

end Published2.Links.EpsilonConnection
