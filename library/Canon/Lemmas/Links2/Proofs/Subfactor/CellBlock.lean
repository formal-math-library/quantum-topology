/-
The blocks of the cells of a biunitary connection between two graphs.
-/
import Canon.Lemmas.Subfactor.Connection.CellBlock
import Canon.Published2.Paragroup.FourGraphs

/-!
# The blocks of the cells of a connection

A `Subfactor.Connection` lies between two finite bipartite graphs without multiple edges; its
vertical edges may be multiple.  The two graphs and the vertical edges are four graphs around a
square, and the values on the cells are a biunitary connection on them.  The block
`Subfactor.Connection.cellBlock` at two opposite corners is the official block, extended by zero to
all pairs of vertical edges.

## Main definitions

* `Published2.Links.CellBlock.fourGraphs`, `Published2.Links.CellBlock.connection`

## Main results

* `Published2.Links.CellBlock.isPerronFrobenius_fourGraphs`,
  `Published2.Links.CellBlock.isBiunitary_connection`
* `Published2.Links.CellBlock.submatrix_cellBlock`, `Published2.Links.CellBlock.cellBlock_eq_zero`
-/

open scoped ComplexConjugate Matrix
open Subfactor Published2.Paragroup

namespace Published2.Links.CellBlock

/-- A string graph as a bipartite multigraph: there is one edge between any two neighbours, and the
initial vertices are the side `false`. -/
def bipartite (K : StringGraph) : BipartiteMultigraph K.V where
  adj a b := if K.adj a b then 1 else 0
  adj_comm _ _ := if_congr ⟨K.adj_symm, K.adj_symm⟩ rfl rfl
  side a := !decide (K.start a)
  side_ne a b h := by
    have hab : K.adj a b := by
      by_contra hn
      exact h (if_neg hn)
    simp [K.start_iff_not hab]

variable {K L : StringGraph} (γ : Connection K L)

/-- The four graphs of a connection: the upper graph, the lower graph, and the vertical edges. -/
def fourGraphs : FourGraphs K.V L.V where
  upper := bipartite K
  lower := bipartite L
  Edge a c := {e : γ.E // γ.s e = a ∧ γ.t e = c}
  side_eq := by
    rintro _ _ ⟨e, rfl, rfl⟩
    simp [bipartite, γ.start_iff]
  upperWeight := K.μ
  lowerWeight := L.μ
  upperWeight_pos := K.μ_pos
  lowerWeight_pos := L.μ_pos

/-- The values on the cells, as a connection on the four graphs. -/
def connection : (fourGraphs γ).Connection :=
  fun _ _ _ _ _ e e' _ => γ.W e.1 e'.1

/-- The left edge of a row of a block. -/
def leftEdge (a : K.V) (d : L.V)
    (x : Σ c, (fourGraphs γ).Edge a c × Fin ((fourGraphs γ).lower.adj c d)) : γ.E :=
  x.2.1.1

/-- The right edge of a column of a block. -/
def rightEdge (a : K.V) (d : L.V)
    (y : Σ b, Fin ((fourGraphs γ).upper.adj a b) × (fourGraphs γ).Edge b d) : γ.E :=
  y.2.2.1

/-- **Blocks.**  The official block of the connection consists of the entries of the block of the
proofs at the left and right edges of the cells. -/
theorem submatrix_cellBlock (a : K.V) (d : L.V) :
    (γ.cellBlock a d).submatrix (leftEdge γ a d) (rightEdge γ a d) = (connection γ).block a d := by
  ext ⟨c, ⟨e, he, _⟩, l⟩ ⟨b, k, ⟨e', _, he'⟩⟩
  exact if_pos ⟨he, he'⟩

/-- All other entries of the block of the proofs are zero. -/
theorem cellBlock_eq_zero {a : K.V} {d : L.V} {e e' : γ.E}
    (h : e ∉ Set.range (leftEdge γ a d) ∨ e' ∉ Set.range (rightEdge γ a d)) :
    γ.cellBlock a d e e' = 0 := by
  rw [Connection.cellBlock_apply]
  by_cases hc : γ.s e = a ∧ γ.t e' = d
  · rw [if_pos hc]
    refine γ.W_eq_zero e e' fun hadj => ?_
    rcases h with h | h
    · exact h ⟨⟨γ.t e, ⟨e, hc.1, rfl⟩, ⟨0, by
        change 0 < if L.adj (γ.t e) d then 1 else 0
        rw [if_pos (hc.2 ▸ hadj.2)]
        exact one_pos⟩⟩, rfl⟩
    · exact h ⟨⟨γ.s e', ⟨0, by
        change 0 < if K.adj a (γ.s e') then 1 else 0
        rw [if_pos (hc.1 ▸ hadj.1)]
        exact one_pos⟩, ⟨e', rfl, hc.2⟩⟩, rfl⟩
  · exact if_neg hc

theorem adj_leftEdge (a : K.V) (d : L.V)
    (x : Σ c, (fourGraphs γ).Edge a c × Fin ((fourGraphs γ).lower.adj c d)) :
    γ.s (leftEdge γ a d x) = a ∧ L.adj (γ.t (leftEdge γ a d x)) d := by
  obtain ⟨c, ⟨e, he, rfl⟩, l⟩ := x
  exact ⟨he, by_contra fun h : ¬ L.adj (γ.t e) d =>
    absurd l.pos (by simp [fourGraphs, bipartite, h])⟩

theorem adj_rightEdge (a : K.V) (d : L.V)
    (y : Σ b, Fin ((fourGraphs γ).upper.adj a b) × (fourGraphs γ).Edge b d) :
    γ.t (rightEdge γ a d y) = d ∧ K.adj a (γ.s (rightEdge γ a d y)) := by
  obtain ⟨b, k, ⟨e, rfl, he⟩⟩ := y
  exact ⟨he, by_contra fun h : ¬ K.adj a (γ.s e) =>
    absurd k.pos (by simp [fourGraphs, bipartite, h])⟩

theorem leftEdge_injective (a : K.V) (d : L.V) : Function.Injective (leftEdge γ a d) := by
  rintro ⟨c, ⟨e, he, rfl⟩, l⟩ ⟨c', ⟨e', he', rfl⟩, l'⟩ (h : e = e')
  subst h
  have := (Fin.subsingleton_iff_le_one (n := (fourGraphs γ).lower.adj (γ.t e) d)).2 (by
    change (if L.adj (γ.t e) d then 1 else 0) ≤ 1
    split_ifs <;> simp)
  rw [Subsingleton.elim l l']

theorem rightEdge_injective (a : K.V) (d : L.V) : Function.Injective (rightEdge γ a d) := by
  rintro ⟨b, k, ⟨e, rfl, he⟩⟩ ⟨b', k', ⟨e', rfl, he'⟩⟩ (h : e = e')
  subst h
  have := (Fin.subsingleton_iff_le_one (n := (fourGraphs γ).upper.adj a (γ.s e))).2 (by
    change (if K.adj a (γ.s e) then 1 else 0) ≤ 1
    split_ifs <;> simp)
  rw [Subsingleton.elim k k']

/-- The weights of a string graph satisfy the Perron–Frobenius condition. -/
theorem isPerronFrobenius_bipartite (K : StringGraph) :
    (bipartite K).IsPerronFrobenius K.β K.μ := by
  refine ⟨K.β_pos, K.μ_pos, fun a => (Finset.sum_congr rfl fun b _ => ?_).trans (K.sum_μ a)⟩
  change ((if K.adj a b then 1 else 0 : ℕ) : ℝ) * K.μ b = _
  split_ifs <;> simp

/-- The weights of the four graphs satisfy the Perron–Frobenius condition. -/
theorem isPerronFrobenius_fourGraphs : (fourGraphs γ).IsPerronFrobenius K.β γ.dim where
  upper := isPerronFrobenius_bipartite K
  lower := γ.β_eq ▸ isPerronFrobenius_bipartite L
  sum_lowerWeight a := by
    refine Eq.trans ?_ (γ.sum_μ_t a)
    calc ∑ w, (Fintype.card {e : γ.E // γ.s e = a ∧ γ.t e = w} : ℝ) * L.μ w
        = ∑ w, ∑ e, if γ.s e = a ∧ γ.t e = w then L.μ w else 0 := by
          simp [Fintype.card_subtype, Finset.sum_ite]
      _ = _ := by
          rw [Finset.sum_comm]
          simp [ite_and]
  sum_upperWeight b := by
    refine Eq.trans ?_ ((γ.sum_μ_s b).trans rfl)
    calc ∑ v, (Fintype.card {e : γ.E // γ.s e = v ∧ γ.t e = b} : ℝ) * K.μ v
        = ∑ v, ∑ e, if γ.t e = b ∧ γ.s e = v then K.μ v else 0 := by
          simp [Fintype.card_subtype, Finset.sum_ite, and_comm]
      _ = _ := by
          rw [Finset.sum_comm]
          simp [ite_and]

/-- The connection on the four graphs is biunitary. -/
theorem isBiunitary_connection : (connection γ).IsBiunitary where
  block_mul_conjTranspose a d := by
    ext x y
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective (rightEdge γ a d) (rightEdge_injective γ a d) _
      (fun e' => γ.cellBlock a d (leftEdge γ a d x) e' *
        conj (γ.cellBlock a d (leftEdge γ a d y) e'))
      (fun e' he' => by rw [cellBlock_eq_zero γ (.inr he'), zero_mul]) fun z => ?_).trans ?_
    · rw [← submatrix_cellBlock]
      rfl
    · have h := congrFun₂ (γ.cellBlock_mul_conjTranspose_cellBlock a d d) (leftEdge γ a d x)
        (leftEdge γ a d y)
      rw [if_pos rfl, Matrix.mul_apply] at h
      refine h.trans ?_
      rw [Connection.rowProj, Matrix.diagonal_apply, Matrix.one_apply,
        if_pos (adj_leftEdge γ a d x)]
      exact if_congr (leftEdge_injective γ a d).eq_iff rfl rfl
  conjTranspose_mul_block a d := by
    ext x y
    rw [Matrix.mul_apply]
    refine (Fintype.sum_of_injective (leftEdge γ a d) (leftEdge_injective γ a d) _
      (fun e => conj (γ.cellBlock a d e (rightEdge γ a d x)) *
        γ.cellBlock a d e (rightEdge γ a d y))
      (fun e he => by rw [cellBlock_eq_zero γ (e' := rightEdge γ a d y) (.inl he), mul_zero])
      fun z => ?_).trans ?_
    · rw [← submatrix_cellBlock]
      rfl
    · obtain ⟨hx, hx'⟩ := adj_rightEdge γ a d x
      obtain ⟨hy, hy'⟩ := adj_rightEdge γ a d y
      refine (Finset.sum_congr rfl fun e _ => ?_).trans
        ((γ.unitary_right _ _ a (hx.trans hy.symm) hx' hy').trans
          (if_congr (rightEdge_injective γ a d).eq_iff rfl rfl))
      rw [Connection.cellBlock_apply, Connection.cellBlock_apply]
      by_cases h : γ.s e = a
      · rw [if_pos h, if_pos ⟨h, hx⟩, if_pos ⟨h, hy⟩]
      · rw [if_neg h, if_neg fun h' => h h'.1, map_zero, zero_mul]
  renormalization a b c d k m n l := by
    obtain ⟨m, rfl, rfl⟩ := m
    obtain ⟨n, rfl, rfl⟩ := n
    exact γ.flip m n

end Published2.Links.CellBlock
