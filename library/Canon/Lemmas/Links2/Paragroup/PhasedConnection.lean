import Canon.Lemmas.Links2.Paragroup.Amplitude
import Canon.Published2.Paragroup.ProductConnection
import Mathlib.Analysis.Complex.Circle

/-!
# A connection with phases

An example for the tests: the identity connection of a double edge, where one of the two edges has
a phase.
-/

open scoped ComplexConjugate

namespace Published2.Paragroup.BiunitaryConnection.Phased

/-- Two vertices joined by two edges. -/
def twoEdges : BipartiteMultigraph Bool where
  adj a b := if a = b then 0 else 2
  adj_comm a b := by simp [eq_comm]
  side := id
  side_ne a b h := by rintro (rfl : a = b); exact h (if_pos rfl)

theorem isPerronFrobenius_twoEdges : twoEdges.IsPerronFrobenius 2 fun _ => 1 :=
  ⟨two_pos, fun _ => one_pos, fun v => by cases v <;> simp [twoEdges]⟩

/-- The same graph, joined to `⋆` by one edge. -/
noncomputable def graph : StringGraph Bool :=
  StringGraph.ofPerronFrobenius _ isPerronFrobenius_twoEdges false

/-- A phase for every edge. -/
noncomputable def edgePhase (u : Circle) ⦃a b : Bool⦄ (k : Fin (graph.graph.adj a b)) : ℂ :=
  if k.1 = 0 then 1 else if a then conj (u : ℂ) else u

/-- The identity connection with phases. -/
noncomputable def phased (u : Circle) :
    BiunitaryConnection graph.toWeightedGraph graph.toWeightedGraph :=
  { one graph.toWeightedGraph with
    value := fun _ _ _ _ k m n l => edgePhase u k * (one graph.toWeightedGraph).value k m n l
    isBiunitary := (one graph.toWeightedGraph).isBiunitary.edgePhase
      (fun a b k => by
        unfold edgePhase
        split_ifs <;> simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe])
      (fun a b k => by
        have h : a ≠ b := fun h => graph.graph.side_ne a b k.pos.ne' (congrArg _ h)
        unfold edgePhase
        cases a <;> cases b <;> by_cases hk : k.1 = 0 <;> simp_all) }

/-- The complex conjugate connection has the conjugate phase. -/
theorem conjValue_phased (u : Circle) : (phased u).value.conjValue = (phased u⁻¹).value := by
  funext a b c d k m n l
  change conj (edgePhase u k * (one graph.toWeightedGraph).value k m n l) =
    edgePhase u⁻¹ k * (one graph.toWeightedGraph).value k m n l
  rw [map_mul]
  congr 1
  · simp only [edgePhase, Circle.coe_inv_eq_conj]
    split_ifs <;> simp
  · change conj (if _ then _ else _) = if _ then _ else _
    split_ifs <;> simp

/-- The edges of the graph as paths with one edge. -/
def edge (k : Fin 2) : graph.Path 1 true := .snoc ⟨false, k⟩ (.start ⟨rfl⟩)

/-- The edges of the graph as large paths with one edge. -/
def largeEdge (u : Circle) (k : Fin 2) : (phased u).large.Path 1 true :=
  .snoc ⟨false, k⟩ (.start ⟨false, ⟨rfl⟩, ⟨rfl⟩⟩)

/-- The string made of the two edges is not zero. -/
theorem string_largeEdge_ne_zero (u : Circle) : (phased u).large.ofLevel 1
    (StringGraph.string (largeEdge u 0) (largeEdge u 1)) ≠ 0 := fun h => by
  have h1 := (phased u).large.injective_ofLevel 1 (h.trans (map_zero _).symm)
  have h2 := congrFun₂ (congrFun h1 true) (largeEdge u 0) (largeEdge u 1)
  rw [StringGraph.string_apply_self, Matrix.single_apply_same] at h2
  exact one_ne_zero h2

/-- A sum over all ways to fill a cell with two given lower corners. -/
theorem sum_cells (f : ∀ b, Fin (graph.graph.adj false b) → PLift (b = true) →
    Fin (graph.graph.adj false b) → ℂ) : ∑ b, ∑ k, ∑ n, ∑ k', f b k n k' =
      f true (0 : Fin 2) ⟨rfl⟩ (0 : Fin 2) + f true (0 : Fin 2) ⟨rfl⟩ (1 : Fin 2) +
        (f true (1 : Fin 2) ⟨rfl⟩ (0 : Fin 2) + f true (1 : Fin 2) ⟨rfl⟩ (1 : Fin 2)) := by
  have h1 : ∑ k, ∑ n, ∑ k', f false k n k' = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun n _ => Bool.noConfusion n.down
  have h2 (k : Fin 2) : ∑ n, ∑ k', f true k n k' =
      f true k ⟨rfl⟩ (0 : Fin 2) + f true k ⟨rfl⟩ (1 : Fin 2) := by
    rw [Fintype.sum_eq_single (⟨rfl⟩ : PLift (true = true)) fun n hn => absurd rfl hn]
    exact Fin.sum_univ_two fun k' => f true k ⟨rfl⟩ k'
  rw [Fintype.sum_bool, h1, add_zero, ← h2, ← h2]
  exact Fin.sum_univ_two fun k => ∑ n, ∑ k', f true k n k'

/-- The entries of a string made of paths with one edge. -/
theorem string_apply {Γ : StringGraph Bool} {v : Bool} {e : Fin 2 → Γ.Path 1 v}
    (he : Function.Injective e) (k k' : Fin 2) :
    StringGraph.string (e 0) (e 1) v (e k) (e k') = if k = 0 ∧ k' = 1 then 1 else 0 := by
  rw [StringGraph.string_apply_self, Matrix.single_apply]
  exact if_congr (and_congr (he.eq_iff.trans eq_comm) (he.eq_iff.trans eq_comm)) rfl rfl

/-- The string made of the two edges is multiplied by a phase. -/
theorem conjExtend_string (u : Circle) (d : Bool) :
    (phased u).conjExtend 1 d (StringGraph.string (edge 0) (edge 1)) =
      (conj (u : ℂ) • StringGraph.string (largeEdge u 0) (largeEdge u 1)) d := by
  ext p q
  cases p with | snoc l p
  cases p with | start s
  cases q with | snoc l' q
  cases q with | start s'
  obtain ⟨c, l⟩ := l
  obtain ⟨c', l'⟩ := l'
  obtain ⟨a, ⟨ha⟩, ⟨hc⟩⟩ := s
  obtain ⟨a', ⟨ha'⟩, ⟨hc'⟩⟩ := s'
  obtain rfl : a = false := ha
  obtain rfl : a' = false := ha'
  obtain rfl : c = false := hc.symm
  obtain rfl : c' = false := hc'.symm
  cases d with
  | false => exact l.elim0
  | true =>
    refine ((phased u).amp_one_mul_extend_apply _ _ _ _ _ l l').trans ((sum_cells _).trans ?_)
    let A (k l : Fin 2) : ℂ := (if k.1 = 0 then 1 else (u : ℂ)) * if k = l then 1 else 0
    let x (k k' : Fin 2) : ℂ := StringGraph.string (edge 0) (edge 1) true (edge k) (edge k')
    have h1 : Function.Injective edge := fun k k' h => by
      have := (StringGraph.Path.snoc.inj h).1
      exact eq_of_heq (EdgeTo.mk.inj this).2
    have h2 : Function.Injective (largeEdge u) := fun k k' h => by
      have := (StringGraph.Path.snoc.inj h).1
      exact eq_of_heq (EdgeTo.mk.inj this).2
    have key (l l' : Fin 2) : A 0 l * (x 0 0 * conj (A 0 l')) + A 0 l * (x 0 1 * conj (A 1 l')) +
        (A 1 l * (x 1 0 * conj (A 0 l')) + A 1 l * (x 1 1 * conj (A 1 l'))) = conj (u : ℂ) *
          StringGraph.string (largeEdge u 0) (largeEdge u 1) true (largeEdge u l)
            (largeEdge u l') := by
      simp only [x, string_apply h1, string_apply h2]
      fin_cases l <;> fin_cases l' <;> simp [A]
    exact key l l'

/-- The same for a connection with the same values. -/
theorem conjExtend_string_of_eq (u : Circle) {α : (fourGraphs graph.toWeightedGraph
    graph.toWeightedGraph (phased u).Edge (phased u).side_eq).Connection} (h : α.IsBiunitary)
    (hα : α = (phased u).value) (d : Bool) :
    ({ phased u with value := α, isBiunitary := h } : BiunitaryConnection graph.toWeightedGraph
      graph.toWeightedGraph).conjExtend 1 d (StringGraph.string (edge 0) (edge 1)) =
        (conj (u : ℂ) • StringGraph.string (largeEdge u 0) (largeEdge u 1)) d := by
  subst hα
  exact conjExtend_string u d

end Published2.Paragroup.BiunitaryConnection.Phased
