/-
Biunitary connections between two graphs: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Paragroup.ConnectionWeights
import Canon.Lemmas.Links2.Proofs.Subfactor.CellBlock
import Canon.Lemmas.Links2.Proofs.Subfactor.StringAlgebra

/-!
# Biunitary connections between two graphs

A `Subfactor.Connection` lies between two finite graphs without multiple edges.  It has one set of
vertical edges, each with an upper and a lower end, and a cell is named by its left and its right
edge.  The official biunitary connections have a set of vertical edges for every two vertices, and
the graphs may have multiple edges.  For graphs without them both notions agree, up to the names of
the vertical edges.

## Main definitions

* `Published2.Links.SubfactorConnection.weightedGraph`: the official graph of a graph.
* `Published2.Links.SubfactorConnection.official`: the official connection of a connection.
* `Published2.Links.SubfactorConnection.SameUpToNames`: two official connections differ only in the
  names of their vertical edges.

## Main results

* `Published2.Links.SubfactorConnection.exists_official`: every official connection occurs.
* `Published2.Links.SubfactorConnection.sameUpToNames_official_iff`: the connection of the proofs is
  determined by the official one.
-/

open scoped ComplexConjugate Matrix
open Published2.Paragroup

namespace Published2.Links.SubfactorConnection

/-- A finite graph without multiple edges, with its weights, as an official weighted graph. -/
def weightedGraph (K : Subfactor.StringGraph) : WeightedGraph K.V where
  graph := StringAlgebra.graph K
  finite_edge w := have : Nonempty K.V := ⟨w⟩; (StringAlgebra.official K).finite_edge w
  weight := K.μ
  weight_pos := K.μ_pos
  eigenvalue := K.β
  eigenvalue_pos := K.β_pos
  sum_weight w := have : Nonempty K.V := ⟨w⟩; (StringAlgebra.official K).sum_weight w

variable {K L : Subfactor.StringGraph}

/-- The connection of the proofs as an official one.  The vertical edges between two vertices are
those with the two ends. -/
def official (γ : Subfactor.Connection K L) :
    BiunitaryConnection (weightedGraph K) (weightedGraph L) where
  Edge := (CellBlock.fourGraphs γ).Edge
  fintypeEdge := (CellBlock.fourGraphs γ).fintypeEdge
  decidableEqEdge := (CellBlock.fourGraphs γ).decidableEqEdge
  side_eq := (CellBlock.fourGraphs γ).side_eq
  value := CellBlock.connection γ
  isBiunitary := CellBlock.isBiunitary_connection γ
  dim := γ.dim
  dim_pos := γ.dim_pos
  sum_lower := (CellBlock.isPerronFrobenius_fourGraphs γ).sum_lowerWeight
  sum_upper := (CellBlock.isPerronFrobenius_fourGraphs γ).sum_upperWeight

/-- The official connections `α` and `β` differ only in the names of their vertical edges: a
bijection of the edges between any two vertices keeps the values on all cells, and the eigenvalues
of the vertical edges agree. -/
def SameUpToNames {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {K : WeightedGraph V} {L : WeightedGraph W} (α β : BiunitaryConnection K L) : Prop :=
  α.dim = β.dim ∧ ∃ f : ∀ v w, α.Edge v w ≃ β.Edge v w,
    ∀ ⦃a b : V⦄ ⦃c d : W⦄ (k : Fin (K.graph.adj a b)) (m : α.Edge a c) (n : α.Edge b d)
      (l : Fin (L.graph.adj c d)), β.value k (f a c m) (f b d n) l = α.value k m n l

/-- The edge between two adjacent vertices. -/
def edge {a b : K.V} (h : K.adj a b) : Fin ((weightedGraph K).graph.adj a b) :=
  ⟨0, by simp [weightedGraph, StringAlgebra.graph, h]⟩

/-- The ends of an edge are adjacent. -/
theorem adj_of_edge {a b : K.V} (k : Fin ((weightedGraph K).graph.adj a b)) : K.adj a b := by
  by_contra h
  exact k.pos.ne' (if_neg h)

/-- There is at most one edge between two vertices. -/
theorem eq_edge {a b : K.V} (h : K.adj a b) (k : Fin ((weightedGraph K).graph.adj a b)) :
    k = edge h := by
  have h1 : (weightedGraph K).graph.adj a b = 1 := if_pos h
  exact Fin.ext (by have := k.2; have := (edge h).2; omega)

variable (α : BiunitaryConnection (weightedGraph K) (weightedGraph L))

open Classical in
/-- The value of an official connection on the cell with two given vertical edges, zero if there is
no such cell. -/
noncomputable def cellValue (e e' : Σ a c, α.Edge a c) : ℂ :=
  if h : K.adj e.1 e'.1 ∧ L.adj e.2.1 e'.2.1 then α.value (edge h.1) e.2.2 e'.2.2 (edge h.2) else 0

theorem cellValue_mk {a b : K.V} {c d : L.V} (k : Fin ((weightedGraph K).graph.adj a b))
    (m : α.Edge a c) (n : α.Edge b d) (l : Fin ((weightedGraph L).graph.adj c d)) :
    cellValue α ⟨a, c, m⟩ ⟨b, d, n⟩ = α.value k m n l := by
  rw [cellValue, dif_pos ⟨adj_of_edge k, adj_of_edge l⟩, ← eq_edge _ k, ← eq_edge _ l]

/-- The vertical edge on the left of a path down and then right. -/
def leftEdge (a : K.V) (d : L.V)
    (x : Σ c, α.Edge a c × Fin ((weightedGraph L).graph.adj c d)) : Σ a c, α.Edge a c :=
  ⟨a, x.1, x.2.1⟩

/-- The vertical edge on the right of a path right and then down. -/
def rightEdge (a : K.V) (d : L.V)
    (y : Σ b, Fin ((weightedGraph K).graph.adj a b) × α.Edge b d) : Σ a c, α.Edge a c :=
  ⟨y.1, d, y.2.2⟩

theorem leftEdge_injective (a : K.V) (d : L.V) : Function.Injective (leftEdge α a d) := by
  rintro ⟨c, m, l⟩ ⟨c', m', l'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  obtain rfl := eq_of_heq h
  rw [eq_edge (adj_of_edge l) l, eq_edge (adj_of_edge l) l']

theorem rightEdge_injective (a : K.V) (d : L.V) : Function.Injective (rightEdge α a d) := by
  rintro ⟨b, k, n⟩ ⟨b', k', n'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h)).2
  rw [eq_edge (adj_of_edge k) k, eq_edge (adj_of_edge k) k']

/-- An official connection between graphs with the same eigenvalue as a connection of the proofs. -/
noncomputable def ofOfficial (h : K.β = L.β) : Subfactor.Connection K L where
  E := Σ a c, α.Edge a c
  s e := e.1
  t e := e.2.1
  start_iff e := by
    have := α.side_eq _ _ e.2.2
    simpa [weightedGraph, StringAlgebra.graph] using this
  W := cellValue α
  W_eq_zero _ _ h := dif_neg h
  unitary_left := by
    rintro ⟨a, c, m⟩ ⟨_, c', m'⟩ d (rfl : a = _) (h : L.adj c d) (h' : L.adj c' d)
    have key := congrFun₂ (α.isBiunitary.block_mul_conjTranspose a d) ⟨c, m, edge h⟩
      ⟨c', m', edge h'⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at key
    refine Eq.trans ?_ (key.trans (if_congr (leftEdge_injective α a d).eq_iff.symm rfl rfl))
    refine (Fintype.sum_of_injective (rightEdge α a d) (rightEdge_injective α a d) _ _ ?_ ?_).symm
    · rintro ⟨b, d', n⟩ hn
      refine ite_eq_right_iff.2 ?_
      rintro (rfl : d' = d)
      rw [cellValue, dif_neg fun hab => hn ⟨⟨b, edge hab.1, n⟩, rfl⟩, zero_mul]
    · rintro ⟨b, k, n⟩
      change _ = if d = d then cellValue α ⟨a, c, m⟩ ⟨b, d, n⟩ *
        conj (cellValue α ⟨a, c', m'⟩ ⟨b, d, n⟩) else 0
      rw [if_pos rfl, cellValue_mk α k m n (edge h), cellValue_mk α k m' n (edge h')]
      rfl
  unitary_right := by
    rintro ⟨b, d, n⟩ ⟨b', _, n'⟩ a (rfl : d = _) (h : K.adj a b) (h' : K.adj a b')
    have key := congrFun₂ (α.isBiunitary.conjTranspose_mul_block a d) ⟨b, edge h, n⟩
      ⟨b', edge h', n'⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at key
    refine Eq.trans ?_ (key.trans (if_congr (rightEdge_injective α a d).eq_iff.symm rfl rfl))
    refine (Fintype.sum_of_injective (leftEdge α a d) (leftEdge_injective α a d) _ _ ?_ ?_).symm
    · rintro ⟨a', c, m⟩ hm
      refine ite_eq_right_iff.2 ?_
      rintro (rfl : a' = a)
      rw [cellValue, dif_neg fun hab => hm ⟨⟨c, m, edge hab.2⟩, rfl⟩, map_zero, zero_mul]
    · rintro ⟨c, m, l⟩
      change _ = if a = a then conj (cellValue α ⟨a, c, m⟩ ⟨b, d, n⟩) *
        cellValue α ⟨a, c, m⟩ ⟨b', d, n'⟩ else 0
      rw [if_pos rfl, cellValue_mk α (edge h) m n l, cellValue_mk α (edge h') m n' l]
      rfl
  flip := by
    rintro ⟨a, c, m⟩ ⟨b, d, n⟩
    by_cases h : K.adj a b ∧ L.adj c d
    · rw [cellValue_mk α (edge h.1) m n (edge h.2), cellValue_mk α
        ((edge h.1).cast ((weightedGraph K).graph.adj_comm a b)) n m
        ((edge h.2).cast ((weightedGraph L).graph.adj_comm c d))]
      exact α.isBiunitary.renormalization (edge h.1) m n (edge h.2)
    · rw [cellValue, dif_neg fun h' => h ⟨K.adj_symm h'.1, L.adj_symm h'.2⟩, cellValue, dif_neg h,
        map_zero, mul_zero]
  dim := α.dim
  dim_pos := α.dim_pos
  sum_μ_t a := by
    refine Eq.trans ?_ (α.sum_lower a)
    simp only [Fintype.sum_sigma]
    rw [Finset.sum_eq_single a (fun v _ hv => by simp [hv]) (fun h => absurd (Finset.mem_univ a) h)]
    simp [weightedGraph]
  sum_μ_s b := by
    refine Eq.trans ?_ (α.sum_upper b)
    simp only [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single b (fun w _ hw => by simp [hw]) (fun h => absurd (Finset.mem_univ b) h)]
    simp [weightedGraph]
  β_eq := h

/-- The vertical edges between two vertices, as the vertical edges with these two ends. -/
def edgeEquiv (v : K.V) (w : L.V) :
    α.Edge v w ≃ {e : Σ a c, α.Edge a c // e.1 = v ∧ e.2.1 = w} where
  toFun m := ⟨⟨v, w, m⟩, rfl, rfl⟩
  invFun | ⟨⟨_, _, m⟩, h⟩ => h.1 ▸ h.2 ▸ m
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v, w, m⟩, rfl, rfl⟩
    rfl

/-- The official connection of the connection made from an official one is that one, up to the names
of the vertical edges. -/
theorem sameUpToNames_official_ofOfficial (h : K.β = L.β) :
    SameUpToNames α (official (ofOfficial α h)) :=
  ⟨rfl, edgeEquiv α, fun _ _ _ _ k m n l => cellValue_mk α k m n l⟩

/-- **Every connection occurs.**  Between two graphs without multiple edges, not empty, every
official biunitary connection is that of a connection of the proofs, up to the names of the vertical
edges. -/
theorem exists_official [Nonempty K.V] :
    ∃ γ : Subfactor.Connection K L, SameUpToNames α (official γ) :=
  ⟨ofOfficial α α.eigenvalue_eq.symm, sameUpToNames_official_ofOfficial α _⟩

/-- **The connection is determined.**  The official connections of two connections of the proofs
differ only in the names of the vertical edges exactly if the two connections do. -/
theorem sameUpToNames_official_iff (γ γ' : Subfactor.Connection K L) :
    SameUpToNames (official γ) (official γ') ↔ γ.dim = γ'.dim ∧ ∃ f : γ.E ≃ γ'.E,
      (∀ e, γ'.s (f e) = γ.s e) ∧ (∀ e, γ'.t (f e) = γ.t e) ∧
        ∀ e e', γ'.W (f e) (f e') = γ.W e e' := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 : ∀ {v w} (x : (official γ').Edge v w),
        ((f (γ'.s x.1) (γ'.t x.1)).symm ⟨x.1, rfl, rfl⟩).1 = ((f v w).symm x).1 := by
      rintro _ _ ⟨e, rfl, rfl⟩
      rfl
    have h2 : ∀ {v w} (x : (official γ).Edge v w),
        (f (γ.s x.1) (γ.t x.1) ⟨x.1, rfl, rfl⟩).1 = (f v w x).1 := by
      rintro _ _ ⟨e, rfl, rfl⟩
      rfl
    refine ⟨⟨fun e => (f _ _ ⟨e, rfl, rfl⟩).1, fun e => ((f _ _).symm ⟨e, rfl, rfl⟩).1,
      fun e => ?_, fun e => ?_⟩, fun e => (f _ _ ⟨e, rfl, rfl⟩).2.1,
      fun e => (f _ _ ⟨e, rfl, rfl⟩).2.2, fun e e' => ?_⟩
    · exact (h1 (f _ _ ⟨e, rfl, rfl⟩)).trans (congrArg Subtype.val (Equiv.symm_apply_apply _ _))
    · exact (h2 ((f _ _).symm ⟨e, rfl, rfl⟩)).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
    · by_cases h : K.adj (γ.s e) (γ.s e') ∧ L.adj (γ.t e) (γ.t e')
      · exact hf (edge h.1) ⟨e, rfl, rfl⟩ ⟨e', rfl, rfl⟩ (edge h.2)
      · rw [γ.W_eq_zero _ _ h]
        refine γ'.W_eq_zero _ _ fun h' => h ?_
        rwa [Equiv.coe_fn_mk, (f _ _ ⟨e, rfl, rfl⟩).2.1, (f _ _ ⟨e, rfl, rfl⟩).2.2,
          (f _ _ ⟨e', rfl, rfl⟩).2.1, (f _ _ ⟨e', rfl, rfl⟩).2.2] at h'
  · rintro ⟨f, hs, ht, hW⟩
    exact ⟨fun v w => f.subtypeEquiv fun e => by rw [hs, ht], fun _ _ _ _ _ m n _ => hW m.1 n.1⟩

end Published2.Links.SubfactorConnection
