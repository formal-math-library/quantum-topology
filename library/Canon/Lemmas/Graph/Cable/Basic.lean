import Canon.Lemmas.Graph.Classed.Basic
import Canon.Lemmas.JonesCounting.DartTables
import Canon.LinkPoly.Jones

/-!
# The cable graphs of the code of a link diagram

The cable graph of a four-valent map has the darts of the map as vertices, an edge for every
arc and, around every crossing, the four corner edges from a dart to the next one: it is the
cubic graph obtained by truncating the map. With suitable weights of the edges, its Potts sum
with `q` colours is the state sum of the map with loop value `q - 1`. This file holds the
definitions for the two cables that carry the Jones state sum with loop value `3` to Potts sums
with `4` and with `3` colours.

* `Graph.Cable.graph`: the cable graph of a map on numbered darts, with classes of edges.
* `Graph.Cable.graph₂`: the cable graph of the medial map of a cable graph.
* `Graph.Cable.ofCode`, `Graph.Cable.ofCode₂`: the two cables of the code of a diagram.
* `Graph.Cable.weight`, `Graph.Cable.weight₂`, `Graph.Cable.kappa`, `Graph.Cable.mono`: the
  weights of the classes and the factors between the sums.
-/

namespace Graph.Cable

open Diagram

/-! ### The cable graph of a four-valent map on numbered darts -/

/-- The cable graph of a four-valent map given on `N` numbered darts by the pairing `ε` of the
darts by the arcs and the rotation `ρ` about the crossings: its vertices are the darts, its
edges are one edge of the class `c₀` for each arc, listed at its smaller end, and, for each
dart `d`, the corner edge from `d` to `ρ d`, of the class `cl d`. -/
def graph {N r : ℕ} (ε ρ : Fin N → Fin N) (c₀ : Fin r) (cl : Fin N → Fin r) : Classed r :=
  ⟨N, (((List.finRange N).filter fun d => d < ε d).map fun d => ((d, ε d), c₀)) ++
    (List.finRange N).map fun d => ((d, ρ d), cl d)⟩

/-- A cable graph on `N` darts has at most `2 * N` edges. -/
theorem length_graph_le {N r : ℕ} (ε ρ : Fin N → Fin N) (c₀ : Fin r) (cl : Fin N → Fin r) :
    (graph ε ρ c₀ cl).2.length ≤ 2 * N := by
  have h := List.length_filter_le (fun d => decide (d < ε d)) (List.finRange N)
  rw [List.length_finRange] at h
  simp only [graph, List.length_append, List.length_map, List.length_finRange]
  omega

/-- The flip of the truncation of a map with pairing `ε`, rotation `ρ` and inverse rotation
`ρ'`: the dart `(d, 0)` is the end of the arc at `d`, the dart `(d, 1)` the end at `d` of the
corner edge from `d` to `ρ d`, the dart `(d, 2)` the end at `d` of the corner edge from `ρ' d`
to `d`. -/
def truncFlip {N : ℕ} (ε ρ ρ' : Fin N → Fin N) (y : Fin N × Fin 3) : Fin N × Fin 3 :=
  if y.2 = 0 then (ε y.1, 0) else if y.2 = 1 then (ρ y.1, 2) else (ρ' y.1, 1)

/-- The pairing of the medial map of the truncation, on the corners `((d, t), s)`: the corner
after the dart `(d, t)`, with `s = true`, is paired with the corner before the next dart
`(d, t + 1)` at the same vertex. -/
def medFlip {N : ℕ} (h : (Fin N × Fin 3) × Bool) : (Fin N × Fin 3) × Bool :=
  if h.2 then ((h.1.1, h.1.2 + 1), false) else ((h.1.1, h.1.2 + 2), true)

/-- The rotation of the medial map of a map with flip `α`, about the middle of an edge: from
the corner after a dart `y` to the corner before `y`, then to the corner after `α y`. -/
def medRot {Y : Type*} (α : Y → Y) (h : Y × Bool) : Y × Bool :=
  if h.2 then (h.1, false) else (α h.1, true)

/-- The numbering `2 * (3 * d + t) + s` of the corners `((d, t), s)`, with `s = 1` for
`true`. -/
def cornerEquiv (N : ℕ) : (Fin N × Fin 3) × Bool ≃ Fin (N * 3 * 2) :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

/-- The class in the second cable of a corner edge that is not the first of its kind at its
crossing: `2 + 2 * k` for the pair along an edge of class `k` (`s = false`), `3 + 2 * k` for
the pair across it (`s = true`). -/
def secondClass (k : Fin 5) (s : Bool) : Fin 12 :=
  ⟨(if s then 3 else 2) + 2 * k.val, by split <;> omega⟩

/-- The second cable: the cable graph of the medial map of the cable graph of a four-valent
map `(ε, ρ, ρ')` whose edges have the classes `0` (arcs) and `cl d` (corner edge from `d`).
Its vertices are the `6 * N` corners. A crossing of the medial map is an edge of the first
cable; at the smaller dart `y` of the edge (`y` before `truncFlip y` in the numbering
`3 * d + t`) both corner edges have the class `1`, at the other dart they have the classes
`secondClass k s`, where `k` is the class of the edge. -/
def graph₂ {N : ℕ} (ε ρ ρ' : Fin N → Fin N) (cl : Fin N → Fin 5) : Classed 12 :=
  graph (fun i => cornerEquiv N (medFlip ((cornerEquiv N).symm i)))
    (fun i => cornerEquiv N (medRot (truncFlip ε ρ ρ') ((cornerEquiv N).symm i))) 0
    fun i =>
      if finProdFinEquiv ((cornerEquiv N).symm i).1 <
          finProdFinEquiv (truncFlip ε ρ ρ' ((cornerEquiv N).symm i).1) then 1
      else secondClass (if ((cornerEquiv N).symm i).1.2 = 0 then 0
        else if ((cornerEquiv N).symm i).1.2 = 1 then cl ((cornerEquiv N).symm i).1.1
        else cl (ρ' ((cornerEquiv N).symm i).1.1)) ((cornerEquiv N).symm i).2

/-! ### The two cables of the code of a diagram -/

/-- The arcs of a diagram on the numbers of its darts. -/
noncomputable def edgeFin (D : PD) (i : Fin (4 * D.numCrossings)) : Fin (4 * D.numCrossings) :=
  D.dartEquiv (D.edge (D.dartEquiv.symm i))

/-- The quarter turn about the crossings on the numbers of the darts. -/
noncomputable def rotFin (D : PD) (i : Fin (4 * D.numCrossings)) : Fin (4 * D.numCrossings) :=
  D.dartEquiv (D.rotPerm (D.dartEquiv.symm i))

/-- The quarter turn back about the crossings on the numbers of the darts. -/
noncomputable def rotInvFin (D : PD) (i : Fin (4 * D.numCrossings)) :
    Fin (4 * D.numCrossings) :=
  D.dartEquiv (D.rotPerm.symm (D.dartEquiv.symm i))

/-- The class of the corner edge from the dart with the number `d` to the next dart around its
crossing: `1`, `2` for the two corner edges that the `A`-smoothing keeps (`o = false`: the dart
is on the under strand), `3`, `4` for the two that the `B`-smoothing keeps (`o = true`: the
dart is on the over strand); the first of each kind is the one that ends at the dart `0` of
the crossing. -/
def cornerClass (o : Bool) (d : ℕ) : Fin 5 :=
  if o then (if d % 4 = 0 ∨ d % 4 = 3 then 3 else 4)
  else (if d % 4 = 0 ∨ d % 4 = 3 then 1 else 2)

/-- The class of the corner edge from a dart of a diagram, on the numbers of the darts. -/
noncomputable def classFin (D : PD) (i : Fin (4 * D.numCrossings)) : Fin 5 :=
  cornerClass (D.isOver (D.dartEquiv.symm i)) i

/-- The first cable of the code of a diagram with `n` crossings: the cubic graph on the `4 * n`
darts with an edge of class `0` for each arc and the four corner edges around each crossing. -/
noncomputable def ofCode (D : PD) : Classed 5 :=
  graph (edgeFin D) (rotFin D) 0 (classFin D)

/-- The second cable of the code of a diagram with `n` crossings, on `24 * n` vertices: the
cable graph of the medial map of the first cable. -/
noncomputable def ofCode₂ (D : PD) : Classed 12 :=
  graph₂ (edgeFin D) (rotFin D) (rotInvFin D) (classFin D)

/-! ### The weights -/

section Weights

variable {M : Type*} [Field M]

/-- The weights of the five classes of the first cable at `t ^ (1 / 2) = x`, where
`x ^ 2 + 3 * x + 1 = 0`: `-4` on the arcs, `1` and `(x + 2) / 3` on the corner edges of the
`A`-smoothing, `1` and `x * (x + 2) / 3` on those of the `B`-smoothing. -/
def weight (x : M) (c : Fin 5) : M :=
  ![-4, 1, (x + 2) / 3, 1, x * (x + 2) / 3] c

/-- The weights of the twelve classes of the second cable: `-3` on the arcs of the medial map,
`1` on the first corner edges, and for an edge of weight `w` of the first cable `-(w + 2) / 6`
on the second corner edge along it and `-(w + 2) / (3 * w)` on the second corner edge across
it. -/
def weight₂ (x : M) (c : Fin 12) : M :=
  if c.val = 0 then -3 else if c.val = 1 then 1
  else if c.val % 2 = 0 then -(weight x (Fin.ofNat 5 ((c.val - 2) / 2)) + 2) / 6
  else -(weight x (Fin.ofNat 5 ((c.val - 3) / 2)) + 2) /
    (3 * weight x (Fin.ofNat 5 ((c.val - 3) / 2)))

theorem weight₂_zero (x : M) : weight₂ x 0 = -3 := rfl

theorem weight₂_one (x : M) : weight₂ x 1 = 1 := rfl

/-- The weight of the second corner edge along an edge of class `k` of the first cable. -/
theorem weight₂_secondClass_false (x : M) (k : Fin 5) :
    weight₂ x (secondClass k false) = -(weight x k + 2) / 6 := by
  fin_cases k <;> rfl

/-- The weight of the second corner edge across an edge of class `k` of the first cable. -/
theorem weight₂_secondClass_true (x : M) (k : Fin 5) :
    weight₂ x (secondClass k true) = -(weight x k + 2) / (3 * weight x k) := by
  fin_cases k <;> rfl

/-- The constant of the second cable: the Potts sum with three colours of the second cable of
a code with `n` crossings is its `n`-th power times the Potts sum with four colours of the
first cable. -/
def kappa (x : M) : M :=
  3 ^ 12 / 16 * weight₂ x 3 ^ 2 * weight₂ x 5 * weight₂ x 7 * weight₂ x 9 * weight₂ x 11

/-- The factor of the first cable that does not depend on the graph: the monomial of the Jones
state sum of an oriented diagram at `t ^ (1 / 2) = x`, the loop value `3` for each component
without crossings, and the constant `((-4) ^ 2 * weight x 2)⁻¹` for each crossing. -/
noncomputable def mono (x : Mˣ) (D : PD) (o : D.Orientation) : M :=
  (-1) ^ D.numCrossings * (x : M) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
    ((x⁻¹ : Mˣ) : M) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
      3 ^ D.loops * 3⁻¹ * (16 * weight (x : M) 2)⁻¹ ^ D.numCrossings

end Weights

end Graph.Cable
