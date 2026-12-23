/-
The nodes of a lattice of the half space that is split along an integer vector.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.Lattice

/-!
# The nodes of a lattice split along an integer vector

The node of a cubic edge and the ends at a node are computed from the integer components along
the splitting.

## Main results

* `HigherFusion.WalkerWang.nodeOf_latticeAlong`: the node of a cubic edge.
* `HigherFusion.WalkerWang.ends_latticeAlong`: the ends at a node.
* `HigherFusion.WalkerWang.leaves_latticeAlong`: which ends leave their node.
-/

namespace HigherFusion.WalkerWang

/-- The vector of an end of a lattice split along the integer vector `f`. -/
def intEndVec (f : Fin 3 → ℤ) : End → Fin 3 → ℤ
  | Sum.inl d => axisVec d
  | Sum.inr s => fun i => if s then f i else -f i

/-- The component of the vector of an end along `f`. -/
def intWeight (f : Fin 3 → ℤ) (e : End) : ℤ :=
  intEndVec f e 0 * f 0 + intEndVec f e 1 * f 1 + intEndVec f e 2 * f 2

/-- The number of nodes of a vertex that lies on the boundary plane when `onPlane`. -/
def nodeTotal (onPlane : Bool) : ℕ := if onPlane then 3 else 4

/-- The node of a cubic edge, from the integer components along `f`. -/
def intNodeOf (f : Fin 3 → ℤ) (onPlane : Bool) (d : Fin 3 × Bool) : ℕ :=
  min ((Finset.univ.filter fun d' : Fin 3 × Bool =>
    ¬(d' = (2, false) ∧ onPlane = true) ∧
      intWeight f (Sum.inl d') < intWeight f (Sum.inl d)).card - 1) (nodeTotal onPlane - 1)

/-- The ends at the node number `q` of a vertex. -/
def intEnds (f : Fin 3 → ℤ) (onPlane : Bool) (q : ℕ) : Finset End :=
  Finset.univ.filter fun e => (match e with
    | Sum.inl d => decide (¬(d = (2, false) ∧ onPlane = true) ∧ intNodeOf f onPlane d = q)
    | Sum.inr true => decide (q + 1 < nodeTotal onPlane)
    | Sum.inr false => decide (0 < q)) = true

variable (f : Fin 3 → ℤ) (a b : ℤ) (h : IsGoodDirection f a b)

/-- The vector of an end. -/
theorem endVec_latticeAlong (e : End) :
    (latticeAlong f a b h).endVec e = fun i => (intEndVec f e i : ℝ) := by
  funext i
  rcases e with d | s
  · rfl
  · cases s <;> simp [HalfSpaceLattice.endVec, intEndVec, latticeAlong]

/-- The component of an end along `f`. -/
theorem endVec_dot_latticeAlong (e : End) :
    ∑ i, (latticeAlong f a b h).endVec e i * (latticeAlong f a b h).f i =
      (intWeight f e : ℝ) := by
  simp only [endVec_latticeAlong, Fin.sum_univ_three, intWeight]
  simp [latticeAlong]

/-- An end leaves its node when it points forwards along `f`. -/
theorem leaves_latticeAlong (e : End) :
    (latticeAlong f a b h).leaves e = decide (0 < intWeight f e) := by
  rw [HalfSpaceLattice.leaves, endVec_dot_latticeAlong]
  simp [Int.cast_pos]

/-- The number of nodes of a vertex. -/
theorem nodeTotal_eq (p : Point) : nodeTotal (decide (p.2.2 = 0)) = nodeCount p := by
  simp [nodeTotal, nodeCount]

/-- The node of a cubic edge. -/
theorem nodeOf_latticeAlong (p : Point) (d : Fin 3 × Bool) :
    ((latticeAlong f a b h).nodeOf p d : ℕ) = intNodeOf f (decide (p.2.2 = 0)) d := by
  simp only [HalfSpaceLattice.nodeOf, endVec_dot_latticeAlong, Int.cast_lt, intNodeOf,
    HalfSpaceLattice.HasAxis, decide_eq_true_eq, nodeTotal_eq]

/-- The ends at a node. -/
theorem ends_latticeAlong (x : Node) :
    (latticeAlong f a b h).ends x = intEnds f (decide (x.1.2.2 = 0)) x.2 := by
  ext e
  simp only [HalfSpaceLattice.ends, intEnds, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases e with d | s
  · simp only [HalfSpaceLattice.IsEndAt, HalfSpaceLattice.HasAxis, Fin.ext_iff, nodeOf_latticeAlong,
      decide_eq_true_eq]
  · cases s <;> simp [HalfSpaceLattice.IsEndAt, nodeTotal_eq]

end HigherFusion.WalkerWang
