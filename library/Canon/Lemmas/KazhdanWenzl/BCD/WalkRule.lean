/-
Walk rules: the graphs of the tensor products with the vector object, with their eigenvalues.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.Cofinite

/-!
# Walk rules for the towers of orthogonal and symplectic type

The induction along a tower needs a graded graph with nonzero weights and, on each edge, the
eigenvalue of the Jucys–Murphy element, subject to the recursion of the generating functions
and to the exchange of two ascending steps. For the categories of Tuba and Wenzl the vertices
are the Young diagrams of the label set and the edges add or remove one box.

## Main definitions

* `TubaWenzl.WalkRule`: these graphs, with `WalkRule.gen`, the generating function at a vertex.
-/

namespace TubaWenzl

open Filter

variable {k : Type*} [Field k]

/-- The graph of the tensor products with the generating object, as seen by the induction along
a tower with the parameters `P`. -/
structure WalkRule (P : Param k) where
  /-- The vertices. -/
  V : Type
  /-- The neighbours of a vertex. -/
  nbr : V → Finset V
  /-- The root. -/
  root : V
  /-- The number of strands at which a vertex first occurs. -/
  deg : V → ℕ
  /-- The weight of a vertex: its dimension. -/
  D : V → k
  /-- The eigenvalue of a step. -/
  val : V → V → k
  mem_nbr_symm : ∀ {a b}, b ∈ nbr a → a ∈ nbr b
  deg_nbr : ∀ {a b}, b ∈ nbr a → deg b = deg a + 1 ∨ deg a = deg b + 1
  deg_root : deg root = 0
  eq_root_of_deg : ∀ {a}, deg a = 0 → a = root
  exists_lower : ∀ {a}, a ≠ root → ∃ b ∈ nbr a, deg b + 1 = deg a
  D_ne : ∀ a, D a ≠ 0
  D_root : D root = 1
  sum_D : ∀ a, ∑ b ∈ nbr a, D b = P.d * D a
  val_root : ∀ {a}, a ∈ nbr root → val root a = 0
  one_add_ne : ∀ {a b}, b ∈ nbr a → 1 + P.eta * val a b ≠ 0
  val_back : ∀ {a b}, b ∈ nbr a → val b a = P.conj (val a b)
  /-- Two ascending steps from one vertex have different eigenvalues. -/
  val_injOn : ∀ {a b c}, b ∈ nbr a → c ∈ nbr a → deg b = deg a + 1 → deg c = deg a + 1 →
    val a b = val a c → b = c
  /-- The recursion of the generating functions along an edge. -/
  recursion : ∀ {a b}, b ∈ nbr a → ∀ᶠ u : k in cofinite,
    (∑ c ∈ nbr b, D c / (D b * (u - val b c))) + P.shift u =
      ((∑ c ∈ nbr a, D c / (D a * (u - val a c))) + P.shift u) * P.factor (val a b) u
  /-- Two successive ascending steps have different eigenvalues. -/
  step : ∀ {a b c}, b ∈ nbr a → c ∈ nbr b → deg b = deg a + 1 → deg c = deg b + 1 →
    val a b ≠ val b c
  /-- If these are not the eigenvalues of adjacent boxes, the two steps can be exchanged. -/
  swap : ∀ {a b c}, b ∈ nbr a → c ∈ nbr b → deg b = deg a + 1 → deg c = deg b + 1 →
    ¬ P.Adjacent (val a b) (val b c) →
    ∃ b', b' ∈ nbr a ∧ c ∈ nbr b' ∧ deg b' = deg a + 1 ∧ val a b' = val b c ∧
      val b' c = val a b
  /-- Two different vertices below a vertex are the middles of two exchanged walks. -/
  diamond : ∀ {b b' c}, c ∈ nbr b → c ∈ nbr b' → deg c = deg b + 1 → deg c = deg b' + 1 →
    b ≠ b' → ∃ a, b ∈ nbr a ∧ b' ∈ nbr a ∧ deg b = deg a + 1 ∧
      val a b' = val b c ∧ val a b = val b' c ∧ ¬ P.Adjacent (val a b) (val b c)

namespace WalkRule

variable {P : Param k} (Γ : WalkRule P)

/-- The generating function of the weights around a vertex. -/
def gen (a : Γ.V) (u : k) : k :=
  ∑ c ∈ Γ.nbr a, Γ.D c / (Γ.D a * (u - Γ.val a c))

end WalkRule

end TubaWenzl
