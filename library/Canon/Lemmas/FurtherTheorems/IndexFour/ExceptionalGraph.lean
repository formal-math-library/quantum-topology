import Canon.Lemmas.PrincipalGraph.Walks
import Canon.Lemmas.Subfactor.ADE.ArmGraph
import Canon.Lemmas.Subfactor.ADE.CriticalCount

/-!
# The extended diagrams `E₆`, `E₇` and `E₈` as string graphs

The extended diagrams of type `E` have an eigenvector of natural numbers with eigenvalue `2`. With
it they are string graphs, and the imaginary unit is the scalar of a connection on them.

## Main definitions

* `FurtherTheorems.IndexFour.ArmWeight`: an eigenvector of natural numbers with eigenvalue `2` on a
  tree with three arms.
* `FurtherTheorems.IndexFour.ArmWeight.graph`, `ArmWeight.epsilon`, `ArmWeight.height`.
* `FurtherTheorems.IndexFour.weightE6`, `weightE7`, `weightE8`: the eigenvectors.
-/

open Subfactor
open scoped ComplexConjugate

namespace FurtherTheorems.IndexFour

/-- An eigenvector of natural numbers with eigenvalue `2` on the tree with arms of `p`, `q` and `r`
edges. -/
structure ArmWeight (p q r : ℕ) where
  /-- The weight of a vertex. -/
  μ : ℕ → ℕ
  /-- The weights are positive. -/
  pos : ∀ i < p + q + r + 1, 0 < μ i
  /-- The weights of the neighbours of a vertex add up to twice its own weight. -/
  sum : ∀ i < p + q + r + 1, ∑ b ∈ Finset.range (p + q + r + 1),
    (if ArmRel p q i b then μ b else 0) = 2 * μ i

/-- The eigenvector of the extended diagram of `E₆`. -/
def weightE6 : ArmWeight 2 2 2 where
  μ i := [1, 2, 3, 2, 1, 2, 1].getD i 0
  pos := by decide
  sum := by decide

/-- The eigenvector of the extended diagram of `E₇`. -/
def weightE7 : ArmWeight 3 3 1 where
  μ i := [1, 2, 3, 4, 3, 2, 1, 2].getD i 0
  pos := by decide
  sum := by decide

/-- The eigenvector of the extended diagram of `E₈`. -/
def weightE8 : ArmWeight 5 2 1 where
  μ i := [1, 2, 3, 4, 5, 6, 4, 2, 3].getD i 0
  pos := by decide
  sum := by decide

namespace ArmWeight

variable {p q r : ℕ} (A : ArmWeight p q r)

/-- The tree as a string graph, with the even heights as initial class. -/
@[reducible] noncomputable def graph : StringGraph where
  V := Fin (p + q + r + 1)
  adj a b := ArmRel p q a.val b.val
  adj_symm h := h.symm
  start a := Even (armHeight p q a.val)
  start_iff_not h := by
    rcases h.step with e | e <;> rw [e, Nat.even_add_one]
    tauto
  μ a := A.μ a.val
  μ_pos a := Nat.cast_pos.2 (A.pos a.val a.isLt)
  β := 2
  β_pos := two_pos
  sum_μ a := by
    rw [Fin.sum_univ_eq_sum_range (fun b => if ArmRel p q a.val b then (A.μ b : ℝ) else 0)]
    have h := A.sum a.val a.isLt
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    exact h'

/-- The tree with three arms is connected. -/
theorem isConnected : A.graph.IsConnected := by
  suffices h : ∀ m, ∀ a : A.graph.V, a.val = m →
      Relation.ReflTransGen A.graph.adj ⟨0, by omega⟩ a by
    intro a b
    have hsymm : ∀ {c e}, Relation.ReflTransGen A.graph.adj c e →
        Relation.ReflTransGen A.graph.adj e c := fun h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact ih.head (A.graph.adj_symm hbc)
    exact (hsymm (h _ a rfl)).trans (h _ b rfl)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a ha
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext (ha.trans h0)]
    · have hlt := a.isLt
      let b : A.graph.V :=
        ⟨if a.val = p + q + 1 then p else a.val - 1, by split_ifs <;> omega⟩
      have hb : b.val < m ∧ ArmRel p q b.val a.val := by
        simp only [b]
        unfold ArmRel
        split_ifs <;> omega
      exact (ih b.val hb.1 b rfl).tail hb.2

/-- The imaginary unit is the scalar of a connection on the tree. -/
noncomputable def epsilon : A.graph.EpsilonData where
  ε := Complex.I
  conj_eq := by rw [Complex.conj_I, Complex.inv_I]
  ne_zero := Complex.I_ne_zero
  rel := by
    rw [Complex.inv_I, neg_sq, Complex.I_sq]
    push_cast
    norm_num

/-- The height from the first vertex is injective below `k` when no two vertices below `k` are on
different arms. -/
noncomputable def height (k : ℕ) (hk : k ≤ p + 1) :
    StringGraph.HeightData A.graph ⟨0, by omega⟩ k where
  ht a := armHeight p q a.val
  eq_zero_iff a := by
    have := a.isLt
    simp only [Fin.ext_iff]
    unfold armHeight
    split_ifs <;> omega
  step h := h.step
  inj {a b} h hlt := Fin.ext (by
    have := a.isLt
    have := b.isLt
    unfold armHeight at h hlt
    split_ifs at h hlt <;> omega)

/-- The initial class is not empty. -/
theorem nonempty_start : Nonempty {v // A.graph.start v} :=
  ⟨⟨⟨0, by omega⟩, by simp [armHeight]⟩⟩

/-- The powers of the adjacency matrix count the closed walks of the tree. -/
theorem adjMatrix_pow_eq_walkCount (j : ℕ) :
    (A.graph.adjMatrix ^ j) ⟨0, by omega⟩ ⟨0, by omega⟩ =
      (PointedGraph.threeArmTree p q r).walkCount j (PointedGraph.threeArmTree p q r).base := by
  have h : (A.graph.adjMatrix : Matrix (Fin (p + q + r + 1)) (Fin (p + q + r + 1)) ℕ) =
      Matrix.of (PointedGraph.threeArmTree p q r).adj := by
    ext a b
    rw [StringGraph.adjMatrix, Matrix.of_apply, Matrix.of_apply, threeArmTree_adj]
  rw [PointedGraph.walkCount_eq_pow]
  exact congrFun (congrFun (congrArg (· ^ j) h) _) _

end ArmWeight

end FurtherTheorems.IndexFour
