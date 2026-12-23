/-
Rooted spanning trees and potentials in graphs given by darts.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# Potentials along rooted trees

A graph is given by darts `D`, the reversal `mate` and the node `node d` at which a dart starts.
A rooted tree picks at every node other than the root a dart towards a node of smaller rank. A
function on darts has a potential along the tree, and an antisymmetric function supported on the
tree with vanishing sum at every node other than the root vanishes.

## Main results

* `CirclePattern.exists_rootedTree`: a connected graph has a rooted spanning tree.
* `CirclePattern.RootedTree.exists_potential`: potentials along the tree.
* `CirclePattern.RootedTree.eq_zero_of_supported`: peeling leaves.
* `CirclePattern.RootedTree.card_darts`: a tree on `n` nodes has `2 (n - 1)` darts.
-/

namespace CirclePattern

variable {D N : Type*} {mate : D → D} {node : D → N} {root : N}

/-- A choice, at every node other than the root, of a dart towards a node of smaller rank. -/
structure RootedTree (mate : D → D) (node : D → N) (root : N) where
  /-- The dart towards the root. -/
  parent : N → D
  /-- The distance from the root. -/
  rank : N → ℕ
  node_parent : ∀ n, n ≠ root → node (parent n) = n
  rank_parent : ∀ n, n ≠ root → rank (node (mate (parent n))) < rank n

/-- The nodes within `k` steps of the root along darts in `S`. -/
def layer (mate : D → D) (node : D → N) (S : Set D) (root : N) : ℕ → Set N
  | 0 => {root}
  | k + 1 => {n | ∃ d ∈ S, node d = n ∧ node (mate d) ∈ layer mate node S root k} ∪
      layer mate node S root k

/-- A graph connected along the darts of `S` has a rooted spanning tree of darts in `S`. -/
theorem exists_rootedTree [Nonempty D] (S : Set D)
    (hconn : ∀ n, Relation.ReflTransGen
      (fun m m' => ∃ d ∈ S, node d = m ∧ node (mate d) = m') n root) :
    ∃ P : RootedTree mate node root, ∀ n, n ≠ root → P.parent n ∈ S := by
  classical
  have hex : ∀ n, ∃ k, n ∈ layer mate node S root k := fun n => by
    induction hconn n using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head h _ ih =>
      obtain ⟨d, hd, hm, hm'⟩ := h
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, Or.inl ⟨d, hd, hm, hm'.symm ▸ hk⟩⟩
  have key : ∀ n, n ≠ root → ∃ d ∈ S, node d = n ∧
      Nat.find (hex (node (mate d))) < Nat.find (hex n) := fun n hn => by
    have hmem := Nat.find_spec (hex n)
    generalize hk : Nat.find (hex n) = k at hmem
    match k, hmem with
    | 0, h => exact absurd h hn
    | k + 1, Or.inl ⟨d, hd, hdn, hdk⟩ =>
      exact ⟨d, hd, hdn, (Nat.find_le hdk).trans_lt (Nat.lt_succ_self k)⟩
    | k + 1, Or.inr h => exact absurd (Nat.find_le h : Nat.find (hex n) ≤ k) (by omega)
  let par : N → D := fun n => if hn : n ≠ root then (key n hn).choose else Classical.arbitrary D
  have hpar : ∀ n, n ≠ root → par n ∈ S ∧ node (par n) = n ∧
      Nat.find (hex (node (mate (par n)))) < Nat.find (hex n) := fun n hn => by
    have := (key n hn).choose_spec
    simpa [par, hn] using this
  exact ⟨⟨par, fun n => Nat.find (hex n), fun n hn => (hpar n hn).2.1,
    fun n hn => (hpar n hn).2.2⟩, fun n hn => (hpar n hn).1⟩

namespace RootedTree

variable (P : RootedTree mate node root)

/-- Every function on darts has a potential along the darts of the tree. -/
theorem exists_potential {A : Type*} [AddCommGroup A] (x : D → A) :
    ∃ y : N → A, ∀ n, n ≠ root → x (P.parent n) = y (node (mate (P.parent n))) - y n := by
  classical
  let step : (n : N) → ((m : N) → P.rank m < P.rank n → A) → A := fun n rec =>
    if hn : n = root then 0
    else rec (node (mate (P.parent n))) (P.rank_parent n hn) - x (P.parent n)
  have hwf : WellFounded (InvImage (· < ·) P.rank : N → N → Prop) := InvImage.wf _ wellFounded_lt
  refine ⟨hwf.fix step, fun n hn => ?_⟩
  conv_rhs => rw [WellFounded.fix_eq hwf step n]
  simp only [step, dif_neg hn, sub_sub_cancel]

/-- An antisymmetric function supported on the darts of a tree whose sum at every node other
than the root vanishes is zero there. -/
theorem eq_zero_of_supported [Fintype D] [Finite N] [DecidableEq N]
    {A : Type*} [AddCommGroup A] {z : D → A} (hanti : ∀ d, z (mate d) = -z d)
    (hsupp : ∀ d, z d ≠ 0 → ∃ n, n ≠ root ∧ (d = P.parent n ∨ d = mate (P.parent n)))
    (hsum : ∀ n, n ≠ root → ∑ d with node d = n, z d = 0) : z = 0 := by
  classical
  cases nonempty_fintype N
  have hz : ∀ n, n ≠ root → z (P.parent n) = 0 := by
    by_contra h
    push Not at h
    obtain ⟨n₀, hn₀⟩ := h
    obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun n => n ≠ root ∧ z (P.parent n) ≠ 0) P.rank
      ⟨n₀, by simpa using hn₀⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn hmax
    refine hn.2 ?_
    rw [← hsum n hn.1, Finset.sum_eq_single (P.parent n)]
    · intro d hd hne
      by_contra hzd
      obtain ⟨m, hm, rfl | rfl⟩ := hsupp d hzd
      · rw [Finset.mem_filter, P.node_parent m hm] at hd
        exact hne (congrArg P.parent hd.2)
      · have hlt := P.rank_parent m hm
        rw [(Finset.mem_filter.1 hd).2] at hlt
        exact (hmax m ⟨hm, fun h0 => hzd (by rw [hanti, h0, neg_zero])⟩).not_gt hlt
    · intro h'
      exact absurd (by simp [P.node_parent n hn.1]) h'
  funext d
  by_contra h
  obtain ⟨n, hn, rfl | rfl⟩ := hsupp d h
  · exact h (hz n hn)
  · exact h (by rw [hanti, hz n hn, neg_zero]; rfl)

/-- The darts of a tree: those towards the root and their reverses. -/
def darts [Fintype N] [DecidableEq N] [DecidableEq D] : Finset D :=
  (Finset.univ.erase root).image P.parent ∪
    (Finset.univ.erase root).image fun n => mate (P.parent n)

/-- A tree on `n` nodes has `2 (n - 1)` darts. -/
theorem card_darts [Fintype N] [DecidableEq N] [DecidableEq D] (hinv : ∀ d, mate (mate d) = d) :
    P.darts.card = 2 * (Fintype.card N - 1) := by
  have hinj : Set.InjOn P.parent ↑(Finset.univ.erase root) := fun n hn m hm h => by
    simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hn hm
    rw [← P.node_parent n hn.2, h, P.node_parent m hm.2]
  have hinj' : Set.InjOn (fun n => mate (P.parent n)) ↑(Finset.univ.erase root) :=
    fun n hn m hm h => hinj hn hm (by simpa [hinv] using congrArg mate h)
  rw [darts, Finset.card_union_of_disjoint, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn hinj', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, two_mul]
  rw [Finset.disjoint_left]
  intro d hd hd'
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hd hd'
  obtain ⟨n, hn, rfl⟩ := hd
  obtain ⟨m, hm, hmn⟩ := hd'
  have h1 : node (mate (P.parent m)) = n := by rw [hmn, P.node_parent n hn]
  have h2 : node (mate (P.parent n)) = m := by rw [← hmn, hinv, P.node_parent m hm]
  have := P.rank_parent m hm
  have := P.rank_parent n hn
  rw [h1] at *
  rw [h2] at *
  omega

end RootedTree

end CirclePattern
