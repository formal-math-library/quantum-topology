/-
Translations of a tree and free abelian subgroups of rank two.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Int.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translations of a tree and free abelian subgroups of rank two

An element of a group acting on a tree that shifts a walk without backtracking along itself has no
nonzero power with a fixed vertex. So if it conjugates a nonzero power of an element fixing a
vertex to that power or to its inverse, the two generate a free abelian subgroup of rank two. And
an element commuting with a subgroup that fixes one vertex and no neighbour of it fixes the vertex:
such subgroups have their centralisers in the vertex group.

## Main results

* `SimpleGraph.IsTree.dist_eq_of_nonbacktracking`: walks without backtracking are geodesics.
* `SimpleGraph.IsTree.zpow_smul_ne_of_shift`: a shift of such a walk has no periodic vertex.
* `SimpleGraph.IsTree.exists_int_prod_of_shift`: cycles give free abelian subgroups of rank two.
* `SimpleGraph.IsTree.le_stabilizer_of_commute`: centralisers of subgroups without fixed edge.
* `SimpleGraph.IsTree.false_of_shift_of_cusps`, `SimpleGraph.IsTree.exists_cusp_le_stabilizer`:
  when every `ℤ × ℤ` is in a cusp, cycles are excluded and vertex groups inherit the property.
-/

open Function

namespace SimpleGraph.IsTree

variable {V : Type*} {T : SimpleGraph V}

/-- A vertex has at most one neighbour nearer to a given vertex. -/
theorem eq_of_dist_add_one (hT : T.IsTree) {u v v' w : V} (hv : T.Adj v w) (hv' : T.Adj v' w)
    (h : T.dist u v + 1 = T.dist u w) (h' : T.dist u v' + 1 = T.dist u w) : v = v' := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v'
  have hp' := (p.concat hv).isPath_of_length_eq_dist (by rw [Walk.length_concat, hp, h])
  have hq' := (q.concat hv').isPath_of_length_eq_dist (by rw [Walk.length_concat, hq, h'])
  have := congrArg Walk.penultimate ((hT.existsUnique_path u w).unique hp' hq')
  simpa using this

/-- A vertex other than the given one has a neighbour nearer to it. -/
theorem exists_dist_add_one (hT : T.IsTree) {u w : V} (h : w ≠ u) :
    ∃ v, T.Adj v w ∧ T.dist u v + 1 = T.dist u w := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist w u
  cases p with
  | nil => exact absurd rfl h
  | cons hadj q =>
    refine ⟨_, hadj.symm, ?_⟩
    rw [Walk.length_cons, T.dist_comm] at hp
    have h₁ := T.dist_le q
    rw [T.dist_comm] at h₁
    have h₂ := hT.connected.dist_triangle (u := u) (v := q.getVert 0) (w := w)
    rw [Walk.getVert_zero, dist_eq_one_iff_adj.2 hadj.symm] at h₂
    omega

/-- A walk without backtracking in a tree is a geodesic. -/
theorem dist_eq_of_nonbacktracking (hT : T.IsTree) (e : ℕ → V)
    (hadj : ∀ i, T.Adj (e i) (e (i + 1))) (hne : ∀ i, e (i + 2) ≠ e i) :
    ∀ L, T.dist (e 0) (e L) = L := by
  suffices H : ∀ L, T.dist (e 0) (e L) = L ∧ T.dist (e 0) (e (L + 1)) = L + 1 from
    fun L => (H L).1
  intro L
  induction L with
  | zero => exact ⟨dist_self, dist_eq_one_iff_adj.2 (hadj 0)⟩
  | succ L ih =>
    refine ⟨ih.2, ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj (e 0) (hadj (L + 1)) with h | h
    · exact absurd (hT.eq_of_dist_add_one (hadj (L + 1)).symm (hadj L) h.symm
        (by rw [ih.1, ih.2])) (hne L)
    · rw [h, ih.2]

variable {G : Type*} [Group G] [MulAction G V]

/-- An action by automorphisms of the tree keeps distances. -/
theorem dist_smul (hT : T.IsTree) (hact : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y))
    (g : G) (x y : V) : T.dist (g • x) (g • y) = T.dist x y := by
  have hle : ∀ (g : G) x y, T.dist (g • x) (g • y) ≤ T.dist x y := fun g x y => by
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x y
    let f : T →g T := ⟨(g • ·), hact g⟩
    exact hp ▸ (T.dist_le (p.map f)).trans (Walk.length_map ..).le
  refine le_antisymm (hle g x y) ?_
  simpa using hle g⁻¹ (g • x) (g • y)

/-- An element that shifts a walk without backtracking has no nonzero power with a fixed
vertex. -/
theorem zpow_smul_ne_of_shift (hT : T.IsTree)
    (hact : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y)) {g : G} (e : ℕ → V)
    (hadj : ∀ i, T.Adj (e i) (e (i + 1))) (hne : ∀ i, e (i + 2) ≠ e i) {n : ℕ} (hn : n ≠ 0)
    (hshift : ∀ i, g • e i = e (i + n)) {m : ℤ} (hm : m ≠ 0) (v : V) : g ^ m • v ≠ v := by
  intro hv
  have hv' : g ^ m.natAbs • v = v := by
    rcases m.natAbs_eq with h | h
    · rwa [h, zpow_natCast] at hv
    · rw [h, zpow_neg, zpow_natCast, inv_smul_eq_iff] at hv
      exact hv.symm
  have hpow : ∀ k i, g ^ k • e i = e (i + k * n) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro i; rw [pow_succ', mul_smul, ih, hshift]; ring_nf
  set d := T.dist (e 0) v
  set N := m.natAbs * (2 * d + 1)
  have hN : g ^ N • v = v := by
    rw [show g ^ N = (g ^ m.natAbs) ^ (2 * d + 1) from pow_mul ..]
    exact MulAction.mem_stabilizer_iff.1
      (pow_mem (show g ^ m.natAbs ∈ MulAction.stabilizer G v from hv') _)
  have h := hT.connected.dist_triangle (u := e 0) (v := v) (w := g ^ N • e 0)
  nth_rw 2 [← hN] at h
  rw [hT.dist_smul hact, T.dist_comm (u := v), hpow, zero_add,
    hT.dist_eq_of_nonbacktracking e hadj hne] at h
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.2 hm
  have h2 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn
  have h3 : 2 * d + 1 ≤ N * n :=
    (Nat.le_mul_of_pos_left _ h1).trans (Nat.le_mul_of_pos_right _ h2)
  omega

/-- **Cycles give free abelian subgroups of rank two.** If an element without periodic vertex
conjugates a nonzero power of an element `k` of infinite order that fixes a vertex to that power
or to its inverse, then that power and the square of the element span `ℤ × ℤ`. -/
theorem exists_int_prod_of_shift {g k : G} {x : V} (hg : ∀ m : ℤ, m ≠ 0 → g ^ m • x ≠ x)
    (hk : k • x = x) (hord : ∀ m : ℤ, m ≠ 0 → k ^ m ≠ 1) {a : ℤ} (ha : a ≠ 0)
    (hconj : g * k ^ a * g⁻¹ = k ^ a ∨ g * k ^ a * g⁻¹ = k ^ (-a)) :
    ∃ f : Multiplicative (ℤ × ℤ) →* G, Injective f ∧
      f (Multiplicative.ofAdd (1, 0)) = k ^ a ∧ f (Multiplicative.ofAdd (0, 1)) = g ^ 2 := by
  have hcomm : Commute (k ^ a) (g ^ 2) := by
    have h2 : g ^ 2 * k ^ a * (g ^ 2)⁻¹ = k ^ a := by
      have e : g ^ 2 * k ^ a * (g ^ 2)⁻¹ = g * (g * k ^ a * g⁻¹) * g⁻¹ := by
        simp only [pow_two, mul_inv_rev, mul_assoc]
      rcases hconj with h | h
      · rw [e, h, h]
      · rw [e, h, zpow_neg, ← conj_inv, h, zpow_neg, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm
  let f : Multiplicative (ℤ × ℤ) →* G :=
    { toFun := fun p => (k ^ a) ^ p.toAdd.1 * (g ^ 2) ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, mul_assoc, ← mul_assoc ((k ^ a) ^ q.toAdd.1),
          (hcomm.zpow_zpow q.toAdd.1 p.toAdd.2).eq, mul_assoc] }
  refine ⟨f, (injective_iff_map_eq_one f).2 fun p hp => ?_, by simp [f], by simp [f]⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective p
  change (k ^ a) ^ i * (g ^ 2) ^ j = 1 at hp
  have hj : j = 0 := by
    by_contra hj
    refine hg (2 * j) (by omega) ?_
    rw [zpow_mul, zpow_ofNat, eq_inv_of_mul_eq_one_right hp]
    exact inv_mem (zpow_mem (zpow_mem (show k ∈ MulAction.stabilizer G x from hk) _) _)
  subst hj
  rw [zpow_zero, mul_one, ← zpow_mul] at hp
  have hi : i = 0 := by
    by_contra hi
    exact hord _ (mul_ne_zero ha hi) hp
  subst hi
  rfl

/-- An element commuting with a subgroup that fixes a vertex and fixes none of its neighbours
fixes that vertex. -/
theorem le_stabilizer_of_commute (hT : T.IsTree)
    (hact : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y)) {x : V} {H K : Subgroup G}
    (hH : H ≤ MulAction.stabilizer G x)
    (hedge : ∀ y, T.Adj x y → ¬ H ≤ MulAction.stabilizer G y)
    (hcomm : ∀ c ∈ K, ∀ h ∈ H, Commute c h) : K ≤ MulAction.stabilizer G x := by
  intro c hc
  by_contra hcx
  obtain ⟨y, hy, hd⟩ := hT.exists_dist_add_one (u := c • x) (w := x) (Ne.symm hcx)
  refine hedge y hy.symm fun h hh => ?_
  have hhx : h • x = x := hH hh
  have hhcx : h • c • x = c • x := by rw [← mul_smul, ← (hcomm c hc h hh).eq, mul_smul, hhx]
  refine hT.eq_of_dist_add_one (u := c • x) (w := x) ?_ hy ?_ hd
  · simpa [hhx] using hact h hy
  · calc T.dist (c • x) (h • y) + 1 = T.dist (h • c • x) (h • y) + 1 := by rw [hhcx]
      _ = T.dist (c • x) x := by rw [hT.dist_smul hact, hd]

variable {P : Set (Subgroup G)}

/-- If every free abelian subgroup of rank two lies in one of a family of subgroups, none of
which holds a nonzero power of `k`, then no shift of a walk conjugates a nonzero power of `k` to
that power or its inverse. -/
theorem false_of_shift_of_cusps
    (hP : ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f → ∃ K ∈ P, f.range ≤ K)
    {g k : G} {x : V} (hg : ∀ m : ℤ, m ≠ 0 → g ^ m • x ≠ x) (hk : k • x = x)
    (hord : ∀ m : ℤ, m ≠ 0 → k ^ m ≠ 1)
    (hkP : ∀ K ∈ P, ∀ m : ℤ, m ≠ 0 → k ^ m ∉ K) {a : ℤ} (ha : a ≠ 0)
    (hconj : g * k ^ a * g⁻¹ = k ^ a ∨ g * k ^ a * g⁻¹ = k ^ (-a)) : False := by
  obtain ⟨f, hf, hfa, -⟩ := exists_int_prod_of_shift hg hk hord ha hconj
  obtain ⟨K, hK, hle⟩ := hP f hf
  exact hkP K hK a ha (hle ⟨_, hfa⟩)

/-- When no edge group holds a free abelian subgroup of rank two and every such subgroup lies in
one of a family of abelian subgroups, those of a vertex group lie in the members of the family
contained in that vertex group. -/
theorem exists_cusp_le_stabilizer (hT : T.IsTree)
    (hact : ∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y))
    (hP : ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f → ∃ K ∈ P, f.range ≤ K)
    (hcomm : ∀ K ∈ P, ∀ a ∈ K, ∀ b ∈ K, Commute a b)
    (hedge : ∀ x y, T.Adj x y → ∀ f : Multiplicative (ℤ × ℤ) →* G, Injective f →
      ¬ f.range ≤ MulAction.stabilizer G x ⊓ MulAction.stabilizer G y)
    {x : V} {f : Multiplicative (ℤ × ℤ) →* G} (hf : Injective f)
    (hx : f.range ≤ MulAction.stabilizer G x) :
    ∃ K ∈ P, K ≤ MulAction.stabilizer G x ∧ f.range ≤ K := by
  obtain ⟨K, hK, hle⟩ := hP f hf
  exact ⟨K, hK, hT.le_stabilizer_of_commute hact hx
    (fun y hy h => hedge x y hy f hf (le_inf hx h))
    (fun c hc h hh => hcomm K hK c hc h (hle hh)), hle⟩

end SimpleGraph.IsTree
