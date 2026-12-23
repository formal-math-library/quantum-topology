/-
Walks and distances in Cayley graphs.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith

/-!
# Walks and distances in Cayley graphs

* A Cayley graph for a generating set is connected, and left translations preserve it.
* Powers of a generator give straight walks.
* A function that changes by at most `M` along an edge changes by at most `M d` over distance `d`.
* In a tree each vertex of a geodesic lies on every walk with the same ends.
-/

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V}

/-- A function that changes by at most `M` along each edge changes by at most `M d` between
vertices at distance `d`. -/
theorem abs_sub_le_mul_dist (hΓ : Γ.Connected) (f : V → ℤ) {M : ℤ}
    (hf : ∀ a b, Γ.Adj a b → |f a - f b| ≤ M) (u v : V) : |f u - f v| ≤ M * Γ.dist u v := by
  obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have h1 := abs_sub_le (f a) (f b) (f c)
    have h2 := hf a b h
    rw [Walk.length_cons]
    push_cast
    rw [mul_add, mul_one]
    linarith

/-- In a tree every vertex of a geodesic lies on every walk with the same ends. -/
theorem IsTree.support_subset_of_length_eq_dist (hΓ : Γ.IsTree) {x y : V} (p w : Γ.Walk x y)
    (hp : p.length = Γ.dist x y) : p.support ⊆ w.support := by
  classical
  have e : p = w.bypass :=
    (hΓ.existsUnique_path x y).unique (p.isPath_of_length_eq_dist hp) w.bypass_isPath
  exact e ▸ w.support_bypass_subset_support

section Cayley

variable {G : Type*} [Group G] {S : Set G}

/-- A generator joins an element to its product with it, unless they are equal. -/
theorem reachable_mulCayley_mul {a : G} (ha : a ∈ S) (u : G) :
    (mulCayley S).Reachable u (u * a) := by
  by_cases h : u = u * a
  · rw [← h]
  · exact Adj.reachable ((mulCayley_adj S _ _).2 ⟨h, Or.inl (by simpa using ha)⟩)

/-- The Cayley graph of a generating set is connected. -/
theorem connected_mulCayley (hS : Subgroup.closure S = ⊤) : (mulCayley S).Connected := by
  refine ⟨fun u v => ?_⟩
  suffices h : ∀ x g, (mulCayley S).Reachable g (g * x) by simpa using h (u⁻¹ * v) u
  intro x
  induction (hS ▸ Subgroup.mem_top x : x ∈ Subgroup.closure S) using Subgroup.closure_induction with
  | mem a ha => exact reachable_mulCayley_mul ha
  | one => intro g; simp
  | mul a b _ _ ha hb => intro g; simpa [mul_assoc] using (ha g).trans (hb (g * a))
  | inv a _ ha => intro g; simpa using (ha (g * a⁻¹)).symm

/-- A straight walk: the powers of one generator, starting from any element. -/
theorem exists_walk_pow {a : G} (ha : a ∈ S ∨ a⁻¹ ∈ S) (u : G) (n : ℕ) :
    ∃ p : (mulCayley S).Walk u (u * a ^ n), p.length ≤ n ∧
      ∀ v ∈ p.support, ∃ i ≤ n, v = u * a ^ i := by
  induction n with
  | zero => exact ⟨(Walk.nil' u).copy rfl (by simp), by simp, fun v hv => ⟨0, le_rfl, by simpa using hv⟩⟩
  | succ n ih =>
    obtain ⟨p, hp, hsupp⟩ := ih
    have e : u * a ^ (n + 1) = u * a ^ n * a := by rw [pow_succ, mul_assoc]
    by_cases h1 : u * a ^ n = u * a ^ (n + 1)
    · refine ⟨p.copy rfl h1, by simp; omega, fun v hv => ?_⟩
      obtain ⟨i, hi, hiv⟩ := hsupp v (by simpa using hv)
      exact ⟨i, by omega, hiv⟩
    · have hadj : (mulCayley S).Adj (u * a ^ n) (u * a ^ (n + 1)) := by
        refine (mulCayley_adj S _ _).2 ⟨h1, ?_⟩
        rw [e]
        refine ha.imp (fun h => ?_) (fun h => ?_)
        · rwa [← mul_assoc, inv_mul_cancel, one_mul]
        · rwa [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      refine ⟨p.concat hadj, by simp; omega, fun v hv => ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | hv
      · obtain ⟨i, hi, hiv⟩ := hsupp v hv
        exact ⟨i, by omega, hiv⟩
      · exact ⟨n + 1, le_rfl, hv⟩

/-- A homomorphism to the integers that is at most `M` on the generators is at most `M d` on an
element at word distance `d`. -/
theorem abs_map_inv_mul_le_mul_dist (hS : Subgroup.closure S = ⊤)
    (φ : G →* Multiplicative ℤ) {M : ℤ} (hM : ∀ s ∈ S, |(φ s).toAdd| ≤ M) (u v : G) :
    |(φ (u⁻¹ * v)).toAdd| ≤ M * (mulCayley S).dist u v := by
  have h := abs_sub_le_mul_dist (connected_mulCayley hS) (fun g => (φ g).toAdd) (M := M)
    (fun a b hab => by
      rcases ((mulCayley_adj S a b).1 hab).2 with h | h
      · have := hM _ h
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at this
        rw [abs_sub_comm]
        simpa [sub_eq_neg_add] using this
      · have := hM _ h
        rw [map_mul, map_inv, toAdd_mul, toAdd_inv] at this
        simpa [sub_eq_neg_add] using this) u v
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv]
  rw [abs_sub_comm] at h
  simpa [sub_eq_neg_add] using h

end Cayley

end SimpleGraph
