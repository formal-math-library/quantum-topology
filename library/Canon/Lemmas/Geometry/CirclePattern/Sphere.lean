/-
Combinatorial triangulated spheres and their first cohomology.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Canon.Lemmas.Geometry.CirclePattern.DartGraph

/-!
# Combinatorial spheres

A sphere of triangles is given by the corners of its faces and the involution pairing the three
darts of each face with those of its neighbours, with a single cycle of darts around every
vertex, connected, and with Euler characteristic two (`F + 4 = 2 V`). By the tree and cotree
decomposition its first cohomology and homology vanish with any coefficients: dart functions with
vanishing sums around vertices are differences of functions on faces, those with vanishing sums
around faces are differences of functions on vertices.

## Main results

* `CirclePattern.Sphere.exists_facePotential`
* `CirclePattern.Sphere.exists_vertexPotential`
-/

namespace CirclePattern

/-- A triangulated sphere: vertices `V`, faces `F` with corners in cyclic order, and the pairing
`mate` of darts. -/
structure Sphere (V F : Type*) [Fintype V] [Fintype F] where
  /-- The corners of a face, in cyclic order. -/
  corner : F → Fin 3 → V
  /-- The reverse of a dart. -/
  mate : F × Fin 3 → F × Fin 3
  corner_injective : ∀ f, Function.Injective (corner f)
  mate_mate : ∀ d, mate (mate d) = d
  corner_mate : ∀ d, corner (mate d).1 (mate d).2 = corner d.1 (d.2 + 1)
  cycle : ∀ d e : F × Fin 3, corner d.1 d.2 = corner e.1 e.2 →
    ∃ n : ℕ, (fun d => ((mate d).1, (mate d).2 + 1))^[n] d = e
  exists_corner : ∀ v, ∃ d : F × Fin 3, corner d.1 d.2 = v
  connected : ∀ v w, Relation.ReflTransGen
    (fun a b => ∃ d : F × Fin 3, corner d.1 d.2 = a ∧ corner d.1 (d.2 + 1) = b) v w
  euler : Fintype.card F + 4 = 2 * Fintype.card V

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] (S : Sphere V F)

/-- The starting vertex of a dart. -/
def tail (d : F × Fin 3) : V := S.corner d.1 d.2

/-- The final vertex of a dart. -/
def head (d : F × Fin 3) : V := S.corner d.1 (d.2 + 1)

/-- The following dart in the same face. -/
def next (d : F × Fin 3) : F × Fin 3 := (d.1, d.2 + 1)

/-- The next dart around the starting vertex. -/
def rot (d : F × Fin 3) : F × Fin 3 := next (S.mate d)

/-- The reversal starts at the end. -/
theorem tail_mate (d : F × Fin 3) : S.tail (S.mate d) = S.head d := S.corner_mate d

/-- The reversal ends at the start. -/
theorem head_mate (d : F × Fin 3) : S.head (S.mate d) = S.tail d := by
  rw [← S.tail_mate (S.mate d), S.mate_mate]

/-- Rotation keeps the starting vertex. -/
theorem tail_rot (d : F × Fin 3) : S.tail (S.rot d) = S.tail d := S.head_mate d

/-- No dart is its own reversal. -/
theorem mate_ne (d : F × Fin 3) : S.mate d ≠ d := fun h => by
  have h' : S.corner d.1 (d.2 + 1) = S.corner d.1 d.2 := by
    rw [← S.corner_mate, h]
  simpa using S.corner_injective d.1 h'

/-- The rotation around vertices as a permutation of darts. -/
def rotEquiv : Equiv.Perm (F × Fin 3) where
  toFun := S.rot
  invFun d := S.mate (d.1, d.2 - 1)
  left_inv d := by simp [rot, next, S.mate_mate]
  right_inv d := by simp [rot, next, S.mate_mate]

/-- Summing over the darts at a vertex is invariant under rotation. -/
theorem sum_rot [DecidableEq V] {A : Type*} [AddCommMonoid A] (g : F × Fin 3 → A) (v : V) :
    ∑ d with S.tail d = v, g (S.rot d) = ∑ d with S.tail d = v, g d := by
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp S.rotEquiv fun d => if S.tail d = v then g d else 0]
  exact Finset.sum_congr rfl fun d _ => by simp [rotEquiv, S.tail_rot]

/-- Differences of a face function across darts sum to zero around every vertex. -/
theorem sum_faceDiff [DecidableEq V] {A : Type*} [AddCommGroup A] (y : F → A) (v : V) :
    ∑ d with S.tail d = v, (y (S.mate d).1 - y d.1) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact S.sum_rot (fun d => y d.1) v

/-- Differences of a vertex function along darts sum to zero around every face. -/
theorem sum_vertexDiff [DecidableEq F] {A : Type*} [AddCommGroup A] (p : V → A) (f : F) :
    ∑ d : F × Fin 3 with d.1 = f, (p (S.head d) - p (S.tail d)) = 0 := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single f (fun g _ hg => by simp [hg]) (by simp)]
  simp only [if_true, Finset.sum_sub_distrib, sub_eq_zero, head, tail]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) fun i => p (S.corner f i)

/-- A face function constant across all darts is constant. -/
theorem eq_of_forall_mate {β : Type*} (y : F → β) (h : ∀ d, y (S.mate d).1 = y d.1) (f g : F) :
    y f = y g := by
  have hstar : ∀ d e, S.tail d = S.tail e → y d.1 = y e.1 := fun d e hde => by
    obtain ⟨n, rfl⟩ := S.cycle d e hde
    clear hde
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (h _).symm
  have key : ∀ v w, Relation.ReflTransGen (fun a b => ∃ d, S.tail d = a ∧ S.head d = b) v w →
      ∀ d e, S.tail d = v → S.tail e = w → y d.1 = y e.1 := by
    intro v w hvw
    induction hvw with
    | refl => exact fun d e hd he => hstar d e (hd.trans he.symm)
    | tail _ hst ih =>
      obtain ⟨d₀, hd₀, hd₁⟩ := hst
      intro d e hd he
      refine (ih d d₀ hd hd₀).trans ?_
      exact hstar (next d₀) e (hd₁.trans he.symm)
  exact key _ _ (S.connected _ _) (f, 0) (g, 0) rfl rfl

/-- The tree and cotree decomposition: a spanning tree of edges and one of dual edges which
together contain every dart. -/
theorem exists_trees [Nonempty F] [DecidableEq V] [DecidableEq F] (v₀ : V) (f₀ : F) :
    ∃ (P : RootedTree S.mate S.tail v₀) (Q : RootedTree S.mate Prod.fst f₀),
      ∀ d, d ∈ P.darts ∨ d ∈ Q.darts := by
  classical
  obtain ⟨P, -⟩ := exists_rootedTree (mate := S.mate) (node := S.tail) (root := v₀) Set.univ
    fun v => by
      induction S.connected v v₀ with
      | refl => exact .refl
      | tail _ h ih =>
        obtain ⟨d, h1, h2⟩ := h
        exact ih.tail ⟨d, trivial, h1, (S.tail_mate d).trans h2⟩
  let N : Set (F × Fin 3) := {d | d ∉ P.darts}
  have hPm : ∀ d, d ∈ P.darts → S.mate d ∈ P.darts := fun d hd => by
    simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image] at hd ⊢
    obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := hd
    · exact Or.inr ⟨n, hn, rfl⟩
    · exact Or.inl ⟨n, hn, (S.mate_mate _).symm⟩
  let R : F → Prop := fun f => Relation.ReflTransGen
    (fun m m' => ∃ d ∈ N, d.1 = m ∧ (S.mate d).1 = m') f f₀
  let χ : F → ZMod 2 := fun f => if R f then 1 else 0
  have hz : (fun d => χ (S.mate d).1 - χ d.1) = 0 := by
    refine P.eq_zero_of_supported (fun d => by rw [S.mate_mate, neg_sub])
      (fun d hd => ?_) fun v _ => S.sum_faceDiff χ v
    by_contra hno
    refine hd ?_
    have hdN : d ∈ N := fun hdP => by
      simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at hdP
      obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := hdP
      · exact hno ⟨n, hn, Or.inl rfl⟩
      · exact hno ⟨n, hn, Or.inr rfl⟩
    have hmN : S.mate d ∈ N := fun h' => hdN (S.mate_mate d ▸ hPm _ h')
    have hiff : R (S.mate d).1 ↔ R d.1 :=
      ⟨fun h' => h'.head ⟨d, hdN, rfl, rfl⟩,
        fun h' => h'.head ⟨S.mate d, hmN, rfl, by rw [S.mate_mate]⟩⟩
    simp only [χ, hiff, sub_self]
  have hR : ∀ f, R f := fun f => by
    have h := S.eq_of_forall_mate χ (fun d => sub_eq_zero.1 (congrFun hz d)) f f₀
    have h₀ : R f₀ := Relation.ReflTransGen.refl
    by_contra hf
    simp [χ, hf, h₀] at h
  obtain ⟨Q, hQ⟩ := exists_rootedTree (mate := S.mate) (node := Prod.fst) (root := f₀) N hR
  refine ⟨P, Q, fun d => ?_⟩
  have hsub : Q.darts ⊆ Finset.univ \ P.darts := fun e he => by
    simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true] at he
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := he
    · exact hQ n hn
    · exact fun h => hQ n hn (S.mate_mate (Q.parent n) ▸ hPm _ h)
  have heq : Q.darts = Finset.univ \ P.darts := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, P.card_darts S.mate_mate, Q.card_darts S.mate_mate]
    have := S.euler
    have := Fintype.card_pos (α := F)
    omega
  by_cases hd : d ∈ P.darts
  · exact Or.inl hd
  · exact Or.inr (heq ▸ Finset.mem_sdiff.2 ⟨Finset.mem_univ d, hd⟩)

/-- Antisymmetric dart functions with vanishing sums at vertices come from faces. -/
theorem exists_facePotential [Nonempty F] [DecidableEq V] {A : Type*} [AddCommGroup A]
    {x : F × Fin 3 → A} (hanti : ∀ d, x (S.mate d) = -x d)
    (hsum : ∀ v, ∑ d with S.tail d = v, x d = 0) :
    ∃ y : F → A, ∀ d, x d = y (S.mate d).1 - y d.1 := by
  classical
  obtain ⟨P, Q, hPQ⟩ := S.exists_trees (S.tail (Classical.arbitrary F, 0)) (Classical.arbitrary F)
  obtain ⟨y, hy⟩ := Q.exists_potential x
  refine ⟨y, fun d => sub_eq_zero.1 ?_⟩
  refine congrFun (P.eq_zero_of_supported (z := fun d => x d - (y (S.mate d).1 - y d.1))
    (fun d => by rw [S.mate_mate, hanti]; abel) (fun e he => ?_) fun v _ => ?_) d
  · obtain h | h := hPQ e
    · simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at h
      obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := h
      · exact ⟨n, hn, Or.inl rfl⟩
      · exact ⟨n, hn, Or.inr rfl⟩
    · refine absurd ?_ he
      simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at h
      obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := h
      · rw [hy n hn, Q.node_parent n hn, sub_self]
      · rw [hanti, hy n hn, S.mate_mate, Q.node_parent n hn]; abel
  · rw [Finset.sum_sub_distrib, hsum, S.sum_faceDiff, sub_zero]

/-- Antisymmetric dart functions with vanishing sums around faces come from vertices. -/
theorem exists_vertexPotential [Nonempty F] [DecidableEq F] {A : Type*} [AddCommGroup A]
    {w : F × Fin 3 → A} (hanti : ∀ d, w (S.mate d) = -w d)
    (hsum : ∀ f, ∑ d : F × Fin 3 with d.1 = f, w d = 0) :
    ∃ p : V → A, ∀ d, w d = p (S.head d) - p (S.tail d) := by
  classical
  obtain ⟨P, Q, hPQ⟩ := S.exists_trees (S.tail (Classical.arbitrary F, 0)) (Classical.arbitrary F)
  obtain ⟨p, hp⟩ := P.exists_potential w
  refine ⟨p, fun d => sub_eq_zero.1 ?_⟩
  refine congrFun (Q.eq_zero_of_supported (z := fun d => w d - (p (S.head d) - p (S.tail d)))
    (fun d => by rw [hanti, S.head_mate, S.tail_mate]; abel) (fun e he => ?_) fun f _ => ?_) d
  · obtain h | h := hPQ e
    · refine absurd ?_ he
      simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at h
      obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := h
      · rw [hp n hn, S.tail_mate, P.node_parent n hn, sub_self]
      · rw [hanti, hp n hn, S.tail_mate, S.head_mate, P.node_parent n hn]; abel
    · simp only [RootedTree.darts, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true] at h
      obtain ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩ := h
      · exact ⟨n, hn, Or.inl rfl⟩
      · exact ⟨n, hn, Or.inr rfl⟩
  · rw [Finset.sum_sub_distrib, hsum, S.sum_vertexDiff, sub_zero]

end Sphere

end CirclePattern
