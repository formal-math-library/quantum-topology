import Canon.Published3.FaceModel.Basic

/-!
# Distant generators of a face model commute

Two generators of a face model whose vertices are not neighbours on the walk change different
vertices, and the weight of neither depends on the vertex that the other one changes.

* `Published3.FaceModel.generator_mul_generator_apply`: the product of two such generators, entry by
  entry.
* `Published3.FaceModel.generator_comm`: they commute.
-/

namespace Published3.FaceModel

variable {V R : Type*} [DecidableEq V] {adj : V → V → Prop} {n : ℕ} {a b : V}

/-- The entry of a generator at two walks that agree at all vertices but the one it changes. -/
theorem generator_of_forall [Zero R] (W : V → V → V → V → R) (i : Fin (n - 1))
    {p q : Walk adj n a b} (h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j) :
    generator adj W n a b i p q = W (q.1 ⟨i, by omega⟩) (q.1 ⟨i + 1, by omega⟩)
      (q.1 ⟨i + 2, by omega⟩) (p.1 ⟨i + 1, by omega⟩) :=
  if_pos h

/-- The entry of a generator at two walks that differ at another vertex is zero. -/
theorem generator_of_ne [Zero R] (W : V → V → V → V → R) (i : Fin (n - 1))
    {p q : Walk adj n a b} {j : Fin (n + 1)} (hj : (j : ℕ) ≠ i + 1) (h : p.1 j ≠ q.1 j) :
    generator adj W n a b i p q = 0 :=
  if_neg fun h' => h (h' j hj)

/-- The walk `p` with its vertex number `i + 1` replaced by that of `q`, for two walks that agree
away from the vertices number `i + 1` and `j + 1`, when `i` and `j` differ by at least `2`. -/
def exchange (p q : Walk adj n a b) (i j : Fin (n - 1)) (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (h : ∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → (k : ℕ) ≠ j + 1 → p.1 k = q.1 k) :
    Walk adj n a b :=
  ⟨fun k => if (k : ℕ) = i + 1 then q.1 k else p.1 k, by
    refine ⟨?_, ?_, fun k => ?_⟩
    · exact (if_neg (Nat.succ_ne_zero _).symm).trans p.2.1
    · have hi := i.2
      exact (if_neg (by simp; omega)).trans p.2.2.1
    · have hk := k.2
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · omega
      · have h3 : p.1 k.succ = q.1 k.succ := h _ (by simpa using h2) (by simp; omega)
        rw [h3]
        exact q.2.2.2 k
      · have h3 : p.1 k.castSucc = q.1 k.castSucc := h _ (by simpa using h1) (by simp; omega)
        rw [h3]
        exact q.2.2.2 k
      · exact p.2.2.2 k⟩

variable [Fintype V] [DecidableRel adj] [CommSemiring R]

/-- The product of two distant generators of a face model: its entry at two walks that agree away
from the two vertices that change is the product of the weights of the two faces, and the other
entries are zero. -/
theorem generator_mul_generator_apply (W : V → V → V → V → R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) (p q : Walk adj n a b) :
    (generator adj W n a b i * generator adj W n a b j) p q =
      if ∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → (k : ℕ) ≠ j + 1 → p.1 k = q.1 k then
        W (q.1 ⟨i, by omega⟩) (q.1 ⟨i + 1, by omega⟩) (q.1 ⟨i + 2, by omega⟩)
            (p.1 ⟨i + 1, by omega⟩) *
          W (q.1 ⟨j, by omega⟩) (q.1 ⟨j + 1, by omega⟩) (q.1 ⟨j + 2, by omega⟩)
            (p.1 ⟨j + 1, by omega⟩)
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · have hi : ∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → (exchange p q i j hij h).1 k = p.1 k :=
      fun k hk => if_neg hk
    have hi' : (exchange p q i j hij h).1 ⟨i + 1, by omega⟩ = q.1 ⟨i + 1, by omega⟩ := if_pos rfl
    have hj : ∀ k : Fin (n + 1), (k : ℕ) ≠ j + 1 → (exchange p q i j hij h).1 k = q.1 k := by
      intro k hk
      by_cases hk' : (k : ℕ) = i + 1
      · exact if_pos hk'
      · exact (hi k hk').trans (h k hk' hk)
    rw [Finset.sum_eq_single (exchange p q i j hij h)]
    · rw [generator_of_forall W i fun k hk => (hi k hk).symm, generator_of_forall W j hj, hi',
        hj ⟨i, by omega⟩ (by simp; omega), hj ⟨i + 2, by omega⟩ (by simp; omega),
        hi ⟨j + 1, by omega⟩ (by simp; omega)]
    · intro r _ hr
      by_contra hne
      refine hr (Subtype.ext (funext fun k => ?_))
      have h1 : ∀ k : Fin (n + 1), (k : ℕ) ≠ i + 1 → p.1 k = r.1 k := fun k hk => by
        by_contra hk'
        exact hne (by rw [generator_of_ne W i hk hk', zero_mul])
      have h2 : ∀ k : Fin (n + 1), (k : ℕ) ≠ j + 1 → r.1 k = q.1 k := fun k hk => by
        by_contra hk'
        exact hne (by rw [generator_of_ne W j hk hk', mul_zero])
      by_cases hk : (k : ℕ) = i + 1
      · exact (h2 k (by omega)).trans (hj k (by omega)).symm
      · exact (h1 k hk).symm.trans (hi k hk).symm
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero fun r _ => ?_
    by_contra hne
    refine h fun k hki hkj => ?_
    have h1 : p.1 k = r.1 k := by
      by_contra hk'
      exact hne (by rw [generator_of_ne W i hki hk', zero_mul])
    have h2 : r.1 k = q.1 k := by
      by_contra hk'
      exact hne (by rw [generator_of_ne W j hkj hk', mul_zero])
    exact h1.trans h2

/-- Distant generators of a face model commute. -/
theorem generator_comm (W : V → V → V → V → R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    generator adj W n a b i * generator adj W n a b j =
      generator adj W n a b j * generator adj W n a b i := by
  ext1 p q
  rw [generator_mul_generator_apply W hij, generator_mul_generator_apply W hij.symm]
  refine if_congr ⟨fun h k hi hj => h k hj hi, fun h k hi hj => h k hj hi⟩ ?_ rfl
  exact mul_comm _ _

end Published3.FaceModel
