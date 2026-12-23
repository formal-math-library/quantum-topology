import Canon.Lemmas.Links3.Graph.SpokeGraph
import Canon.PrincipalGraph.Dynkin

/-!
# Trees with three arms are spoke graphs

The library builds the Dynkin diagrams of type `D` and `E` and the exceptional extended diagrams
from `PointedGraph.threeArmTree p q r`. This tree is the spoke graph `S(p, q, r)`.

## Main result

* `Published3.SpokeGraph.exists_equiv_threeArmTree`.
-/

namespace Published3.SpokeGraph

open PointedGraph

/-- The position in the library's tree with three arms of the vertex at distance `k + 1` from the
centre on the arm `i`. -/
def treePosition (p q r : ℕ) (v : SpokeVertex ![(p : ℕ∞), q, r]) : ℕ :=
  match v with
  | none => p
  | some ⟨0, k⟩ => p - 1 - k.1
  | some ⟨1, k⟩ => p + 1 + k.1
  | some ⟨2, k⟩ => p + q + 1 + k.1

/-- The library's tree with three arms of `p`, `q` and `r` edges is the spoke graph `S(p, q, r)`,
and its vertex `p` is the centre. -/
theorem exists_equiv_threeArmTree (p q r : ℕ) :
    ∃ e : SpokeVertex ![(p : ℕ∞), q, r] ≃ Fin (p + q + r + 1),
      (e none).val = p ∧ ∀ v w, (threeArmTree p q r).adj (e v) (e w) = 1 ↔
        (spokeGraph ![(p : ℕ∞), q, r]).Adj v w := by
  have h0 : ∀ {k : ℕ}, (k : ℕ∞) < ![(p : ℕ∞), q, r] 0 → k < p := fun {k} h => by
    have h' : (k : ℕ∞) < (p : ℕ∞) := h
    exact_mod_cast h'
  have h1 : ∀ {k : ℕ}, (k : ℕ∞) < ![(p : ℕ∞), q, r] 1 → k < q := fun {k} h => by
    have h' : (k : ℕ∞) < (q : ℕ∞) := h
    exact_mod_cast h'
  have h2 : ∀ {k : ℕ}, (k : ℕ∞) < ![(p : ℕ∞), q, r] 2 → k < r := fun {k} h => by
    have h' : (k : ℕ∞) < (r : ℕ∞) := h
    exact_mod_cast h'
  have hg : ∀ v, treePosition p q r v < p + q + r + 1 := by
    rintro (- | ⟨i, k, hk⟩)
    · simp only [treePosition]; omega
    · fin_cases i
      · have := h0 hk
        simp only [treePosition]; omega
      · have := h1 hk
        simp only [treePosition]; omega
      · have := h2 hk
        simp only [treePosition]; omega
  have hadj : ∀ v w, (threeArmTree p q r).adj ⟨_, hg v⟩ ⟨_, hg w⟩ = 1 ↔
        (spokeGraph ![(p : ℕ∞), q, r]).Adj v w := fun v w => by
    have h : (threeArmTree p q r).adj ⟨_, hg v⟩ ⟨_, hg w⟩ = 1 ↔
        (SimpleGraph.fromRel fun i j : Fin (p + q + r + 1) =>
          (i.val + 1 = j.val ∧ (j.val ≤ p + q ∨ p + q + 1 ≤ i.val)) ∨
            (i.val = p ∧ j.val = p + q + 1)).Adj ⟨_, hg v⟩ ⟨_, hg w⟩ := by
      change (SimpleGraph.adjMatrix ℕ _) _ _ = 1 ↔ _
      rw [SimpleGraph.adjMatrix_apply]
      exact ⟨fun h => by_contra fun hc => absurd ((if_neg hc).symm.trans h) zero_ne_one,
        fun h => if_pos h⟩
    rw [h, spokeGraph_adj, SimpleGraph.fromRel_adj]
    rcases v with - | ⟨i, k, hk⟩ <;> rcases w with - | ⟨j, l, hl⟩
    · simp
    · fin_cases j
      · have := h0 hl
        simp [treePosition]; omega
      · have := h1 hl
        simp [treePosition]; omega
      · have := h2 hl
        simp [treePosition]; omega
    · fin_cases i
      · have := h0 hk
        simp [treePosition]; omega
      · have := h1 hk
        simp [treePosition]; omega
      · have := h2 hk
        simp [treePosition]; omega
    · fin_cases i <;> fin_cases j
      · have := h0 hk
        have := h0 hl
        simp [treePosition]; omega
      · have := h0 hk
        have := h1 hl
        simp [treePosition]; omega
      · have := h0 hk
        have := h2 hl
        simp [treePosition]; omega
      · have := h1 hk
        have := h0 hl
        simp [treePosition]; omega
      · have := h1 hk
        have := h1 hl
        simp [treePosition]; omega
      · have := h1 hk
        have := h2 hl
        simp [treePosition]; omega
      · have := h2 hk
        have := h0 hl
        simp [treePosition]; omega
      · have := h2 hk
        have := h1 hl
        simp [treePosition]; omega
      · have := h2 hk
        have := h2 hl
        simp [treePosition]; omega
  have hinj : Function.Injective fun v => (⟨treePosition p q r v, hg v⟩ : Fin (p + q + r + 1)) := by
    rintro (- | ⟨i, k, hk⟩) (- | ⟨j, l, hl⟩) h <;> replace h := congrArg Fin.val h
    · rfl
    · fin_cases j
      · have := h0 hl
        simp only [treePosition] at h; omega
      · simp only [treePosition] at h; omega
      · simp only [treePosition] at h; omega
    · fin_cases i
      · have := h0 hk
        simp only [treePosition] at h; omega
      · simp only [treePosition] at h; omega
      · simp only [treePosition] at h; omega
    · fin_cases i <;> fin_cases j <;> simp only [treePosition] at h
      · have := h0 hk
        have := h0 hl
        obtain rfl : k = l := by omega
        rfl
      · have := h0 hk
        omega
      · have := h0 hk
        omega
      · have := h0 hl
        omega
      · obtain rfl : k = l := by omega
        rfl
      · have := h1 hk
        omega
      · have := h0 hl
        omega
      · have := h1 hl
        omega
      · obtain rfl : k = l := by omega
        rfl
  have hsurj : Function.Surjective fun v => (⟨treePosition p q r v, hg v⟩ : Fin (p + q + r + 1)) := by
    rintro ⟨m, hm⟩
    rcases (by omega : m < p ∨ m = p ∨ (p < m ∧ m ≤ p + q) ∨ p + q < m) with h | h | h | h
    · exact ⟨some ⟨0, p - 1 - m, by change _ < (p : ℕ∞); exact_mod_cast (by omega : p - 1 - m < p)⟩,
        Fin.ext (by simp only [treePosition]; omega)⟩
    · exact ⟨none, Fin.ext h.symm⟩
    · exact ⟨some ⟨1, m - p - 1, by change _ < (q : ℕ∞); exact_mod_cast (by omega : m - p - 1 < q)⟩,
        Fin.ext (by simp only [treePosition]; omega)⟩
    · exact ⟨some ⟨2, m - p - q - 1, by
        change _ < (r : ℕ∞); exact_mod_cast (by omega : m - p - q - 1 < r)⟩,
        Fin.ext (by simp only [treePosition]; omega)⟩
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, rfl, hadj⟩
end Published3.SpokeGraph
