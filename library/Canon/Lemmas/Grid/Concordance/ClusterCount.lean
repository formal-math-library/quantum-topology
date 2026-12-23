/-
The number of clusters after a component is added or taken away.
-/
import Canon.Lemmas.Grid.Concordance.ClusterFamily

/-!
# Counting clusters

A component in a cluster of its own adds one cluster; a component with a companion in its cluster
may be taken away without changing the number of the clusters.

## Main results

* `Grid.numClusters_insertNth`, `Grid.numClusters_comp_succAbove`.
-/

namespace Grid

/-- A component in a new cluster adds one cluster. -/
theorem numClusters_insertNth {l : ℕ} (j : Fin (l + 1)) {cl : Fin l → ℕ} {c : ℕ}
    (hc : ∀ i, cl i ≠ c) :
    numClusters (Fin.insertNth (α := fun _ => ℕ) j c cl) = numClusters cl + 1 := by
  unfold numClusters
  have h : Finset.univ.image (Fin.insertNth (α := fun _ => ℕ) j c cl) =
      insert c (Finset.univ.image cl) := by
    ext x
    simp [Fin.exists_iff_succAbove j, eq_comm]
  rw [h, Finset.card_insert_of_notMem (by simpa using hc)]

/-- Taking away a component with a companion in its cluster keeps the clusters. -/
theorem numClusters_comp_succAbove {l : ℕ} (j : Fin (l + 1)) {cl : Fin (l + 1) → ℕ}
    (h : ∃ i, cl (j.succAbove i) = cl j) : numClusters (cl ∘ j.succAbove) = numClusters cl := by
  unfold numClusters
  congr 1
  obtain ⟨i, hi⟩ := h
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Fin.exists_iff_succAbove j]
  exact ⟨Or.inr, fun h => h.elim (fun hx => ⟨i, hi.trans hx⟩) id⟩

end Grid
