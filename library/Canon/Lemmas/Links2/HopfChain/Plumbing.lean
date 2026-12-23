/-
The plumbing graph of a framed Hopf chain.
-/
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse
import Canon.Published2.HopfChain
import Canon.Published2.PlumbingLMO

/-!
# Hopf chains as links of plumbing graphs

The link of a path graph with weights is the framed Hopf chain with these weights as framings.

## Main results

* `Published2.HopfChain.linkingMatrix_pathGraph`: the linking matrices agree.
* `Published2.HopfChain.treeSeries_pathGraph`: in the series of the path only the wheels elements of
  its two ends are left.
-/

namespace Published2.HopfChain

open Jacobi Jacobi.GaussianParts PlumbingLMO

/-- The linking matrix of a path graph is that of the Hopf chain. -/
theorem linkingMatrix_pathGraph {m : ℕ} (a : Fin m → ℤ) :
    (⟨SimpleGraph.pathGraph m, a⟩ : Plumbing.Graph m).linkingMatrix = linkingMatrix a := by
  ext i j
  simp only [Plumbing.Graph.linkingMatrix, linkingMatrix, SimpleGraph.pathGraph_adj,
    Matrix.of_apply]

/-- The degree of a vertex of a path. -/
theorem degree_pathGraph {m : ℕ} (a : Fin (m + 2) → ℤ) (v : Fin (m + 2)) :
    (⟨SimpleGraph.pathGraph (m + 2), a⟩ : Plumbing.Graph (m + 2)).degree v =
      if v = 0 ∨ v = Fin.last (m + 1) then 1 else 2 := by
  have hmem (w : Fin (m + 2)) : w ∈ (SimpleGraph.pathGraph (m + 2)).neighborSet v ↔
      (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v := SimpleGraph.pathGraph_adj
  rw [Plumbing.Graph.degree]
  split_ifs with h
  · rw [Set.ncard_eq_one]
    rcases h with rfl | rfl
    · exact ⟨1, Set.ext fun w => by rw [hmem, Set.mem_singleton_iff, Fin.ext_iff]; simp; omega⟩
    · exact ⟨⟨m, by omega⟩, Set.ext fun w => by
        rw [hmem, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_last]; have := w.2; simp only; omega⟩
  · rw [Set.ncard_eq_two]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at h
    have hv := v.2
    exact ⟨⟨v - 1, by omega⟩, ⟨v + 1, by omega⟩, by simp [Fin.ext_iff], Set.ext fun w => by
      rw [hmem, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff,
        Fin.ext_iff]; simp only; omega⟩

/-- The wheels elements at the vertices of a path cancel, except at its ends. -/
theorem treeSeries_pathGraph {m : ℕ} (a : Fin (m + 1) → ℤ) :
    treeSeries ⟨SimpleGraph.pathGraph (m + 1), a⟩ =
      quadraticExp ((linkingMatrix a).map (Int.cast : ℤ → ℂ)) *
        (wheelsColour ℂ 0 * wheelsColour ℂ (Fin.last m)) := by
  rw [treeSeries, linkingMatrix_pathGraph]
  congr 1
  have hu (c : Colour (m + 1)) : IsUnit (wheelsColour ℂ c) :=
    ⟨⟨_, _, wheelsColour_mul_invWheelsColour c, invWheelsColour_mul_wheelsColour c⟩, rfl⟩
  have h1 (c : Colour (m + 1)) : wheelsColour ℂ c ^ 2 * Ring.inverse (wheelsColour ℂ c) ^ 1 =
      wheelsColour ℂ c := by
    rw [pow_one, pow_two, mul_assoc, Ring.mul_inverse_cancel _ (hu c), mul_one]
  have h2 (c : Colour (m + 1)) : wheelsColour ℂ c ^ 2 * Ring.inverse (wheelsColour ℂ c) ^ 2 =
      1 := by
    rw [pow_two (Ring.inverse _), ← mul_assoc, ← pow_one (Ring.inverse (wheelsColour ℂ c)), h1,
      pow_one, Ring.mul_inverse_cancel _ (hu c)]
  rcases m with - | m
  · have h0 : (⟨SimpleGraph.pathGraph (0 + 1), a⟩ : Plumbing.Graph (0 + 1)).degree 0 = 0 := by
      rw [Plumbing.Graph.degree, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
      intro w hw
      exact SimpleGraph.Adj.ne (G := SimpleGraph.pathGraph 1) hw (Subsingleton.elim _ _)
    simp [h0, pow_two]
  · rw [List.ofFn_succ, List.ofFn_succ_last, List.prod_cons, List.prod_append,
      List.prod_eq_one fun x hx => ?_, one_mul, List.prod_singleton]
    · rw [Fin.succ_last, degree_pathGraph, degree_pathGraph, if_pos (Or.inl rfl),
        if_pos (Or.inr rfl), h1, h1]
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      beta_reduce
      rw [degree_pathGraph, if_neg, h2]
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_last]
      omega

end Published2.HopfChain
