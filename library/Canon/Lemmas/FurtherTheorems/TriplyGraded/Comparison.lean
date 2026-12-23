import Canon.Lemmas.FurtherTheorems.TriplyGraded.GradedIterated
import Canon.Lemmas.FurtherTheorems.TriplyGraded.ReducedChains
import Canon.Lemmas.FurtherTheorems.TriplyGraded.TripleIterated

/-!
# The reduced homology of a braid word and its Rouquier complex

The reduced triply graded homology of a closed braid, formed from Koszul factorizations, is the
triply graded homology of the Rouquier complex of the braid word over the differences of the
variables.

## Main results

* `FurtherTheorems.TriplyGraded.nonempty_homology_linearEquiv_tripleHomology`: the comparison with the
  model of the Rouquier complex.
-/

open Soergel Soergel.BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

noncomputable section

namespace FurtherTheorems.TriplyGraded

/-- The reduced homology of the closed braid of a word is the triply graded homology of the model of
its Rouquier complex over the differences. The letters of the word stand for the inverse crossings,
as the Rouquier complex of the library is that of the inverse braid. -/
theorem nonempty_homology_linearEquiv_tripleHomology {N : ℕ}
    (w : List (Fin (N + 1 - 1) × Bool)) (i q k : ℤ) :
    Nonempty (homology (fun j => (w.get j).1) (fun j => !(w.get j).2)
      (differenceRing w.length (N + 1)) (-1 - i) (q + i + 1) k ≃ₗ[ℚ]
        tripleHomology (diffModel ℚ (N + 1) w) i (q + writhe w) k) := by
  set p : Fin w.length → Fin (N + 1 - 1) := fun j => (w.get j).1
  set b : Fin w.length → Bool := fun j => !(w.get j).2
  set M := diffModel ℚ (N + 1) w
  obtain ⟨π, hπD, hπE, hπ0, hπP⟩ := exists_reducedChains w
  have hDD : ∀ u, dFactorization p (dFactorization p u) = 0 :=
    LinearMap.congr_fun (factorizationDiff_comp_self p (MvPolynomial.X none) markVar)
  have hDE : ∀ u, dCube p b (dFactorization p u) = dFactorization p (dCube p b u) :=
    LinearMap.congr_fun (cubeDiff_comp_factorizationDiff p b (MvPolynomial.X none) markVar)
  obtain ⟨e⟩ := nonempty_graded_linearEquiv_iterHomology (dFactorization p) (dCube p b)
    M.hochschildDiff M.vert (piece p b (differenceRing w.length (N + 1)))
    (fun i j k => M.koszulChains (-1 - i) (j + i + writhe w) k) π hπD hπE hDD
    (fun v hv => by rw [← hDE, hv, map_zero])
    (fun i j k v hv => dFactorization_mem_piece p b le_rfl hv)
    (fun i j k v hv => dCube_mem_piece p b le_rfl hv) hπP
    (fun i j k x hx hr => by
      obtain ⟨y, hy, hyx⟩ := mem_hochschildBoundaries_of_mem_range M hx hr
      have h1 : -1 - (i + 1) + 1 = -1 - i := by ring
      have h2 : j + 1 + (i + 1) + writhe w - 2 = j + i + writhe w := by ring
      rw [h1, h2] at hy
      exact ⟨y, hy, hyx⟩)
    (fun i j k x hx => M.compLeft_d_mem_koszulChains rfl hx)
    (fun i j k z hz h0 hd => by
      obtain ⟨u, hu, hu0, huz⟩ := exists_mem_piece_dFactorization_eq w (Nat.succ_ne_zero N) b hz hd
        ((hπ0 z).1 h0)
      exact ⟨u, hu, (hπ0 u).2 fun ε J => Ideal.mem_sup_left (hu0 ε J), huz⟩)
    (-1 - i) (q + i + 1) k
  obtain ⟨e'⟩ := nonempty_iterHomology_linearEquiv_tripleHomology M i (q + writhe w) k
  have h1 : -1 - (-1 - i) = i := by ring
  have h2 : q + i + 1 + (-1 - i) + writhe w = q + writhe w := by ring
  rw [h1, h2] at e
  exact ⟨e.trans e'⟩

end FurtherTheorems.TriplyGraded
