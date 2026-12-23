/-
The foams on a 1-sheet of nFoam•.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.OneStrand

/-!
# The straight strand in `nFoam•`

The foams of degree `2d` on a `1`-sheet are the multiples of `d` dots, and from `n` dots on they
vanish in `nFoam•`.

* `FoamCat.dot_pow_mem_bulletIdeal`: at least `n` dots vanish.
* `FoamCat.eq_smul_dots_of_deg`, `FoamCat.mem_bulletIdeal_of_deg`: the foams on a `1`-sheet.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- At least `n` dots on a `1`-facet vanish in `nFoam•`. -/
theorem dot_pow_mem_bulletIdeal (L R : List ℕ) {j : ℕ} (hj : n ≤ j) :
    pieceCell k L (.dot 1 0) R ^ j ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (bulletFoamRel k n) (some (eraseZeros (L ++ [1] ++ R))) [] [] := by
  have hd : pieceCell k L (.dot 1 0) R ∈ foamCells k n (some (eraseZeros (L ++ [1] ++ R))) [] [] :=
    pieceCell_dot_mem L 1 0 R
  rw [← Nat.add_sub_cancel' hj, pow_add]
  exact mul_mem_ideal_of_mem_cells
    (mem_ideal_of_mem (.inr ⟨L, R, rfl, rfl, rfl, rfl⟩) (pow_mem_cells hd n)) (pow_mem_cells hd _)

/-- A foam of degree `2 d` on the straight strand `1` is a multiple of `d` dots. -/
theorem eq_smul_dots_of_deg {m : FoamCell k} {d : ℕ}
    (h : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hd : m ∈ PreCell.homogeneousPart k FoamGen.degree (2 * (d : ℤ))) :
    ∃ c : k, c • pieceCell k [] (.dot 1 0) [] ^ d = m := by
  rw [← Submodule.mem_span_singleton]
  have hp : proj k FoamGen.degree (2 * (d : ℤ)) m = m := by rw [proj_of_mem hd, if_pos rfl]
  rw [← hp]
  refine (Submodule.span_le (p := Submodule.comap (proj k FoamGen.degree (2 * (d : ℤ)))
    (Submodule.span k {(pieceCell k [] (.dot 1 0) [] : FoamCell k) ^ d}))).2 ?_
    (mem_span_dots_of_mem_cells h)
  rintro x ⟨j, rfl⟩
  have hj := pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j
  rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem hj]
  split_ifs with he
  · obtain rfl : j = d := by simp [FoamGen.degree] at he; omega
    exact Submodule.mem_span_singleton_self _
  · exact zero_mem _

/-- On the strand `1` of `nFoam•` only the degrees `0, 2, …, 2 (n - 1)` are left. -/
theorem mem_bulletIdeal_of_deg {m : FoamCell k} {e : ℤ} (he : ∀ d : ℕ, d < n → e ≠ 2 * (d : ℤ))
    (h : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [])
    (hd : m ∈ PreCell.homogeneousPart k FoamGen.degree e) :
    m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n) (some [1])
      [] [] := by
  suffices h' : proj k FoamGen.degree e m ∈ ideal k (webAct n) FoamGen.reg
      FoamGen.dom FoamGen.cod (bulletFoamRel k n) (some [1]) [] [] by
    rwa [proj_of_mem hd, if_pos rfl] at h'
  refine (Submodule.span_le (p := Submodule.comap (proj k FoamGen.degree e)
    (ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (bulletFoamRel k n) (some [1])
      [] []))).2 ?_ (mem_span_dots_of_mem_cells h)
  rintro x ⟨j, rfl⟩
  have hj := pow_mem_homogeneousPart
    (FoamHomogeneous.isDeg_pieceCell (k := k) [] (.dot 1 0) []).mem j
  rw [SetLike.mem_coe, Submodule.mem_comap, proj_of_mem hj]
  split_ifs with he'
  · simp [FoamGen.degree] at he'
    exact dot_pow_mem_bulletIdeal [] [] (Nat.not_lt.1 fun hlt => he j hlt (by omega))
  · exact zero_mem _

end FoamCat
