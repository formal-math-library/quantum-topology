import Canon.Lemmas.HigherCat.BarGamma

/-!
# Parallel cells of the bar construction

In the `Γ`-object of the k-fold bar construction of a commutative monoid, the cells of a
shape with a `0` are all equal, and the cells of the shape `(1, …, 1)` are the elements of
the monoid. So any two cells of the top dimension have the same source and the same target,
and for the natural numbers there are two distinct such cells: a test object for
constructions on pairs of parallel cells.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

namespace barGamma

variable {k : ℕ}

/-- In the `Γ`-object of the bar construction any two cells, at `⟨1⟩`, of a shape with a `0`
are equal. -/
theorem cell_eq_of_len_eq_zero {A : Type u} [AddCommMonoid A] {K : Fin k → SimplexCategory}
    {i : Fin k} (h : (K i).len = 0)
    (c c' : ((((barGamma k).obj (AddCommMonCat.of A)).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    c = c' := by
  funext j
  exact (boxSubmonoid.eq_zero_of_len_eq_zero (A := A) (m := K) h (c j)).trans
    (boxSubmonoid.eq_zero_of_len_eq_zero (A := A) (m := K) h (c' j)).symm

/-- In the `Γ`-object of the bar construction of the natural numbers there are two distinct
cells, at `⟨1⟩`, of the shape `(1, …, 1)`. -/
theorem exists_cell_ne {K : Fin k → SimplexCategory} (hK : K = fun _ => ⦋1⦌) :
    ∃ c c₀ : ((((barGamma k).obj (AddCommMonCat.of ℕ)).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      c ≠ c₀ := by
  obtain ⟨f, hf⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ) hK).2 1
  refine ⟨fun _ => f, fun _ => 0, fun h => ?_⟩
  have h0 : f = 0 := congrFun h 0
  rw [h0] at hf
  exact zero_ne_one hf

end barGamma

end HigherCat
