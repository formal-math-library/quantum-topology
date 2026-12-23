import Canon.Lemmas.FurtherTheory.FdPartExamples.Cells
import Canon.Lemmas.HigherCat.FullyDualizablePart

/-!
# Test objects for the fully dualizable part

For `j = 1`, `2`, `3` the natural numbers, as cells of dimension `j` of a symmetric monoidal
3-category with one cell in each dimension below `j` and only identities above, are a fully
dualizable 3-category exactly for `j = 3`; for `j = 1` and `2` the fully dualizable part is the
point.

## Main results

* `FurtherTheory.FdPartExamples.isFullyDualizablePart_zero`
* `FurtherTheory.FdPartExamples.isFullyDualizableCategory_cells_three`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.FdPartExamples

/-- The point is a fully dualizable 3-category. -/
theorem isFullyDualizableCategory_point :
    IsFullyDualizableCategory ((gammaConst 3).obj (AddCommMonCat.of PUnit.{1})) :=
  ⟨isSymmetricMonoidalComplete_gammaConst 3 PUnit.{1},
    fun _ => admitsAdjoints_of_degenerate fun _ =>
      ⟨fun _ => PUnit.unit, funext fun _ => rfl⟩,
    fun _ _ _ => admitsAdjoints_of_degenerate fun _ => ⟨fun _ => PUnit.unit, funext fun _ => rfl⟩⟩

/-- The example with natural numbers as 3-morphisms is fully dualizable: nothing is asked of
3-morphisms. -/
theorem isFullyDualizableCategory_cells_three :
    IsFullyDualizableCategory (cells 3 le_rfl) :=
  ⟨isSymmetricMonoidalComplete_cells three_pos le_rfl,
    fun _ => admitsAdjoints_delooping_cells three_pos le_rfl, fun j hj hj' => by
      interval_cases j
      · exact admitsAdjoints_one_cells (by decide) le_rfl
      · exact admitsAdjoints_of_degenerate fun f => ⟨fun _ => 0,
          (subsingleton_cells le_rfl (1 : ℕ) ⟨2, by decide⟩ (by rfl) _).elim _ _⟩⟩

/-- The zero inclusion of the point. -/
abbrev zeroCells (j : ℕ) (h : j ≤ 3) :
    (gammaConst 3).obj (AddCommMonCat.of PUnit.{1}) ⟶ cells j h :=
  gammaMonoid.zeroTrans _ _

/-- A functor to `cells j`, for `j = 1` or `2`, from a 3-category with duals factors uniquely
through the zero inclusion. -/
theorem existsUnique_comp_zeroCells {j : ℕ} (hj : 0 < j) (hj' : j < 3) (h : j ≤ 3)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsFullyDualizableCategory D)
    (T : D ⟶ cells j h) : ∃! κ, κ ≫ zeroCells j h = T := by
  refine ⟨gammaMonoid.zeroTrans D _, (eq_zeroTrans_of_admitsAdjoints hj h (hD.2.2 j hj hj') T).symm,
    fun κ _ => ?_⟩
  ext m K Δ s
  exact funext fun _ => rfl

/-- For `j = 1` and `2` the fully dualizable part of `cells j` is the point. -/
theorem isFullyDualizablePart_zero {j : ℕ} (hj : 0 < j) (hj' : j < 3) (h : j ≤ 3) :
    IsFullyDualizablePart (zeroCells j h) := by
  have : Mono (zeroCells j h) := ⟨fun a b _ => by
    ext m K Δ s
    exact funext fun _ => rfl⟩
  exact ⟨isSymmetricMonoidalComplete_cells hj h, IsFullyDualizablePart.isSubcategory_of_mono _
    (fun _ _ _ _ _ _ e => e) isFullyDualizableCategory_point,
    fun D' ι' h' => (existsUnique_comp_zeroCells hj hj' h h'.2 ι').exists⟩

end FurtherTheory.FdPartExamples
