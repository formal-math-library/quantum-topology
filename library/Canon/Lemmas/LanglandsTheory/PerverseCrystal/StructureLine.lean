import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.UnitHomology

/-!
# The values of the structure crystal at charts

At every smooth chart the value of the structure crystal is a line in degree zero.

## Main results

* `LanglandsTheory.valueIsLine_structureSheaf`
* `LanglandsTheory.structureSheaf_value_degree`
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] (X : ClassicalPrestack k) {d : ℕ}
  {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- At a smooth chart the structure crystal has homology in degree zero alone. -/
theorem structureSheaf_value_degree [IsAlgClosed k] (hy : IsSmoothQuasiFiniteChart X d y) (m : ℤ) :
    ValueVanishes X (Prestack.structureSheaf X.deRham) y m ↔ m ≠ 0 := by
  have := hy.1.isDomain
  unfold ValueVanishes
  rw [Prestack.tupleOf_sectionValue_structureSheaf]
  refine ⟨fun h hm => ?_, fun hm a => ?_⟩
  · subst hm
    exact not_unit_homologyVanishes _ (h (0 : Fin 1))
  · have := hy.1.discrete m hm
    exact unit_homologyVanishes _

/-- At a smooth chart the value of the structure crystal is a line in degree zero. -/
theorem valueIsLine_structureSheaf [IsAlgClosed k] (hy : IsSmoothQuasiFiniteChart X d y) :
    ValueIsLine X (Prestack.structureSheaf X.deRham) y := by
  refine ⟨fun m => (structureSheaf_value_degree X hy m).2, ?_⟩
  have := hy.1.isDomain
  rw [Prestack.tupleOf_sectionValue_structureSheaf]
  intro t a
  exact ⟨unitGenerator _, unitGenerator_mem _, unitGenerator_notMem _,
    (unit_cyclic _).trans le_sup_left⟩

end LanglandsTheory

end
