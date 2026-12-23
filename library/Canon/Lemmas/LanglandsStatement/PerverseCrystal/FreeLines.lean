import Canon.Lemmas.DerivedGeometry.FreeFamilyGenerators
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Components
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointSimple

/-!
# Free crystals whose values are lines

The value of a free crystal on generators of degree zero is a line when it has one generator, and
that of the structure crystal of some components when the point lies in one of them.

## Main results

* `LanglandsStatement.valueIsLine_freeFamilySheaf_iff`: free crystals;
* `LanglandsStatement.valueIsLine_componentCrystal_iff`: structure crystals of components.
-/

universe u

open CategoryTheory

noncomputable section

namespace LanglandsStatement

open DerivedGeometry Simplicial SSet Opposite

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : ClassicalPrestack k} {d : ℕ}
  {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}

/-- A value that is free on generators of degree zero is a line exactly when there is one of
them. -/
theorem valueIsLine_iff_of_free (hy : IsSmoothQuasiFiniteChart X d y)
    {F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌} {ι : Type u}
    (h : tupleOf (Prestack.sectionValue X.deRham F y) = freeSectionTuple (fun _ : ι => 0)
      (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y))) :
    ValueIsLine X F y ↔ Nonempty (Unique ι) := by
  have := hy.1.isDomain
  rw [valueIsLine_iff (M := freeZero _ ι) h, exists_generator_free_iff]
  refine and_iff_right fun n hn => ?_
  unfold ValueVanishes
  rw [h]
  exact fun _ => (homologyVanishes_free_iff hy.1.discrete _ n).2 fun _ => hn.symm

/-- The value at a chart of a free crystal has homology exactly in the degrees of the generators. -/
theorem valueVanishes_freeFamilySheaf_iff (hy : IsSmoothQuasiFiniteChart X d y) {ι : Type u}
    (deg : ι → ℤ) (n : ℤ) :
    ValueVanishes X (Prestack.freeFamilySheaf deg X.deRham) y n ↔ ∀ i, deg i ≠ n := by
  have := hy.1.isDomain
  unfold ValueVanishes
  rw [Prestack.tupleOf_sectionValue_freeFamilySheaf]
  exact ⟨fun h => (homologyVanishes_free_iff hy.1.discrete _ n).1 (h (0 : Fin 1)),
    fun h _ => (homologyVanishes_free_iff hy.1.discrete _ n).2 h⟩

/-- The value at a chart of a free crystal on generators of degree zero is a line exactly when there
is one of them. -/
theorem valueIsLine_freeFamilySheaf_iff (hy : IsSmoothQuasiFiniteChart X d y) (ι : Type u) :
    ValueIsLine X (Prestack.freeFamilySheaf (fun _ : ι => 0) X.deRham) y ↔ Nonempty (Unique ι) :=
  valueIsLine_iff_of_free hy (Prestack.tupleOf_sectionValue_freeFamilySheaf _ _ y)

/-- The value at a chart of the structure crystal of some components is a line exactly when the
chart lies in one of them. -/
theorem valueIsLine_componentCrystal_iff (hy : IsSmoothQuasiFiniteChart X d y) {S : Set X.obj}
    (hS : ∀ {a b : X.obj}, (a ⟶ b) → (a ∈ S ↔ b ∈ S)) :
    ValueIsLine X (componentCrystal X hS 0) y ↔ deRhamPointObject X y ∈ S := by
  rw [valueIsLine_iff_of_free hy (tupleOf_sectionValue_componentCrystal X hS 0 y)]
  exact ⟨fun ⟨h⟩ => h.default.2, fun h => ⟨⟨⟨⟨⟩, h⟩⟩, fun _ => rfl⟩⟩

end LanglandsStatement

end
