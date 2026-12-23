import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology

/-!
# Orthogonality detected by maps from the shifts of the unit

In the homotopy category of modules over a semifree algebra an object without maps from the
negative shifts of the unit has no maps to one without maps from the others: this is the
orthogonality of the standard t-structure, homology being maps from the shifts of the unit.

## Main results

* `LanglandsSpectral.RankOne.eq_zero_of_forall_unitShift_hom`
-/

universe u

open DerivedGeometry
open CategoryTheory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace LanglandsSpectral.RankOne


variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  [Preadditive (hoFunctor.obj (moduleCategory R))]

/-- **Orthogonality**: an object without maps from the negative shifts of the unit has no maps to
one without maps from the others. -/
theorem eq_zero_of_forall_unitShift_hom {X Y : hoFunctor.obj (moduleCategory R)}
    (hX : ∀ n : ℤ, n < 0 → ∀ f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      hoFunctor.obj (moduleCategory R)) ⟶ X, f = 0)
    (hY : ∀ n : ℤ, 0 ≤ n → ∀ f : (hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) :
      hoFunctor.obj (moduleCategory R)) ⟶ Y, f = 0) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x, hoObj x = X := ⟨X.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y, hoObj y = Y := ⟨Y.as.as, rfl⟩
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject y
  have := quasicategory_moduleCategory R
  obtain ⟨g', hg'⟩ := exists_homMk_chainMapEdge
    (0 : (hoObj (moduleObject R P) : hoFunctor.obj (moduleCategory R)) ⟶ hoObj (moduleObject R Q))
  obtain ⟨g, rfl⟩ := exists_homMk_chainMapEdge f
  rw [← hg']
  exact homMk_chainMapEdge_eq_iff.2 (QuotientAddGroup.eq_iff_sub_mem.2
    (SemifreeModule.homCycles_le_homBoundaries (IsSemifree.deg_eq_bot R.2)
      (fun i hi => (forall_hom_shift_unit_eq_zero_iff R i _).1 (hX i hi))
      (fun i hi => (forall_hom_shift_unit_eq_zero_iff R i _).1 (hY i hi)) (g - g').2))

end LanglandsSpectral.RankOne

end
