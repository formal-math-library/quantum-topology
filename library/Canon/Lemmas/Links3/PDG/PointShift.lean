import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.FieldTwo

/-!
# The field with two elements and its shift

Over the field with two elements, seen as a p-DG algebra at `p = 2`, the field in degree zero is
not isomorphic to its shift by one: the modules differ, and so do their images in the derived
category.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

open _root_.PDG

/-- A p-DG module over the field with two elements in which the piece of degree one is not zero. -/
def HasDegreeOne (M : Mod FieldTwo.base) : Prop :=
  ∃ m ∈ M.grading 1, m ≠ 0

/-- The shift of the field by one has a piece of degree one. -/
theorem hasDegreeOne_point_shift : HasDegreeOne (FieldTwo.point.shift 1) :=
  ⟨(1 : ZMod 2), FieldTwo.mem_degreeZero.2 fun h => absurd (sub_self 1) h,
    show (1 : ZMod 2) ≠ 0 by decide⟩

/-- The field has no piece of degree one. -/
theorem not_hasDegreeOne_point : ¬ HasDegreeOne FieldTwo.point :=
  fun ⟨_, hm, h0⟩ => h0 (FieldTwo.mem_degreeZero.1 hm one_ne_zero)

/-- In the derived category the field is not isomorphic to its shift by one. -/
theorem isEmpty_point_shift_iso :
    IsEmpty (toDerived (FieldTwo.point.shift 1) ≅ toDerived FieldTwo.point) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e'⟩ := Ground.nonempty_iso_of_toDerived_iso (A := FieldTwo.base) Function.bijective_id e
  obtain ⟨f, hf⟩ := (toHomotopy FieldTwo.base).map_surjective e'.hom
  obtain ⟨g, hg⟩ := (toHomotopy FieldTwo.base).map_surjective e'.inv
  have h0 : ∀ x : ZMod 2, f.toLinearMap x = (0 : ZMod 2) := fun x => by
    have h1 := f.map_mem 1 x (FieldTwo.mem_degreeZero.2 fun h => absurd (sub_self 1) h)
    exact FieldTwo.mem_degreeZero.1 h1 one_ne_zero
  have h2 : (toHomotopy FieldTwo.base).map (g ≫ f) = (toHomotopy FieldTwo.base).map (𝟙 _) := by
    rw [CategoryTheory.Functor.map_comp, hf, hg, e'.inv_hom_id, CategoryTheory.Functor.map_id]
  obtain ⟨h, -, hh⟩ := (functor_map_eq_iff _ _).1 h2
  have h3 : f.toLinearMap (g.toLinearMap (1 : ZMod 2)) - (1 : ZMod 2) = 0 :=
    (hh (1 : ZMod 2)).trans (by simp [Finset.sum_range_succ])
  have h4 : (0 : ZMod 2) - 1 = 0 :=
    (congrArg (fun x : ZMod 2 => x - 1) (h0 (g.toLinearMap (1 : ZMod 2)))).symm.trans h3
  exact absurd h4 (by decide)

end Published3.PDG

end
