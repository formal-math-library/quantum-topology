/-
The shifts of an object that map to a complex up to homotopy.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Mathlib.Algebra.Homology.Single
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# The shifts of an object that see a complex

Up to homotopy a bounded complex receives nonzero maps from an object placed in a degree for
finitely many degrees only, and likewise sends them.  A complex bounded above may receive them for
infinitely many.

## Main results

* `KhovanovStudies.finite_hom_single`: finitely many degrees for maps into a bounded complex.
* `KhovanovStudies.finite_hom_to_single`: the same for maps out of one.
* `KhovanovStudies.exists_boundedAbove_infinite_hom`: infinitely many for a complex bounded above.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace KhovanovStudies

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]

/-- An object placed in a degree has a nonzero map up to homotopy to a bounded complex for finitely
many degrees only. -/
theorem finite_hom_single (X : BoundedHomotopyCategory V) (M : V) :
    {d : ℤ | ∃ f : (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single V (ComplexShape.up ℤ) d).obj M) ⟶ X.obj, f ≠ 0}.Finite := by
  refine Set.Finite.subset X.property fun d ⟨f, hf⟩ (h : IsZero (X.obj.as.X d)) => hf ?_
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective
    (Y := X.obj.as) f
  rw [show g = 0 from HomologicalComplex.from_single_hom_ext (h.eq_of_tgt _ _), Functor.map_zero]
  rfl

/-- A bounded complex has a nonzero map up to homotopy to an object placed in a degree for finitely
many degrees only. -/
theorem finite_hom_to_single (X : BoundedHomotopyCategory V) (M : V) :
    {d : ℤ | ∃ f : X.obj ⟶ (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single V (ComplexShape.up ℤ) d).obj M), f ≠ 0}.Finite := by
  refine Set.Finite.subset X.property fun d ⟨f, hf⟩ (h : IsZero (X.obj.as.X d)) => hf ?_
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient V (ComplexShape.up ℤ)).map_surjective
    (X := X.obj.as) f
  rw [show g = 0 from HomologicalComplex.to_single_hom_ext (h.eq_of_src _ _), Functor.map_zero]
  rfl

/-- A nonzero object repeated in every degree up to zero, without differential, is a complex
bounded above to which that object maps from infinitely many degrees, up to homotopy. -/
theorem exists_boundedAbove_infinite_hom {M : V} (hM : ¬ IsZero M) :
    ∃ C : CochainComplex V ℤ, (∀ p : ℤ, 0 < p → IsZero (C.X p)) ∧
      {d : ℤ | ∃ f : (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single V (ComplexShape.up ℤ) d).obj M) ⟶
          (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj C, f ≠ 0}.Infinite := by
  let C : CochainComplex V ℤ :=
    { X := fun p => if p ≤ 0 then M else 0
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => zero_comp }
  have hC : ∀ p : ℤ, p ≤ 0 → C.X p = M := fun p hp => if_pos hp
  refine ⟨C, fun p hp => ?_, (Set.Iic_infinite (0 : ℤ)).mono fun d hd => ?_⟩
  · change IsZero (if p ≤ 0 then M else 0)
    rw [if_neg (by omega)]
    exact isZero_zero V
  let g : (HomologicalComplex.single V (ComplexShape.up ℤ) d).obj M ⟶ C :=
    HomologicalComplex.mkHomFromSingle (eqToHom (hC d hd).symm) fun j _ => comp_zero
  refine ⟨(HomotopyCategory.quotient V (ComplexShape.up ℤ)).map g, fun h0 => hM ?_⟩
  have h1 := (HomotopyCategory.homotopyOfEq g 0 (h0.trans (Functor.map_zero _ _ _).symm)).comm d
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel d (d + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (d - 1) d from sub_add_cancel d 1)] at h1
  simp only [HomologicalComplex.single_obj_d, zero_comp, show ∀ i j, C.d i j = 0 from fun _ _ =>
    rfl, comp_zero, zero_add, HomologicalComplex.zero_f, g,
    HomologicalComplex.mkHomFromSingle_f] at h1
  rw [IsZero.iff_id_eq_zero, ← Iso.inv_hom_id
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) d M)]
  rw [← cancel_mono (eqToHom (hC d hd).symm), zero_comp, Category.assoc, h1, comp_zero]

end KhovanovStudies

end
