/-
The formula for the copairing of a BP Hopf algebra follows from the other axioms.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Free
import Canon.Lemmas.CategoryTheory.Monoidal.RibbonCopairing

/-!
# The formula for the copairing of a BP Hopf algebra

The formula `(r6)` for the copairing is the formula `(r8)` for the coproduct of the inverse ribbon
morphism, applied to the unit.  So among the relations of a BP Hopf algebra it is a consequence of
the others.

## Main results

* `HandleCalculus.BP.copairing_eq_of_comul`: `(r6)` from `(r8)` in a braided monoidal category.
* `CategoryTheory.FreeBPHopfCat.congr_copairing_eq`: `(r6)` from `(r8)` for words.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace HandleCalculus.BP

open BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C} [MonObj X]

/-- The monodromy of a pair, applied to the units, is the pair. -/
@[reassoc]
theorem one_monodromy (w : 𝟙_ C ⟶ X ⊗ X) :
    (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) ≫ monodromy w = w :=
  (Category.assoc _ _ _).symm.trans (RibbonCopairing.one_monodromy w)

/-- `(r6)` is `(r8)` applied to the unit. -/
theorem copairing_eq_of_comul [BraidedCategory C] {d : X ⟶ X ⊗ X}
    (hd : η[X] ≫ d = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) (v : X ≅ X) (w : 𝟙_ C ⟶ X ⊗ X)
    (h : v.inv ≫ d = d ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    w = η[X] ≫ v.inv ≫ d ≫ (v.hom ⊗ₘ v.hom) := by
  have hb : (η[X] ⊗ₘ η[X]) ≫ (β_ X X).inv = η[X] ⊗ₘ η[X] := by
    rw [Iso.comp_inv_eq, BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
      unitors_equal]
    simp
  rw [reassoc_of% h, reassoc_of% hd, reassoc_of% hb, one_monodromy_assoc, tensorHom_comp_tensorHom]
  simp

end HandleCalculus.BP

namespace CategoryTheory.FreeBPHopfCat

open PROB PROB.Presented

variable {R : ∀ a b : ℕ, Word Op a b → Word Op a b → Prop}

attribute [local simp] PROB.Presented.associator_eq PROB.Presented.leftUnitor_eq
  PROB.Presented.rightUnitor_eq

/-- For words, the relation `(r6)` follows from `(r8)`, the monoid laws, the coproduct of the unit
and the inverse laws of the ribbon morphism. -/
theorem congr_copairing_eq (mul_assoc : Congr R ((μw.tensor iw).comp μw) ((iw.tensor μw).comp μw))
    (one_mul : Congr R ((ηw.tensor iw).comp μw) iw) (mul_one : Congr R ((iw.tensor ηw).comp μw) iw)
    (one_comul : Congr R (ηw.comp Δw) (ηw.tensor ηw)) (ribbon_ribbonInv : Congr R (vw.comp v'w) iw)
    (ribbonInv_ribbon : Congr R (v'w.comp vw) iw)
    (ribbonInv_comul : Congr R (v'w.comp Δw)
      (Δw.comp ((Word.braidInv 1 1).comp (monodromyWord.comp (v'w.tensor v'w))))) :
    Congr R ww (ηw.comp (v'w.comp (Δw.comp (vw.tensor vw)))) := by
  let M : MonObj (PROB.Presented.mk 1 : PROB.Presented R) :=
    { one := homMk ηw
      mul := homMk μw
      one_mul := by
        refine (homMk_sound one_mul).trans ?_
        simp
        rfl
      mul_one := by
        refine (homMk_sound mul_one).trans ?_
        simp
        rfl
      mul_assoc := by
        refine (homMk_sound mul_assoc).trans ?_
        simp
        exact (Category.id_comp _).symm }
  let v : (PROB.Presented.mk 1 : PROB.Presented R) ≅ PROB.Presented.mk 1 :=
    ⟨homMk vw, homMk v'w, homMk_sound ribbon_ribbonInv, homMk_sound ribbonInv_ribbon⟩
  have hm : BPHopfObj.monodromy (X := (PROB.Presented.mk 1 : PROB.Presented R)) (homMk ww) =
      homMk monodromyWord := by
    simp only [BPHopfObj.monodromy, BPHopfObj.insertCopairing, PROB.Presented.rightUnitor_eq,
      PROB.Presented.associator_eq, eqToIso.inv, eqToIso.hom, eqToHom_refl]
    erw [Category.id_comp, Category.comp_id, Category.comp_id]
    rfl
  refine homMk_eq_iff.1 (HandleCalculus.BP.copairing_eq_of_comul
    (X := (PROB.Presented.mk 1 : PROB.Presented R)) (d := homMk Δw) ?_ v (homMk ww) ?_)
  · exact (homMk_sound one_comul).trans (Category.id_comp _).symm
  · rw [hm]
    exact homMk_sound ribbonInv_comul

end CategoryTheory.FreeBPHopfCat
