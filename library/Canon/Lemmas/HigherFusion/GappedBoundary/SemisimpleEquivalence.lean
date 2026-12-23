/-
Semisimple linear categories that are equivalent as categories are linearly equivalent.
-/
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Linear equivalences from equivalences of semisimple categories

Over an algebraically closed field a semisimple linear category is determined, up to linear
equivalence, by the set of classes of its simple objects, which every equivalence of categories
preserves. So a semisimple category equivalent to another one, by an equivalence not assumed
linear, is linearly equivalent to it.

## Main results

* `HigherFusion.exists_linear_equivalence_of_equivalence`
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat

namespace HigherFusion

universe w v u₁ u₂

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [HasFiniteBiproducts C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [IsLocallyFinite k D]
  [IsSemisimple D] [HasFiniteBiproducts D]

/-- Semisimple linear categories that are equivalent as categories are linearly equivalent. -/
theorem exists_linear_equivalence_of_equivalence (e : C ≌ D) :
    ∃ F : C ⥤ D, F.IsEquivalence ∧ F.Additive ∧ F.Linear k := by
  classical
  let X : SimpleClass C → C := fun s => s.out
  let Y : SimpleClass C → D := fun s => e.functor.obj (X s)
  have hX : ∀ s, Simple (X s) := fun s => inferInstance
  have hY : ∀ s, Simple (Y s) := fun s => by
    have := hX s
    exact simple_obj e.functor _
  have iX : ∀ s t, Nonempty (X s ≅ X t) → s = t := fun s t h =>
    (Quotient.out_eq s).symm.trans
      ((Quotient.sound (s := simpleSetoid C) (a := Quotient.out s) (b := Quotient.out t) h).trans
        (Quotient.out_eq t))
  have iY : ∀ s t, Nonempty (Y s ≅ Y t) → s = t := fun s t ⟨i⟩ =>
    iX s t ⟨e.functor.preimageIso i⟩
  have sX : ∀ Z : C, Simple Z → ∃ s, Nonempty (Z ≅ X s) := fun Z hZ => by
    obtain ⟨f⟩ : Nonempty (Z ≅ (SimpleClass.mk Z).out) :=
      (simpleSetoid C).iseqv.symm (Quotient.mk_out (s := simpleSetoid C) ⟨Z, hZ⟩)
    exact ⟨_, ⟨f⟩⟩
  have sY : ∀ Z : D, Simple Z → ∃ s, Nonempty (Z ≅ Y s) := fun Z hZ => by
    obtain ⟨s, ⟨f⟩⟩ := sX (e.inverse.obj Z) (simple_obj e.inverse Z)
    exact ⟨s, ⟨(e.counitIso.app Z).symm ≪≫ e.functor.mapIso f⟩⟩
  obtain ⟨F, _, _, -⟩ := exists_equivalence_of_families
    (FSymbol.homOrthogonal_of_simple (k := k) X hX iX)
    (fun s => have := hX s; IsLocallyFinite.bijective_algebraMap_end k (X s)) Y
    (FSymbol.homOrthogonal_of_simple (k := k) Y hY iY)
    (fun s => have := hY s; IsLocallyFinite.bijective_algebraMap_end k (Y s))
    (FSymbol.nonempty_decomposition_of_simple (k := k) X sX)
    (FSymbol.nonempty_decomposition_of_simple (k := k) Y sY)
  exact ⟨F.functor, inferInstance, inferInstance, inferInstance⟩

end HigherFusion
