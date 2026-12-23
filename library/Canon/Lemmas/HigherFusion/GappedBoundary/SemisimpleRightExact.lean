/-
Additive functors out of a semisimple category preserve finite colimits, whatever the target.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleKelly
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Linear functors out of a semisimple category are right exact

In a locally finite semisimple category every short exact sequence splits, so every cokernel
is given by equations and is preserved by every additive functor, into any preadditive
category. In particular every linear functor from a finite semisimple category to a
`k`-linear category with finite colimits is a 1-morphism of `Cat_ℂ`.

* `HigherFusion.isRightExactLinear_of_isSemisimple`.
* `HigherFusion.exists_split_of_idempotent`: with coequalizers, idempotents split.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u v' u'

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

/-- A linear functor from a locally finite semisimple category to any linear category is right
exact linear. -/
theorem isRightExactLinear_of_isSemisimple {E : Type u} [Category.{v} E] [Preadditive E]
    [Linear k E] [HasZeroObject E] (F : C ⥤ E) [F.Additive] [F.Linear k] : IsRightExactLinear k F :=
  ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple (k := k) F⟩

/-- In a category with coequalizers every idempotent splits. -/
theorem exists_split_of_idempotent {L : Type u'} [Category.{v'} L] [HasCoequalizers L] {X : L}
    (p : X ⟶ X) (hp : p ≫ p = p) :
    ∃ (Y : L) (i : Y ⟶ X) (e : X ⟶ Y), i ≫ e = 𝟙 Y ∧ e ≫ i = p := by
  refine ⟨coequalizer p (𝟙 X), coequalizer.desc p (by simp [hp]), coequalizer.π p (𝟙 X), ?_,
    coequalizer.π_desc _ _⟩
  apply coequalizer.hom_ext
  rw [coequalizer.π_desc_assoc, Category.comp_id, coequalizer.condition, Category.id_comp]

end HigherFusion
