/-
Faithful braided functors reflect Δ-separable symmetric Frobenius algebras.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage

/-!
# Δ-separable symmetric Frobenius algebras under faithful functors

A braided functor that carries a twist to a twist carries Δ-separable symmetric Frobenius algebras
to such algebras.  If it is faithful, it also reflects them.

## Main results

* `FurtherTheory.RTDefect.isDeltaSeparableSymmetric_image_iff`
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat
open scoped CategoryTheory.Obj

universe v v' u u'

namespace FurtherTheory.RTDefect

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj

/-- The image of a Frobenius algebra under a faithful braided functor that carries the twist to the
twist is Δ-separable symmetric exactly when the algebra is. -/
theorem isDeltaSeparableSymmetric_image_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} (h : IsTwist θ) (h' : IsTwist θ') (F : C ⥤ D) [F.Braided] [F.Faithful]
    (hF : ∀ X, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) (A : C) [FrobeniusObj A] :
    (letI := twistPivotal θ' h'; IsDeltaSeparableSymmetric (F.obj A)) ↔
      (letI := twistPivotal θ h; IsDeltaSeparableSymmetric A) := by
  refine ⟨fun H => ?_, fun H => H.image h h' F hF⟩
  obtain ⟨h₁, h₂⟩ := (isDeltaSeparableSymmetric_iff_pairing h' (F.obj A)).1 H
  refine (isDeltaSeparableSymmetric_iff_pairing h A).2 ⟨F.map_injective ?_, F.map_injective ?_⟩
  · simpa only [Functor.obj.Δ_def, Functor.obj.μ_def, Category.assoc,
      Functor.Monoidal.δ_μ_assoc, ← F.map_comp, F.map_id] using h₁
  · simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc, ← hF A] at h₂
    have e : F.map (θ.hom.app A) ▷ F.obj A ≫ Functor.LaxMonoidal.μ F A A =
        Functor.LaxMonoidal.μ F A A ≫ F.map (θ.hom.app A ▷ A) :=
      Functor.LaxMonoidal.μ_natural_left F _ A
    rw [← Functor.LaxBraided.braided_assoc, reassoc_of% e, ← F.map_comp_assoc,
      ← F.map_comp_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc] at h₂
    have h₃ := (cancel_mono (Functor.OplaxMonoidal.η F)).1
      ((cancel_epi (Functor.LaxMonoidal.μ F A A)).1 h₂)
    simpa only [Category.assoc] using h₃

end FurtherTheory.RTDefect
