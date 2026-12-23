import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Localisation from a natural isomorphism

For `F ⊣ G` and a left adjoint `push` of `pull` in a diagram `A ⇄ B ⇄ D`, if the round trip of
the composite adjunction is isomorphic to the identity by some natural isomorphism, then the
counit of `F ⊣ G` at each `pull d` is a universal arrow for `pull` out of `F (G (pull d))`.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_counit_of_iso`: the criterion.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace LanglandsSpectral

variable {A : Type u₁} {B : Type u₂} {D : Type u₃} [Category.{v₁} A] [Category.{v₂} B]
  [Category.{v₃} D] {F : A ⥤ B} {G : B ⥤ A} {push : B ⥤ D} {pull : D ⥤ B}

/-- **Counits are universal as soon as some natural isomorphism undoes the round trip.** -/
theorem isUniversalArrowTo_counit_of_iso (a : F ⊣ G) (b : push ⊣ pull)
    (i : (pull ⋙ G) ⋙ (F ⋙ push) ≅ 𝟭 D) (d : D) :
    pull.IsUniversalArrowTo (a.counit.app (pull.obj d)) := by
  have : IsIso (a.comp b).counit := (a.comp b).isIso_counit_of_iso i
  have h : b.unit.app (F.obj (G.obj (pull.obj d))) ≫ pull.map ((a.comp b).counit.app d) =
      a.counit.app (pull.obj d) := by
    have hn := b.unit.naturality (a.counit.app (pull.obj d))
    dsimp at hn
    simp only [Adjunction.comp, Adjunction.mk'_counit, NatTrans.comp_app, Functor.comp_obj]
    dsimp
    simp only [Functor.map_comp, Category.id_comp, Category.comp_id]
    rw [← reassoc_of% hn, b.right_triangle_components, Category.comp_id]
  rw [← h]
  exact (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 (b.isUniversalArrowTo_unit _)

end LanglandsSpectral
