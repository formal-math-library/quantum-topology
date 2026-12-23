import Canon.Lemmas.Links3.Proofs.Category.UnitaryFusion
import Canon.Other.Proofs.Category.Unitary.MonoidalFunctor
import Canon.TensorCat.UnitaryModule

/-!
# Unitary functors

Some proofs use unitary structures `Canon.MonoidalUnitaryStructure` on monoidal categories, unitary
monoidal functors between them, and the restriction of such a structure to a full subcategory.

## Main results

* `Published3.Links.UnitaryFusion.isUnitaryFunctor_iff`: the unitary monoidal functors are the
  official ones that are `ℂ`-linear.
* `Published3.Links.UnitaryFusion.isDaggerFunctor_iff_eq_restrict`: the restricted structure is the
  one for which the inclusion of the subcategory is an official dagger functor.
-/

universe v v' u u'

open CategoryTheory

namespace Published3.Links.UnitaryFusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]

/-- **Unitary monoidal functors.** A monoidal functor is unitary for two unitary structures in the
sense of the proofs exactly when it is `ℂ`-linear and a unitary monoidal functor in the official
sense, for the daggers of the two structures. -/
theorem isUnitaryFunctor_iff (U : Canon.MonoidalUnitaryStructure C)
    (V : Canon.MonoidalUnitaryStructure D) (F : C ⥤ D) [F.Monoidal] :
    letI := daggerCategory U
    letI := daggerCategory V
    U.IsUnitaryFunctor V F ↔
      (F.Additive ∧ F.Linear ℂ) ∧ TensorCat.IsUnitaryMonoidalFunctor F := by
  let _ := daggerCategory U
  let _ := daggerCategory V
  constructor
  · intro h
    have h0 : ∀ {X Y : C} (f g : X ⟶ Y), F.map (f + g) = F.map f + F.map g := fun f g => by
      simpa using h.map_linear 1 f g
    have hF : F.Additive := ⟨h0 _ _⟩
    refine ⟨⟨hF, ⟨fun f z => ?_⟩⟩, fun _ _ => h.map_dagger, h.dagger_μ, h.dagger_ε⟩
    simpa using h.map_linear z f 0
  · rintro ⟨⟨hF, hF'⟩, h1, h2, h3⟩
    exact ⟨fun z f g => by rw [F.map_add, F.map_smul], fun f => h1 f, h2, h3⟩

/-- **Restricted unitary structures.** A unitary structure on a full monoidal subcategory is the
restriction of one on the whole category exactly when the inclusion is a dagger functor in the
official sense. -/
theorem isDaggerFunctor_iff_eq_restrict (U : Canon.MonoidalUnitaryStructure C)
    (P : ObjectProperty C) [P.IsMonoidal] (V : Canon.MonoidalUnitaryStructure P.FullSubcategory) :
    letI := daggerCategory U
    letI := daggerCategory V
    TensorCat.IsDaggerFunctor P.ι ↔ V = U.restrict P := by
  let _ := daggerCategory U
  let _ := daggerCategory V
  constructor
  · intro h
    have h1 : @V.dagger = @(U.restrict P).dagger := by
      funext X Y f
      exact ObjectProperty.hom_ext P (h f)
    cases V
    cases h1
    rfl
  · rintro rfl
    exact fun _ _ _ => rfl

end Published3.Links.UnitaryFusion
