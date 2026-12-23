/-
Equivalences between categories with duals.
-/
import Canon.Lemmas.CategoryTheory.Dagger.UnitaryPairing
import Canon.Lemmas.FurtherTheorems.NormalTangle.Retract
import Canon.Lemmas.TensorCat.Functor

/-!
# Equivalences between categories with duals

The inverse of an equivalence that respects the structure of categories with duals respects it too,
if each object is the image of some object up to a unitary isomorphism.

## Main results

* `CategoryTheory.Functor.mapLeftDualIso_hom_of_natTrans`: the comparison isomorphisms with duals of
  two monoidal functors.
* `FurtherTheorems.CategoryWithDuals.IsFunctor.inverse`: inverses respect the structure.
* `FurtherTheorems.CategoryWithDuals.IsFunctor.exists_inverse`: there is such an inverse.
-/

universe v u v₁ u₁

open CategoryTheory MonoidalCategory PivotalWord
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A monoidal transformation between monoidal functors respects their comparison isomorphisms with
duals. -/
theorem CategoryTheory.Functor.mapLeftDualIso_hom_of_natTrans {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [LeftRigidCategory C] {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    [LeftRigidCategory D] {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (u : F ⟶ G)
    [NatTrans.IsMonoidal u] (A : C) :
    (F.mapLeftDualIso A).hom = u.app (ᘁA : C) ≫ (G.mapLeftDualIso A).hom ≫ (ᘁ(u.app A)) := by
  refine leftDualIso_hom_eq (F.mapExactPairing (ᘁA : C) A) _ _ ?_
  have h : u.app (𝟙_ C) ≫ η G = η F := by
    rw [← cancel_epi (ε F), reassoc_of% NatTrans.IsMonoidal.unit (τ := u)]
    simp
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    whiskerLeft_mapLeftDualIso, ← MonoidalCategory.tensorHom_def_assoc,
    ← reassoc_of% NatTrans.IsMonoidal.tensor (τ := u), ← u.naturality_assoc, h]
  rfl

namespace FurtherTheorems.CategoryWithDuals

variable {k : ℕ} {C : CategoryWithDuals.{v, u} k} {D : CategoryWithDuals.{v₁, u₁} k}

/-- A morphism is unitary if its image under a faithful functor that respects the structure is. -/
theorem IsFunctor.isUnitary_of_map {F : C ⥤ D} [F.Monoidal] [F.Faithful] (hF : C.IsFunctor D F)
    {X Y : C} {f : X ⟶ Y} (h : IsUnitary (F.map f)) : IsUnitary f :=
  ⟨F.map_injective (by rw [F.map_comp, hF.1, h.hom_dagger_id, F.map_id]),
    F.map_injective (by rw [F.map_comp, hF.1, h.dagger_hom_id, F.map_id])⟩

/-- The inverse of an equivalence that respects the structure respects it too, if the counit is
unitary. -/
theorem IsFunctor.inverse {E : C ≌ D} [E.functor.Monoidal] (hF : C.IsFunctor D E.functor)
    (hE : ∀ Q, IsUnitary (E.counit.app Q)) :
    letI := E.inverseMonoidal
    D.IsFunctor C E.inverse := by
  let _ := E.inverseMonoidal
  have := TensorCat.isMonoidal_inverseMonoidal E
  have hE' (Q) : IsUnitary (E.counitInv.app Q) := IsUnitary.inv (e := E.counitIso.app Q) (hE Q)
  have uF : E.functor.IsUnitaryMonoidal := ⟨hF.2.1, hF.2.2.1⟩
  have hd {X Y : D} (f : X ⟶ Y) : E.inverse.map f† = (E.inverse.map f)† := by
    refine E.functor.map_injective ?_
    rw [hF.1, E.fun_inv_map, E.fun_inv_map, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_comp, Category.assoc]
    exact congrArg₂ (fun a b => a ≫ f† ≫ b)
      (IsUnitary.dagger_inv (e := E.counitIso.app Y) (hE Y)).symm
      (IsUnitary.dagger_hom (e := E.counitIso.app X) (hE X)).symm
  have h1 : IsUnitary (ε E.inverse) := hF.isUnitary_of_map <| by
    rw [(Iso.eq_comp_inv (E.counitIso.app _)).2 E.functor_map_ε_inverse_comp_counit_app]
    exact (uF.isUnitary_ε.inv (e := Functor.Monoidal.εIso E.functor)).comp (hE' _)
  have h2 (X Y : D) : IsUnitary (μ E.inverse X Y) := hF.isUnitary_of_map <| by
    rw [(Iso.eq_comp_inv (E.counitIso.app _)).2
      (E.functor_map_μ_inverse_comp_counit_app_tensor X Y)]
    exact (((uF.isUnitary_μ _ _).inv (e := Functor.Monoidal.μIso E.functor _ _)).comp
      ((hE X).tensorHom (hE Y))).comp (hE' _)
  have uG : E.inverse.IsUnitaryMonoidal := ⟨h1, h2⟩
  refine ⟨hd, h1, h2, (E.inverse.isPivotal_iff_isUnitary hd).2 fun X => hF.isUnitary_of_map ?_,
    fun hk X Y => ?_⟩
  · have : (𝟭 D).IsUnitaryMonoidal := ⟨.id _, fun _ _ => .id _⟩
    rw [(Iso.eq_comp_inv (E.functor.mapLeftDualIso _)).2
      (E.inverse.mapLeftDualIso_comp_hom E.functor X).symm,
      Functor.mapLeftDualIso_hom_of_natTrans E.counit]
    exact ((hE _).comp ((((𝟭 D).isPivotal_iff_isUnitary fun _ => rfl).1 (.id D) X).comp
      (ExactPairing.isUnitary_leftAdjointMate (hE X)))).comp
        (((E.functor.isPivotal_iff_isUnitary hF.1).1 hF.2.2.2.1 _).inv)
  · let _ := C.braidedCategory hk
    let _ := D.braidedCategory hk
    let _ : E.functor.Braided := { toMonoidal := inferInstance, braided := hF.2.2.2.2 hk }
    exact (TensorCat.inverseBraided E).braided X Y

/-- An equivalence that respects the structure has an inverse that respects it, if each object is
the image of some object up to a unitary isomorphism. -/
theorem IsFunctor.exists_inverse {F : C ⥤ D} [F.Monoidal] [F.IsEquivalence] (hF : C.IsFunctor D F)
    (h : ∀ Q : D, ∃ (W : C) (e : F.obj W ≅ Q), IsUnitary e.hom) :
    ∃ (G : D ⥤ C) (_ : G.Monoidal) (u : G ⋙ F ≅ 𝟭 D), D.IsFunctor C G ∧
      NatTrans.IsMonoidal u.hom ∧ ∀ Q, IsUnitary (u.hom.app Q) := by
  choose W e he using h
  let G : D ⥤ C :=
    { obj := W
      map f := F.preimage ((e _).hom ≫ f ≫ (e _).inv)
      map_id Q := F.map_injective (by simp)
      map_comp f g := F.map_injective (by simp) }
  let E : C ≌ D := .mk F G (NatIso.ofComponents (fun X => F.preimageIso (e (F.obj X)).symm)
    fun f => F.map_injective (by simp [G])) (NatIso.ofComponents e fun f => by simp [G])
  let _ : E.functor.Monoidal := ‹F.Monoidal›
  let _ := E.inverseMonoidal
  have := TensorCat.isMonoidal_inverseMonoidal E
  exact ⟨E.inverse, inferInstance, E.counitIso, IsFunctor.inverse (E := E) hF he,
    (inferInstance : NatTrans.IsMonoidal E.counit), he⟩

end FurtherTheorems.CategoryWithDuals
