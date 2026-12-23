/-
The functor from a tensor category to the equivariant objects of its de-equivariantization.
-/
import Canon.Lemmas.TensorCat.Gauging.FreeEquivariant
import Canon.Published2.DeEquivariantization.FreeEquivariantTensor

/-!
# Free modules as equivariant modules

Let `A` be the algebra of functions on a finite group `G` in a tensor category `D` over the
representations of `G`.  The proofs send an object `X` to the free module `A ⊗ X` with the action of
`G` by the translations of `A`, and so does the official functor.

## Main results

* `Published2.Links.TensorCat.freeEquivariantIso`: the two functors agree.
* `Published2.Links.TensorCat.isMonoidal_freeEquivariantIso`: their tensor structures agree.
-/

open CategoryTheory MonoidalCategory

universe v₁ u₁ u

namespace Published2.Links.TensorCat

open _root_.TensorCat _root_.TensorCat.Gauging

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [IsIdempotentComplete D]
  (T : CentralFunctor (Rep.FinDim k G) D)

omit [IsIdempotentComplete D] in
/-- The translations of the free module `A ⊗ X` agree. -/
theorem freeTranslate_hom_hom (g : G) (X : D) :
    (freeTranslate T g X).hom.hom = (T.regularTranslation g).hom ▷ X := by
  change (T.regularTranslation g⁻¹⁻¹).hom ▷ X = _
  rw [inv_inv]

/-- The functor of the proofs to the equivariant modules is the official one: the identity of the
module `A ⊗ X` is an isomorphism of equivariant modules, natural in `X`. -/
noncomputable def freeEquivariantIso :
    freeEquivariant T ≅ Published2.DeEquivariantization.freeEquivariant T :=
  NatIso.ofComponents
    (fun X => Equivariant.isoMk (X := (freeEquivariant T).obj X)
      (Y := (Published2.DeEquivariantization.freeEquivariant T).obj X)
      (Iso.refl ((freeModule T).obj X)) fun g => Mod.hom_ext _ _ (by
        change 𝟙 (T.regularAlgebra.X ⊗ X) ≫ (T.regularTranslation g).hom ▷ X =
          (freeTranslate T g X).hom.hom ≫ 𝟙 (T.regularAlgebra.X ⊗ X)
        rw [freeTranslate_hom_hom]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
    fun f => Equivariant.hom_ext (Mod.hom_ext _ _
      ((Category.comp_id (T.regularAlgebra.X ◁ f)).trans (Category.id_comp _).symm))

/-- A natural transformation between monoidal functors is monoidal when it is compatible with the
inverse comparisons. -/
theorem isMonoidal_of_oplax {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C]
    [MonoidalCategory E] {F F' : C ⥤ E} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F')
    (hη : τ.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η F' = Functor.OplaxMonoidal.η F)
    (hδ : ∀ X Y, τ.app (X ⊗ Y) ≫ Functor.OplaxMonoidal.δ F' X Y =
      Functor.OplaxMonoidal.δ F X Y ≫ (τ.app X ⊗ₘ τ.app Y)) : τ.IsMonoidal where
  unit := by
    rw [← cancel_mono (Functor.OplaxMonoidal.η F'), Category.assoc, hη, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η]
  tensor X Y := by
    rw [← cancel_mono (Functor.OplaxMonoidal.δ F' X Y), Category.assoc, hδ,
      Functor.Monoidal.μ_δ_assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- The comparison of the free module on the unit with the unit module is the same. -/
theorem eta_eq :
    letI := freeModOplaxMonoidal T
    letI := Published2.DeEquivariantization.oplaxMonoidal T
    (Functor.OplaxMonoidal.η (freeModule T)).hom =
      (Functor.OplaxMonoidal.η (Published2.FreeModule.freeLeft T.regularAlgebra.X)).hom := by
  change T.regularAlgebra.X ◁ Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫
      T.regularAlgebra.X ◁ 𝟙 _ ≫ _ =
    T.regularAlgebra.X ◁ Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) ≫ _
  refine congrArg _ ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans
    (Category.id_comp _))

/-- The comparison of the free module on a tensor product with the tensor product over `A` is the
same. -/
theorem delta_eq (X Y : D) :
    letI := freeModOplaxMonoidal T
    letI := Published2.DeEquivariantization.oplaxMonoidal T
    (Functor.OplaxMonoidal.δ (freeModule T) X Y).hom =
      (Functor.OplaxMonoidal.δ (Published2.FreeModule.freeLeft T.regularAlgebra.X) X Y).hom := by
  rw [freeModOplax_delta, freeDelta_hom T.tensorCategory_spec.1]
  exact (Published2.DeEquivariantization.delta_hom T.tensorCategory_spec.1 X Y).symm

variable [BraidedCategory D] [IsCommMonObj T.regularAlgebra.X]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)

/-- The tensor structure of the proofs, for a central functor given by a braiding of `D`, is the
official one. -/
theorem isMonoidal_freeEquivariantIso :
    letI := freeEquivariantMonoidal T hβ
    letI := Published2.DeEquivariantization.freeEquivariantMonoidal T
    (freeEquivariantIso T).hom.IsMonoidal := by
  let _ := freeEquivariantMonoidal T hβ
  let _ := Published2.DeEquivariantization.freeEquivariantMonoidal T
  refine isMonoidal_of_oplax _ ?_ fun X Y => ?_
  · refine Equivariant.hom_ext (Mod.hom_ext _ _ ?_)
    exact (Category.id_comp _).trans (eta_eq T).symm
  · refine Equivariant.hom_ext (Mod.hom_ext _ _ ?_)
    have h : 𝟙 ((freeModule T).obj X) ▷ (freeModule T).obj Y ≫
        (freeModule T).obj X ◁ 𝟙 ((freeModule T).obj Y) = 𝟙 _ := by
      rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact (Category.id_comp _).trans ((delta_eq T X Y).symm.trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (congrArg Mod.Hom.hom h.symm))))

end Published2.Links.TensorCat
