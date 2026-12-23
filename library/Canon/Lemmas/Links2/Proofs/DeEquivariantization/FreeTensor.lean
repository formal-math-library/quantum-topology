import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.Published2.DeEquivariantization.FreeTensor

/-!
# Free modules over the regular algebra of a central functor

Let `T` be a central functor from the representations of a finite group `G` to a braided category
`D`, given by the braiding of `D` on its regular algebra `A`.  The two parts of the library compare free
`A`-modules with the relative tensor product in the same way, once the relative tensor product is
the official one, `T.tensorCategory`:

* the isomorphism `M ⊗_A (A ⊗ Y) ≅ M ⊗ Y` is the same;
* the monoidal structure on the functor `Y ↦ A ⊗ Y` of free modules is the same.
-/

open CategoryTheory MonoidalCategory BraidedCategory TensorCat

universe v₁ u₁ u

namespace Published2.Links.DeEquivariantization

open Published2.DeEquivariantization

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] [IsIdempotentComplete D]
  {T : CentralFunctor (Rep.FinDim k G) D}
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X) [IsCommMonObj T.regularAlgebra.X]

/-- The isomorphism `M ⊗_A (A ⊗ Y) ≅ M ⊗ Y` of `TensorCat.Gauging` is the one of
`Published2.DeEquivariantization`, for every module `M` and every object `Y`. -/
theorem tensorFreeIso_eq (M : Mod D T.regularAlgebra.X) (Y : D) :
    Gauging.tensorFreeIso hβ T.tensorCategory_spec.1 M Y = tensorFree T M Y :=
  Iso.ext rfl

/-- Monoidal structures made from equal oplax structures are equal. -/
private theorem ofOplaxMonoidal_congr {C E : Type*} [Category C] [Category E] [MonoidalCategory C]
    [MonoidalCategory E] {F : C ⥤ E} {a b : F.OplaxMonoidal} (h : a = b)
    (h₁ : IsIso a.η) (h₂ : ∀ X Y, IsIso (a.δ X Y)) (h₃ : IsIso b.η) (h₄ : ∀ X Y, IsIso (b.δ X Y)) :
    @Functor.Monoidal.ofOplaxMonoidal _ _ _ _ _ _ F a h₁ h₂ =
      @Functor.Monoidal.ofOplaxMonoidal _ _ _ _ _ _ F b h₃ h₄ := by
  subst h
  rfl

/-- The monoidal structure of `TensorCat.Gauging` on the functor of free modules is the one of
`Published2.DeEquivariantization`. -/
theorem freeModMonoidal_eq :
    Gauging.freeModMonoidal hβ T.tensorCategory_spec.1 = freeMonoidal T := by
  have h : Gauging.freeAdj T.regularAlgebra.X = adjunction T.regularAlgebra.X :=
    Adjunction.ext (NatTrans.ext (funext fun X => Category.comp_id _))
  have h' : Gauging.freeModOplaxMonoidal T = oplaxMonoidal T :=
    congrArg (fun a => a.leftAdjointOplaxMonoidal) h
  exact ofOplaxMonoidal_congr h' _ _ _ _

end Published2.Links.DeEquivariantization
