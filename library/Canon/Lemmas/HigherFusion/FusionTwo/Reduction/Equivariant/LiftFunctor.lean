/-
Lifts of module 2-functors to equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftCompat

/-!
# The lift of a module 2-functor to equivariant objects

The data of a lift give a module 2-functor into the equivariant objects whose underlying data
are those of the given one.

* `HigherFusion.Reduction.ModuleMerge.LiftData.lift`: the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.ModuleMerge.LiftData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K} {S : ModuleTwoFunctor B A} (L : W.LiftData S)

/-- The lifted pseudofunctor. -/
def liftPseudofunctor : N ⥤ᵖ W.mergeData.Equivariant where
  obj := L.obj
  map f := L.map f
  map₂ η := ⟨S.map₂ η, L.isCompat_map₂ η⟩
  map₂_id f := Pointed.hom₂_ext (S.map₂_id f)
  map₂_comp η θ := Pointed.hom₂_ext (S.map₂_comp η θ)
  mapId X := MergeData.Equivariant.isoMk (Pointed.isoMk (S.mapId X) (L.isCompat_mapId X))
  mapComp f g :=
    MergeData.Equivariant.isoMk (Pointed.isoMk (S.mapComp f g) (L.isCompat_mapComp f g))
  map₂_whisker_left {_ _ _} f {_ _} θ := Pointed.hom₂_ext (S.map₂_whisker_left f θ)
  map₂_whisker_right θ h := Pointed.hom₂_ext (S.map₂_whisker_right θ h)
  map₂_associator f g h := Pointed.hom₂_ext (S.map₂_associator f g h)
  map₂_left_unitor f := Pointed.hom₂_ext (S.map₂_left_unitor f)
  map₂_right_unitor f := Pointed.hom₂_ext (S.map₂_right_unitor f)

/-- The lifted comparison with acting. -/
def liftχ : ((Pseudofunctor.id C).prod L.liftPseudofunctor).comp W.act ⟶
    B.act.comp L.liftPseudofunctor where
  app p := L.χHom p.1 p.2
  naturality f := MergeData.Equivariant.isoMk
    (Pointed.isoMk (S.χNat f.1 f.2) (L.isCompat_χNat f.1 f.2))
  naturality_naturality η := Pointed.hom₂_ext (S.χ.naturality_naturality η)
  naturality_id p := Pointed.hom₂_ext (S.χ.naturality_id p)
  naturality_comp f g := Pointed.hom₂_ext (S.χ.naturality_comp f g)

/-- The lifted comparisons are equivalences. -/
theorem liftχ_isEquivalence :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence L.liftχ := fun p => by
  obtain ⟨e, he⟩ := S.χ_isEquivalence p
  have hS : Bicategory.IsEquivalence (S.χApp p.1 p.2) :=
    ⟨e.inv, ⟨e.unit ≪≫ eqToIso (by rw [he]; rfl)⟩, ⟨eqToIso (by rw [he]; rfl) ≪≫ e.counit⟩⟩
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := MergeData.Equivariant.isEquivalence_of_hom (L.χHom p.1 p.2) hS
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

/-- The lifted pseudofunctor with its comparison. -/
def liftData : ModuleTwoFunctorData B W.equivariantModule where
  toPseudofunctor := L.liftPseudofunctor
  χ := L.liftχ
  χ_isEquivalence := L.liftχ_isEquivalence

/-- The lift of a module 2-functor to equivariant objects. -/
def lift : ModuleTwoFunctor B W.equivariantModule where
  toModuleTwoFunctorData := L.liftData
  ω a b X := MergeData.Equivariant.isoMk (Pointed.isoMk (S.ω a b X) (L.isCompat_ω a b X))
  ω_naturality f g x := Pointed.hom₂_ext (S.ω_naturality f g x)
  γ X := MergeData.Equivariant.isoMk (Pointed.isoMk (S.γ X) (L.isCompat_γ X))
  γ_naturality x := Pointed.hom₂_ext (S.γ_naturality x)
  assoc_axiom a b c X := Pointed.hom₂_ext (S.assoc_axiom a b c X)
  unit_axiom a X := Pointed.hom₂_ext (S.unit_axiom a X)

end HigherFusion.Reduction.ModuleMerge.LiftData
