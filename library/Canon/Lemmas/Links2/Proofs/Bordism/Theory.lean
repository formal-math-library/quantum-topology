import Canon.Bordism.TQFT
import Canon.Lemmas.Links2.Proofs.Bordism.Category
import Canon.Other.Proofs.TQFT.Basic

/-!
# Oriented topological field theories

A theory of the proofs is a symmetric monoidal functor on the bordism category of the proofs. Since
this category has the same objects and the same bordisms as the official one, the functor is an
official theory with values in modules.

## Main definitions

* `Published2.Links.Bordism.ofOfficialFunctor m`: the inverse of the functor `toOfficial m` from the
  bordism category of the proofs to the official one, a braided monoidal functor.
* `Published2.Links.Bordism.officialTheory Z`: the official theory of a theory `Z` of the proofs.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon (Bord)

noncomputable section

universe u

namespace Published2.Links.Bordism

variable {m : ℕ}

/-- The class of an official bordism as a class of the proofs: that of the same bordism. -/
def ofOfficialHom {M N : BordismB.ClosedOrientedManifold m} (f : M ⟶ N) :
    Bord.mk M.toOther ⟶ Bord.mk N.toOther :=
  (toOfficial m).preimage (X := Bord.mk M.toOther) (Y := Bord.mk N.toOther) f

/-- An official class is recovered from the class of the proofs. -/
theorem officialHom_ofOfficialHom {M N : BordismB.ClosedOrientedManifold m} (f : M ⟶ N) :
    officialHom (ofOfficialHom f) = f :=
  (toOfficial m).map_preimage (X := Bord.mk M.toOther) (Y := Bord.mk N.toOther) f

/-- A class of the proofs is recovered from the official class. -/
theorem ofOfficialHom_officialHom {X Y : Bord m} (f : X ⟶ Y) :
    ofOfficialHom (officialHom f) = f :=
  (toOfficial m).preimage_map (X := X) (Y := Y) f

/-- The official bordism category into that of the proofs, with the same closed manifolds and the
same bordisms. -/
def ofOfficialFunctor (m : ℕ) : BordismB.ClosedOrientedManifold m ⥤ Bord m where
  obj M := Bord.mk M.toOther
  map f := ofOfficialHom f
  map_id M := (congrArg ofOfficialHom (officialHom_id (Bord.mk M.toOther)).symm).trans
    (ofOfficialHom_officialHom _)
  map_comp f g := (congrArg ofOfficialHom ((officialHom_comp (ofOfficialHom f)
    (ofOfficialHom g)).trans (congrArg₂ BordismB.Hom.comp (officialHom_ofOfficialHom f)
      (officialHom_ofOfficialHom g))).symm).trans (ofOfficialHom_officialHom _)

/-- The bordism category of the proofs and the official one are equivalent, with the identity on the
closed manifolds and the bordisms. -/
def bordEquivalence (m : ℕ) : Bord m ≌ BordismB.ClosedOrientedManifold m where
  functor := toOfficial m
  inverse := ofOfficialFunctor m
  unitIso := NatIso.ofComponents (fun X => Iso.refl (Bord.mk X.manifold)) fun f =>
    (Category.comp_id f).trans ((ofOfficialHom_officialHom f).symm.trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun M => Iso.refl M) fun f =>
    (Category.comp_id _).trans ((officialHom_ofOfficialHom f).trans (Category.id_comp f).symm)
  functor_unitIso_comp X := (Category.comp_id _).trans ((toOfficial m).map_id X)

instance monoidal_functor_bordEquivalence : (bordEquivalence m).functor.Monoidal :=
  monoidal_toOfficial

/-- Disjoint unions of official manifolds go to disjoint unions. -/
instance monoidal_ofOfficialFunctor : (ofOfficialFunctor m).Monoidal :=
  (bordEquivalence m).inverseMonoidal

instance monoidal_inverse_bordEquivalence : (bordEquivalence m).inverse.Monoidal :=
  monoidal_ofOfficialFunctor

instance isMonoidal_bordEquivalence : (bordEquivalence m).IsMonoidal :=
  ⟨rfl, fun _ _ => rfl⟩

/-- The identification of the two empty manifolds, read in the official bordism category, is inverse
to the identification in the other direction. -/
theorem map_ε_ofOfficialFunctor :
    (toOfficial m).map (ε (ofOfficialFunctor m)) = η (toOfficial m) :=
  (Category.comp_id ((toOfficial m).map (ε (ofOfficialFunctor m)))).symm.trans
    (bordEquivalence m).functor_map_ε_inverse_comp_counitIso_hom_app

/-- The identification of the two disjoint unions, read in the official bordism category, is inverse
to the identification in the other direction. -/
theorem map_μ_ofOfficialFunctor (M N : BordismB.ClosedOrientedManifold m) :
    (toOfficial m).map (μ (ofOfficialFunctor m) M N) =
      δ (toOfficial m) (Bord.mk M.toOther) (Bord.mk N.toOther) :=
  ((Category.comp_id ((toOfficial m).map (μ (ofOfficialFunctor m) M N))).symm.trans
    ((bordEquivalence m).functor_map_μ_inverse_comp_counitIso_hom_app_tensor M N)).trans
    ((congrArg (fun k => δ (toOfficial m) (Bord.mk M.toOther) (Bord.mk N.toOther) ≫ k)
      (MonoidalCategory.id_tensorHom_id M N)).trans (Category.comp_id _))

/-- The official exchange of two manifolds goes to that of the proofs. -/
instance braided_ofOfficialFunctor : (ofOfficialFunctor m).Braided where
  braided M N := by
    apply (toOfficial m).map_injective
    rw [Functor.map_comp, Functor.map_comp, map_μ_ofOfficialFunctor, map_μ_ofOfficialFunctor]
    refine (congrArg (fun k => δ (toOfficial m) (Bord.mk M.toOther) (Bord.mk N.toOther) ≫ k)
      (officialHom_ofOfficialHom (β_ M N).hom)).trans ?_
    refine Eq.trans ?_ (congrArg (fun k => k ≫ δ (toOfficial m) (Bord.mk N.toOther)
      (Bord.mk M.toOther)) ((toOfficial m).map_braiding (Bord.mk M.toOther)
        (Bord.mk N.toOther)).symm)
    rw [Category.assoc, Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rfl

/-- **A topological field theory** of the proofs as an official theory, with the same value on every
closed manifold and on every bordism. -/
def officialTheory {k : Type u} [CommRing k] (Z : Canon.TQFT k m) :
    BordismB.TQFT m (ModuleCat.{u} k) :=
  .ofBraided (ofOfficialFunctor m ⋙ Z.toFunctor) inferInstance

end Published2.Links.Bordism
