/-
Rotations of 2-morphisms and of the composites at a tetrahedron.
-/
import Canon.DouglasReutter.State
import Canon.Published2.PivotalTwoCategory.Rotation

/-!
# Rotations of 2-morphisms and of composites

The 2-morphisms between two 1-morphisms of a pivotal 2-category are those between their rotations.
At a tetrahedron the composite `[(012)3]` of two 1-morphisms has a rotation of the form `[0(123)]`,
and the other way round.

## Main definitions

* `Published2.PivotalTwoCategory.Rotation.homEquiv`: the bijection between 2-morphisms.
* `Published2.PivotalTwoCategory.Rotation.assocLeft`,
  `Published2.PivotalTwoCategory.Rotation.assocRight`: the rotations of the composites.
-/

noncomputable section

namespace Published2.PivotalTwoCategory

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Composition with the identity 1-morphism of an equality is fully faithful. -/
def precompFullyFaithful {X X' : B} (h : X = X') (Y : B) : (precomp Y (eqToHom h)).FullyFaithful := by
  subst h
  exact (Functor.FullyFaithful.id _).ofIso (leftUnitorNatIso X Y).symm

variable {M : SemistrictMonoidal B} {P : M.PlanarPivotal} {V : Pivotal P}

namespace Rotation

section Hom

variable {A X Y : B} {f f' : M.tensorObj A X ⟶ Y}

/-- The 2-morphisms between two 1-morphisms are those between their rotations: both are bent to
2-morphisms between 1-morphisms into the unit object. -/
def homEquiv (r : Rotation V f) (r' : Rotation V f') : (f ⟶ f') ≃ (r.hom ⟶ r'.hom) :=
  haveI : (bendLeft V (M.tensorObj A X) Y).IsEquivalence := V.isEquivalence_bendLeft _ Y
  haveI : (bendRight V (M.tensorObj (V.dualObj Y) A) X).IsEquivalence := V.isEquivalence_bendDual _ X
  ((Functor.FullyFaithful.ofFullyFaithful (bendLeft V (M.tensorObj A X) Y)).comp
    (precompFullyFaithful (M.tensorObj_assoc (V.dualObj Y) A X) _)).homEquiv.trans
    ((r.iso.homCongr r'.iso).symm.trans
      (Functor.FullyFaithful.ofFullyFaithful
        (bendRight V (M.tensorObj (V.dualObj Y) A) X)).homEquiv.symm)

/-- The defining property of the rotation of a 2-morphism. -/
theorem bendRight_map_homEquiv (r : Rotation V f) (r' : Rotation V f') (α : f ⟶ f') :
    (bendRight V (M.tensorObj (V.dualObj Y) A) X).map (homEquiv r r' α) = r.iso.hom ≫
      eqToHom (M.tensorObj_assoc (V.dualObj Y) A X) ◁ (bendLeft V (M.tensorObj A X) Y).map α ≫
        r'.iso.inv :=
  haveI : (bendRight V (M.tensorObj (V.dualObj Y) A) X).IsEquivalence := V.isEquivalence_bendDual _ X
  (Functor.FullyFaithful.ofFullyFaithful _).map_preimage _

end Hom

variable {A X C D E F : B} {t₀₁₂ : M.tensorObj A X ⟶ D} {t₀₂₃ : M.tensorObj D C ⟶ F}
  {t₁₂₃ : M.tensorObj X C ⟶ E} {t₀₁₃ : M.tensorObj A E ⟶ F}

/-- The rotation of `[(012)3]` from a rotation of `[023]`. -/
def assocLeft (t₀₁₂ : M.tensorObj A X ⟶ D) (r₀₂₃ : Rotation V t₀₂₃) :
    Rotation V (eqToHom (M.tensorObj_assoc A X C) ≫ DouglasReutter.assocLeft M t₀₁₂ t₀₂₃) where
  hom := DouglasReutter.assocRight M t₀₁₂ r₀₂₃.hom
  iso := eqToIso (by
      simp only [bendRight, DouglasReutter.assocRight, Functor.comp_obj, postcomp_obj,
        M.tensorRight_comp, Bicategory.Strict.assoc]) ≪≫
    whiskerLeftIso ((M.tensorRight C).obj ((M.tensorLeft (V.dualObj F)).obj t₀₁₂)) r₀₂₃.iso ≪≫
    eqToIso (by
      simp only [bendLeft, DouglasReutter.assocLeft, Functor.comp_obj, postcomp_obj,
        M.tensorLeft_comp, M.tensorLeft_tensorRight_obj_eq, Bicategory.Strict.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Bicategory.Strict.id_comp])

/-- The rotation of `[0(123)]` from rotations of `[013]` and `[123]`: the two 1-morphisms are
interchanged. -/
def assocRight (r₀₁₃ : Rotation V t₀₁₃) (r₁₂₃ : Rotation V t₁₂₃) :
    Rotation V (eqToHom (M.tensorObj_assoc A X C) ≫ DouglasReutter.assocRight M t₁₂₃ t₀₁₃) where
  hom := DouglasReutter.assocLeft M r₀₁₃.hom r₁₂₃.hom
  iso :=
    let p := eqToHom (congrArg (M.tensorObj · C) (M.tensorObj_assoc (V.dualObj F) A X).symm)
    let q := p ≫ eqToHom (M.tensorObj_assoc (M.tensorObj (V.dualObj F) A) X C)
    eqToIso (by
      simp only [p, bendRight, DouglasReutter.assocLeft, Functor.comp_obj, postcomp_obj,
        M.tensorRight_comp, M.tensorRight_eqToHom, Bicategory.Strict.assoc]) ≪≫
    whiskerLeftIso (p ≫ (M.tensorRight C).obj ((M.tensorRight X).obj r₀₁₃.hom)) r₁₂₃.iso ≪≫
    eqToIso (by
      simp only [q, bendLeft, Functor.comp_obj, postcomp_obj, M.tensorRight_tensorRight_obj_eq,
        Bicategory.Strict.assoc, eqToHom_trans_assoc, eqToHom_refl, Bicategory.Strict.id_comp]) ≪≫
    whiskerLeftIso q (whiskerRightIso (M.interchange r₀₁₃.hom t₁₂₃).symm (evaluation V E)) ≪≫
    eqToIso (by simp only [bendRight, Functor.comp_obj, postcomp_obj, Bicategory.Strict.assoc]) ≪≫
    whiskerLeftIso (q ≫ (M.tensorLeft (M.tensorObj (V.dualObj F) A)).obj t₁₂₃) r₀₁₃.iso ≪≫
    eqToIso (by
      simp only [p, q, bendLeft, DouglasReutter.assocRight, Functor.comp_obj, postcomp_obj,
        M.tensorLeft_comp, M.tensorLeft_eqToHom, M.tensorLeft_tensorLeft_obj_eq,
        Bicategory.Strict.assoc, eqToHom_trans, eqToHom_trans_assoc])

end Rotation

end Published2.PivotalTwoCategory

end
