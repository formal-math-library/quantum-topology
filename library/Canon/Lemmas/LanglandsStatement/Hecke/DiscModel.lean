import Canon.Lemmas.LanglandsStatement.Hecke.AffineRestriction
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctionsMap
import Canon.Lemmas.LanglandsStatement.Hecke.Modification

/-!
# A torsor on the discs over all parameters

Let `x` be an `R`-point of `X^I` and `P` a torsor on `X_R`.  Over each algebra under `R` the
restrictions of `P` to the disc and to the punctured disc are affine torsors with a map between
them, and changes of parameters act on them compatibly.

## Main definitions

* `ClassicalLanglands.discTorsor`, `ClassicalLanglands.puncturedTorsor`: the restrictions, with
  `ClassicalLanglands.discToPunctured`.
* `ClassicalLanglands.discChange`, `ClassicalLanglands.puncturedChange`: changes of parameters.

## Main results

* `ClassicalLanglands.discChange_comp`, `ClassicalLanglands.puncturedChange_comm`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra

namespace ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]
  {C : Type u} [CommRing C] [Algebra k C]
  (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X))
  (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k))))
  (f : R →ₐ[k] A)

/-- The map of the disc to the product over the first parameters. -/
def discToBase : (Spec (.of (discRing (paramTuple x f)))).asOver (Spec (.of k)) ⟶
    X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  discι (paramTuple x f) ≫ X ◁ algHomEquivSpec f

/-- The restriction of the torsor to the disc. -/
def discRestriction : AffineRestriction P (discToBase x f) :=
  (exists_affineRestriction P (discToBase x f)).some

/-- The restriction of the torsor to the punctured disc. -/
def puncturedRestriction :
    AffineRestriction P (puncturedι (paramTuple x f) ≫ discToBase x f) :=
  (exists_affineRestriction P _).some

/-- The affine torsor on the disc. -/
abbrev discTorsor : AffineTorsor k H (discRing (paramTuple x f)) :=
  (discRestriction x P f).torsor

/-- The affine torsor on the punctured disc. -/
abbrev puncturedTorsor : AffineTorsor k H (puncturedRing (paramTuple x f)) :=
  (puncturedRestriction x P f).torsor

/-- The functions on the restriction to the punctured disc over those on the disc. -/
instance puncturedTorsorAlgebra : Algebra (discRing (paramTuple x f)) (puncturedTorsor x P f).A :=
  ((algebraMap (puncturedRing (paramTuple x f)) (puncturedTorsor x P f).A).comp
    (algebraMap (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))).toAlgebra

instance : IsScalarTower (discRing (paramTuple x f)) (puncturedRing (paramTuple x f))
    (puncturedTorsor x P f).A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem exists_discToPunctured :
    ∃ φ : AffineTorsor.Hom
        (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))
        (discTorsor x P f) (puncturedTorsor x P f),
      algHomEquivSpec φ.toAlgHom ≫ (discRestriction x P f).point =
        (puncturedRestriction x P f).point := by
  obtain ⟨φ, hφ⟩ := (discRestriction x P f).exists_hom (puncturedRestriction x P f)
    (MapOver.idMap P rfl) (Category.comp_id _).symm
  exact ⟨φ, hφ.trans (Category.comp_id _)⟩

/-- The map from the restriction to the disc to that to the punctured disc. -/
def discToPunctured : AffineTorsor.Hom
    (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))
    (discTorsor x P f) (puncturedTorsor x P f) :=
  (exists_discToPunctured x P f).choose

theorem discToPunctured_point :
    algHomEquivSpec (discToPunctured x P f).toAlgHom ≫ (discRestriction x P f).point =
      (puncturedRestriction x P f).point :=
  (exists_discToPunctured x P f).choose_spec

variable {f} {g : A →ₐ[k] B} {f' : R →ₐ[k] B} (hg : g.comp f = f')

theorem discToBase_change :
    algHomEquivSpec (discHom (paramTuple_comp hg)) ≫ discToBase x f = discToBase x f' := by
  rw [discToBase, discHom_comp_discι_assoc, discToBase, ← whiskerLeft_comp, ← algHomEquivSpec_comp,
    hg]

theorem exists_discChange :
    ∃ φ : AffineTorsor.Hom (discHom (paramTuple_comp hg)) (discTorsor x P f) (discTorsor x P f'),
      algHomEquivSpec φ.toAlgHom ≫ (discRestriction x P f).point =
        (discRestriction x P f').point := by
  obtain ⟨φ, hφ⟩ := (discRestriction x P f).exists_hom (discRestriction x P f')
    (MapOver.idMap P rfl) ((discToBase_change x hg).trans (Category.comp_id _).symm)
  exact ⟨φ, hφ.trans (Category.comp_id _)⟩

/-- The change of parameters of the restrictions to the discs. -/
def discChange :
    AffineTorsor.Hom (discHom (paramTuple_comp hg)) (discTorsor x P f) (discTorsor x P f') :=
  (exists_discChange x P hg).choose

theorem discChange_point :
    algHomEquivSpec (discChange x P hg).toAlgHom ≫ (discRestriction x P f).point =
      (discRestriction x P f').point :=
  (exists_discChange x P hg).choose_spec

theorem exists_puncturedChange :
    ∃ φ : AffineTorsor.Hom (puncturedHom (paramTuple_comp hg)) (puncturedTorsor x P f)
        (puncturedTorsor x P f'),
      algHomEquivSpec φ.toAlgHom ≫ (puncturedRestriction x P f).point =
        (puncturedRestriction x P f').point := by
  obtain ⟨φ, hφ⟩ := (puncturedRestriction x P f).exists_hom (puncturedRestriction x P f')
    (MapOver.idMap P rfl) (f := 𝟙 _) (by
      rw [Category.comp_id, puncturedHom_comp_puncturedι_assoc (paramTuple_comp hg),
        discToBase_change x hg])
  exact ⟨φ, hφ.trans (Category.comp_id _)⟩

/-- The change of parameters of the restrictions to the punctured discs. -/
def puncturedChange :
    AffineTorsor.Hom (puncturedHom (paramTuple_comp hg)) (puncturedTorsor x P f)
      (puncturedTorsor x P f') :=
  (exists_puncturedChange x P hg).choose

theorem puncturedChange_point :
    algHomEquivSpec (puncturedChange x P hg).toAlgHom ≫ (puncturedRestriction x P f).point =
      (puncturedRestriction x P f').point :=
  (exists_puncturedChange x P hg).choose_spec

/-- The changes of parameters commute with restriction to the punctured discs. -/
theorem puncturedChange_comm (a : (discTorsor x P f).A) :
    (discToPunctured x P f').toAlgHom ((discChange x P hg).toAlgHom a) =
      (puncturedChange x P hg).toAlgHom ((discToPunctured x P f).toAlgHom a) := by
  let χ := (IsScalarTower.toAlgHom k (discRing (paramTuple x f'))
    (puncturedRing (paramTuple x f'))).comp (discHom (paramTuple_comp hg))
  have h := (discRestriction x P f).hom_ext (puncturedRestriction x P f')
    (φ := (discToPunctured x P f').comp (discChange x P hg) (χ := χ) fun _ => rfl)
    (φ' := (puncturedChange x P hg).comp (discToPunctured x P f) (χ := χ) fun b =>
      (puncturedHom_algebraMap (paramTuple_comp hg) b).symm)
    (by
      show algHomEquivSpec ((discToPunctured x P f').toAlgHom.comp (discChange x P hg).toAlgHom) ≫
          _ = algHomEquivSpec ((puncturedChange x P hg).toAlgHom.comp
            (discToPunctured x P f).toAlgHom) ≫ _
      rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc,
        discChange_point, discToPunctured_point, discToPunctured_point, puncturedChange_point])
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

/-- Along the identity of the parameters the change on the punctured discs is the identity. -/
theorem puncturedChange_id {g : A →ₐ[k] A} (hid : g = AlgHom.id k A) (hg : g.comp f = f)
    (a : (puncturedTorsor x P f).A) : (puncturedChange x P hg).toAlgHom a = a := by
  subst hid
  have e := (puncturedRestriction x P f).hom_ext (puncturedRestriction x P f)
    (φ := puncturedChange x P hg)
    (φ' :=
      { toAlgHom := AlgHom.id k _
        isEquivariant := LinearMap.ext fun a => by simp [AlgHom.toLinearMap_id]
        map_algebraMap := fun b => by
          rw [puncturedHom_id (paramTuple_comp hg)]
          rfl })
    (by rw [puncturedChange_point, algHomEquivSpec_id, Category.id_comp])
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a

variable {g' : B →ₐ[k] C} {f'' : R →ₐ[k] C} (hg' : g'.comp f' = f'') {g'' : A →ₐ[k] C}
  (h : g''.comp f = f'')

/-- The changes of parameters on the discs compose. -/
theorem discChange_comp (hgg : g'.comp g = g'') (a : (discTorsor x P f).A) :
    (discChange x P hg').toAlgHom ((discChange x P hg).toAlgHom a) =
      (discChange x P h).toAlgHom a := by
  have e := (discRestriction x P f).hom_ext (discRestriction x P f'')
    (φ := (discChange x P hg').comp (discChange x P hg)
      (χ := discHom (paramTuple_comp h)) fun b =>
        (DFunLike.congr_fun (discHom_comp (paramTuple_comp hg) (paramTuple_comp hg')
          (paramTuple_comp h) hgg) b).symm)
    (φ' := discChange x P h)
    (by
      show algHomEquivSpec ((discChange x P hg').toAlgHom.comp (discChange x P hg).toAlgHom) ≫
          _ = algHomEquivSpec (discChange x P h).toAlgHom ≫ _
      rw [algHomEquivSpec_comp, Category.assoc, discChange_point, discChange_point,
        discChange_point])
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom e) a

end ClassicalLanglands
