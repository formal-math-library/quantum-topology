import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Functions on the pro-étale site of an affine scheme

The functions on the objects of the pro-étale site of the spectrum of a ring `R` are `R`-algebras.
For an algebra `R` over a ring `V` the functions on the base change of an affine object over `V` are
the tensor product with `R`.

## Main definitions

* `specFunctions`: the functor of the functions.
* `functionsBaseChange`: the maps from the functions on an object to the functions on the base
  change.

## Main results

* `isPushout_functionsBaseChange`: the functions on the base change.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (R : Type u) [CommRing R]

/-- The functions on the objects of the pro-étale site of the spectrum of `R`, as `R`-algebras. -/
def specFunctions : (Spec (.of R)).ProEtᵒᵖ ⥤ CommAlgCat.{u} R :=
  (Scheme.ProEt.forget (Spec (.of R)) ⋙ algΓ (.of R)).leftOp

/-- The underlying rings of the algebras of functions. -/
def specFunctionsIso : specFunctions R ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} ≅
    (Scheme.ProEt.forget _ ⋙ Over.forget _).op ⋙ Scheme.Γ :=
  Iso.refl _

variable {R}

/-- A morphism to a spectrum in terms of the functions. -/
theorem toSpecΓ_comp {T : Scheme.{u}} (q : T ⟶ Spec (.of R)) :
    T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ q.appTop) = q := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The structure morphism of an object of the pro-étale site in terms of the functions. -/
theorem comap_algebraMap_toSpecΓ (U : (Spec (.of R)).ProEt) (x : U.left) :
    PrimeSpectrum.comap (algebraMap R ((specFunctions R).obj (op U))) (U.left.toSpecΓ x) =
      U.hom x :=
  congr_arg (fun f : U.left ⟶ Spec (.of R) ↦ f x) (toSpecΓ_comp (T := U.left) U.hom)

variable (V : Type u) [CommRing V] [Algebra V R]

variable (R) in
/-- The morphism of spectra of an algebra. -/
abbrev specAlgebraMap : Spec (.of R) ⟶ Spec (.of V) :=
  Spec.map (CommRingCat.ofHom (algebraMap V R))

variable {V}

set_option backward.isDefEq.respectTransparency false in
/-- The base change of an object of the pro-étale site is a fibre product. -/
lemma isPullback_proEtBaseChange {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.ProEt) :
    IsPullback (Y := Y) (Z := X) (proEtBaseChangeFst f U) ((proEtBaseChange f).obj U).hom U.hom f :=
  .of_hasPullback U.hom f

/-- The base change of the functions. -/
lemma appTop_proEtBaseChangeFst (U : (Spec (.of V)).ProEt) :
    ((Scheme.ΓSpecIso (.of V)).inv ≫ U.hom.appTop) ≫
        (proEtBaseChangeFst (specAlgebraMap R V) U).appTop =
      CommRingCat.ofHom (algebraMap V R) ≫ (Scheme.ΓSpecIso (.of R)).inv ≫
        ((proEtBaseChange (specAlgebraMap R V)).obj U).hom.appTop := by
  rw [Category.assoc, ← Scheme.Hom.comp_appTop, (isPullback_proEtBaseChange _ U).w,
    Scheme.Hom.comp_appTop, Scheme.ΓSpecIso_inv_naturality_assoc]

variable (R V) in
/-- The maps from the functions on an object to the functions on the base change. -/
def functionsBaseChange : specFunctions V ⟶
    ((proEtBaseChange (specAlgebraMap R V)).op ⋙ specFunctions R) ⋙ restrictScalars V R where
  app U := CommAlgCat.ofHom (X := (specFunctions V).obj U) (Y := (restrictScalars V R).obj
    (((proEtBaseChange (specAlgebraMap R V)).op ⋙ specFunctions R).obj U))
    { (proEtBaseChangeFst (specAlgebraMap R V) U.unop).appTop.hom with
      commutes' v := ConcreteCategory.congr_hom (appTop_proEtBaseChangeFst U.unop) v }
  naturality _ _ f := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    have h := congr_arg Scheme.Hom.appTop
      (isPullback_proEtBaseChangeFst (specAlgebraMap R V) f.unop).w
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    exact (ConcreteCategory.congr_hom h x).symm

/-- Over affine objects the functions on the base change are the tensor product. -/
lemma isPushout_functionsBaseChange {U : (Spec (.of V)).ProEt} (hU : IsAffine U.left) :
    IsPushout (CommRingCat.ofHom (algebraMap V ((specFunctions V).obj (op U))))
      (CommRingCat.ofHom (algebraMap V R))
      (CommRingCat.ofHom ((functionsBaseChange R V).app (op U)).hom.toRingHom)
      (CommRingCat.ofHom (algebraMap R
        (((proEtBaseChange (specAlgebraMap R V)).op ⋙ specFunctions R).obj (op U)))) := by
  refine (isPushout_appTop_of_isPullback (isPullback_proEtBaseChange (specAlgebraMap R V) U)).of_iso
    (Scheme.ΓSpecIso (.of V)) (Iso.refl _) (Scheme.ΓSpecIso (.of R)) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  · exact Scheme.ΓSpecIso_naturality _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm

end ComparisonTheorems.GeometricCanonicalBasis
