/-
The algebras under the points of two stacks with a map between them.
-/
import Canon.CharacterStack.QCoh
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Algebras under points

A map of stacks, given as a functor between categories of points over the category of commutative
algebras, keeps the algebra under each point.  This equality of algebras is used here as an
isomorphism.

## Main definitions

* `Published2.QuasiCoherent.algebraEquiv j x`: the algebra under `x` is the algebra under `j x`.
-/

universe u v w v' w'

open CategoryTheory BasedCategory

namespace Published2.QuasiCoherent

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{v, w} (CommAlgCat.{u} k)}
  {𝒴 : BasedCategory.{v', w'} (CommAlgCat.{u} k)} (j : BasedFunctor 𝒳 𝒴)

/-- The algebra under a point `x` of the source is the algebra under its image `j x`. -/
def algebraEquiv (x : 𝒳.obj) : 𝒳.p.obj x ≃ₐ[k] 𝒴.p.obj (j.obj x) :=
  CommAlgCat.algEquivOfIso (eqToIso (j.w_obj x).symm)

/-- The algebra map under the image of a morphism is the algebra map under the morphism. -/
theorem algebraEquiv_map {x y : 𝒳.obj} (φ : x ⟶ y) (r : 𝒳.p.obj x) :
    algebraEquiv j y ((𝒳.p.map φ).hom r) = (𝒴.p.map (j.map φ)).hom (algebraEquiv j x r) := by
  have h : 𝒳.p.map φ ≫ eqToHom (j.w_obj y).symm =
      eqToHom (j.w_obj x).symm ≫ 𝒴.p.map (j.map φ) := by
    have h1 := Functor.congr_hom j.w φ
    rw [Functor.comp_map] at h1
    rw [h1]
    simp
  exact congrArg (fun f => f.hom r) h

/-- The algebra map under a morphism is the algebra map under its image. -/
theorem algebraEquiv_symm_map {x y : 𝒳.obj} (φ : x ⟶ y) (r : 𝒴.p.obj (j.obj x)) :
    (algebraEquiv j y).symm ((𝒴.p.map (j.map φ)).hom r) =
      (𝒳.p.map φ).hom ((algebraEquiv j x).symm r) := by
  rw [AlgEquiv.symm_apply_eq, algebraEquiv_map, AlgEquiv.apply_symm_apply]

/-- A module over the algebra under `j x`, as a module over the algebra under `x`. -/
noncomputable abbrev ofImage {x : 𝒳.obj} (N : ModuleCat.{u} (𝒴.p.obj (j.obj x))) :
    ModuleCat.{u} (𝒳.p.obj x) :=
  (ModuleCat.restrictScalars (algebraEquiv j x).toRingHom).obj N

/-- Scalars of the algebra under `j x` act through the algebra under `x`. -/
theorem smul_eq_symm_smul {x : 𝒳.obj} {N : ModuleCat.{u} (𝒴.p.obj (j.obj x))}
    (r : 𝒴.p.obj (j.obj x)) (m : ofImage j N) :
    r • (show N from m) = (algebraEquiv j x).symm r • m :=
  congrArg (· • (show N from m)) ((algebraEquiv j x).apply_symm_apply r).symm

end Published2.QuasiCoherent
