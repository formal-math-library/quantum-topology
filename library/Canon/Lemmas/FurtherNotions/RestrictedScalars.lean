/-
Prefactorization algebras with scalars that act through a ring homomorphism.
-/
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.Additive

/-!
# Restriction of scalars of prefactorization algebras

A prefactorization algebra over a ring `S` is one over every ring `R` with a homomorphism to `S`.

* `FurtherNotions.PrefactorizationAlgebra.restrictScalars`: the algebra over `R`.
-/

universe v u₁ u₂ w

open CategoryTheory TopologicalSpace

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u₁} [CommRing R] {S : Type u₂} [CommRing S] {X : Type w} [TopologicalSpace X]

/-- The prefactorization algebra `F` over `S`, on which `R` acts through `f`. -/
noncomputable def restrictScalars (f : R →+* S) (F : PrefactorizationAlgebra.{v} S X) :
    PrefactorizationAlgebra.{v} R X where
  obj U := ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (F.obj U)
  extend h := ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map (F.extend h)
  extend_refl U := by
    rw [F.extend_refl]
    exact CategoryTheory.Functor.map_id _ _
  extend_trans h h' := by rw [← CategoryTheory.Functor.map_comp, F.extend_trans]
  mul {U V W} hU hV h {p q r} hr :=
    LinearMap.mk₂ R (fun (a : (F.obj U).X p) (b : (F.obj V).X q) => F.mul hU hV h hr a b)
      (LinearMap.map_add₂ (F.mul hU hV h hr))
      (fun c => LinearMap.map_smul₂ (F.mul hU hV h hr) (f c))
      (fun a => map_add (F.mul hU hV h hr a))
      fun c a => map_smul (F.mul hU hV h hr a) (f c)
  one := F.one
  d_mul := by intros; exact F.d_mul _ _ _ _ _ _
  extend_mul := by intros; exact F.extend_mul _ _ _ _ _ _ _
  mul_extend := by intros; exact F.mul_extend _ _ _ _ _ _ _ _
  mul_comm := by intros; exact F.mul_comm _ _ _ _ _ _
  mul_assoc := by intros; exact F.mul_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  one_mul := by intros; exact F.one_mul _ _

end FurtherNotions.PrefactorizationAlgebra
