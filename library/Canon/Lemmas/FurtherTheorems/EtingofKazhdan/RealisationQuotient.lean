/-
The reduction of a realisation modulo an ideal.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Realisation
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Reduction of a realisation modulo an ideal

A realisation of a symmetric monoidal category by modules over `K` has a reduction modulo an ideal
`I`, which is a realisation by modules over `K ⧸ I`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Realisation.quotient`: the reduction.
-/

universe v u w t

open CategoryTheory MonoidalCategory

namespace FurtherTheorems.EtingofKazhdan

section Module

variable {K : Type*} [CommRing K] (I : Ideal K) {M N P : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- A linear map, modulo an ideal. -/
def linearMapMod (f : M →ₗ[K] N) :
    (M ⧸ (I • ⊤ : Submodule K M)) →ₗ[K ⧸ I] N ⧸ (I • ⊤ : Submodule K N) where
  toFun := Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f)
  map_add' := map_add _
  map_smul' := by
    rintro ⟨r⟩ x
    exact map_smul (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f)) r x

/-- A bilinear map, modulo an ideal. -/
def bilinearMapMod (b : M →ₗ[K] N →ₗ[K] P) :
    (M ⧸ (I • ⊤ : Submodule K M)) →ₗ[K ⧸ I] (N ⧸ (I • ⊤ : Submodule K N)) →ₗ[K ⧸ I]
      P ⧸ (I • ⊤ : Submodule K P) :=
  LinearMap.mk₂ (K ⧸ I)
    (fun x y => Quotient.liftOn' x (fun m => linearMapMod I (b m) y) fun m m' h => by
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h1 := Submodule.smul_top_le_comap_smul_top I (b.flip n)
        ((Submodule.quotientRel_def _).1 h)
      refine (Submodule.Quotient.eq _).2 ?_
      rwa [Submodule.mem_comap, map_sub] at h1)
    (by
      rintro ⟨m⟩ ⟨m'⟩ ⟨n⟩
      exact congrArg Submodule.Quotient.mk (LinearMap.map_add₂ b m m' n))
    (by
      rintro ⟨r⟩ ⟨m⟩ ⟨n⟩
      exact congrArg Submodule.Quotient.mk (LinearMap.map_smul₂ b r m n))
    (by
      rintro ⟨m⟩ y y'
      exact map_add (linearMapMod I (b m)) y y')
    (by
      rintro r ⟨m⟩ y
      exact map_smul (linearMapMod I (b m)) r y)

end Module

namespace Realisation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {K : Type t} [CommRing K] (E : Realisation.{v, u, w, t} C K) (I : Ideal K)

/-- The reduction of a realisation modulo an ideal. -/
def quotient : Realisation.{v, u, w, t} C (K ⧸ I) where
  obj X := E.obj X ⧸ (I • ⊤ : Submodule K (E.obj X))
  map f := linearMapMod I (E.map f)
  map_id := by
    rintro X ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_id x)
  map_comp := by
    rintro X Y Z f g ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_comp f g x)
  map_add := by
    rintro X Y f g ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_add f g x)
  pair := bilinearMapMod I E.pair
  one := Submodule.Quotient.mk E.one
  map_whiskerRight := by
    rintro X Y f Z ⟨x⟩ ⟨z⟩
    exact congrArg Submodule.Quotient.mk (E.map_whiskerRight f x z)
  map_whiskerLeft := by
    rintro X Y f Z ⟨z⟩ ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_whiskerLeft f z x)
  map_associator := by
    rintro X Y Z ⟨x⟩ ⟨y⟩ ⟨z⟩
    exact congrArg Submodule.Quotient.mk (E.map_associator x y z)
  map_leftUnitor := by
    rintro X ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_leftUnitor x)
  map_rightUnitor := by
    rintro X ⟨x⟩
    exact congrArg Submodule.Quotient.mk (E.map_rightUnitor x)
  map_braiding := by
    rintro X Y ⟨x⟩ ⟨y⟩
    exact congrArg Submodule.Quotient.mk (E.map_braiding x y)

/-- The class of an element modulo the ideal. -/
def quotientMk (X : C) : E.obj X →ₛₗ[Ideal.Quotient.mk I] (E.quotient I).obj X where
  toFun := Submodule.Quotient.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X Y : C}

/-- Every element of the reduction is a class. -/
theorem quotientMk_surjective : Function.Surjective (E.quotientMk I X) :=
  Submodule.Quotient.mk_surjective _

/-- A morphism on classes. -/
@[simp]
theorem map_quotientMk (f : X ⟶ Y) (x : E.obj X) :
    (E.quotient I).map f (E.quotientMk I X x) = E.quotientMk I Y (E.map f x) :=
  rfl

/-- The tensor product of classes. -/
@[simp]
theorem pair_quotientMk (x : E.obj X) (y : E.obj Y) :
    (E.quotient I).pair (E.quotientMk I X x) (E.quotientMk I Y y) =
      E.quotientMk I (X ⊗ Y) (E.pair x y) :=
  rfl

/-- A class modulo a principal ideal vanishes if the element is a multiple of the generator. -/
theorem quotientMk_eq_zero_iff {r : K} {x : E.obj X} :
    E.quotientMk (Ideal.span {r}) X x = 0 ↔ ∃ y, x = r • y := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, eq_comm]

end Realisation

end FurtherTheorems.EtingofKazhdan
