import Canon.InfinityCat.NDelta
import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.Group.Units.Defs

/-!
# The sign as an automorphism of the identity

The category with one object whose automorphisms are the two signs, times the opposite of the
simplex category.  The sign `-1` is an automorphism of its identity functor over the base of
simplices, and with it as unit and counit the identity is adjoint to itself.

## Main definitions

* `InfinityCat.SignAutomorphism.proj`: the projection to `N(Δᵒᵖ)`.
* `InfinityCat.SignAutomorphism.nerveAdjunction`: the adjunction of the identity with itself
  whose unit is the sign.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.SignAutomorphism

/-- One object with the two signs as automorphisms, over every object of the base. -/
abbrev Obj : Type := SingleObj ℤˣ × (DeltaN.{0} 1)ᵒᵖ

/-- The projection to the nerve of the opposite of the simplex category. -/
abbrev proj : nerve Obj ⟶ NDelta.{0} 1 :=
  nerveMap (CategoryTheory.Prod.snd _ _)

/-- The sign `-1` as a transformation of the identity functor. -/
def sign : (𝟭 Obj) ⟶ (𝟭 Obj) where
  app x := ((-1 : ℤˣ), 𝟙 x.2)
  naturality _ _ f := Prod.ext (mul_comm (-1 : ℤˣ) (show ℤˣ from f.1))
    ((Category.comp_id f.2).trans (Category.id_comp f.2).symm)

/-- The identity is adjoint to itself by the sign. -/
def adjunction : (𝟭 Obj) ⊣ (𝟭 Obj) where
  unit := sign
  counit := sign
  left_triangle_components x := Prod.ext (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from by decide)
    (Category.comp_id (𝟙 x.2))
  right_triangle_components x := Prod.ext (show (-1 : ℤˣ) * (-1 : ℤˣ) = 1 from by decide)
    (Category.comp_id (𝟙 x.2))

/-- The adjunction of infinity-categories whose unit is the sign. -/
noncomputable def nerveAdjunction :
    Adjunction (nerveQCatMap (𝟭 Obj)) (nerveQCatMap (𝟭 Obj)) where
  unit := nerveHomotopy adjunction.unit
  counit := nerveHomotopy adjunction.counit
  ι₀_unit := ι₀_nerveHomotopy _
  ι₁_unit := ι₁_nerveHomotopy _
  ι₀_counit := ι₀_nerveHomotopy _
  ι₁_counit := ι₁_nerveHomotopy _
  left_triangle := (exists_prisms_of_adjunction adjunction).1
  right_triangle := (exists_prisms_of_adjunction adjunction).2

/-- The sign does not lie over the identity of `nerve Obj`. -/
theorem unit_comp_ne : nerveAdjunction.unit ≫ 𝟙 (nerve Obj) ≠ fst _ _ ≫ 𝟙 (nerve Obj) := by
  intro h
  replace h : nerveAdjunction.unit = fst (nerve Obj) Δ[1] :=
    (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
  let x : Obj := (SingleObj.star _, op (DeltaN.of fun _ => ⦋0⦌))
  have h₁ := congrArg (fun φ => SSet.yonedaEquiv (lift (const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫ φ)) h
  have h₂ : SSet.yonedaEquiv (lift (const (nerveEquiv.symm x)) (𝟙 Δ[1]) ≫
      fst (nerve Obj) Δ[1]) =
      ComposableArrows.mk₁ (𝟙 x) := by
    rw [lift_fst]
    exact ComposableArrows.ext₁ rfl rfl rfl
  have h₃ := ((component_nerveHomotopy adjunction.unit x).symm.trans (h₁.trans h₂))
  have h₄ := congrArg nerve.homEquiv
    (Edge.ext (e := nerve.edgeMk (sign.app x)) (e' := nerve.edgeMk (𝟙 x)) h₃)
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h₄
  exact absurd (congrArg Prod.fst h₄) (by decide : (-1 : ℤˣ) ≠ 1)

end InfinityCat.SignAutomorphism
