/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.PrLExchange.GeneratedSquares

/-!
# Cartesian arrows around a cube

Let a cube lie in the base of a family.  If three of the faces at the far side of an object preserve
cartesian arrows, so does the opposite one, at the objects that come from this side.

## Main results

* `InfinityCat.preservesCartesianAt_of_cube`
* `InfinityCat.isRightAdjointableAlong_of_cube`
-/

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory CategoryTheory.Functor SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] [Quiver.IsThin 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {π : 𝒳 ⥤ 𝒮}
  {R S R' S' T U T' U' : 𝒮} {e : R ⟶ S} {f : R ⟶ R'} {f' : S ⟶ S'} {e' : R' ⟶ S'}
  {d : T ⟶ U} {h : T ⟶ T'} {h' : U ⟶ U'} {d' : T' ⟶ U'}
  {g₀ : R ⟶ T} {g₁ : S ⟶ U} {g₀' : R' ⟶ T'} {g₁' : S' ⟶ U'}

/-- **Cartesian arrows around a cube.** -/
theorem preservesCartesianAt_of_cube (hπ : π.HasCocartesianLifts) (he : π.HasCartesianAlong e)
    (hw : π.PreservesCartesianAlong e f f' e') (h₀ : π.PreservesCartesianAlong e g₀ g₁ d)
    (h₁ : π.PreservesCartesianAlong e' g₀' g₁' d') {x c : 𝒳} {χ : x ⟶ c}
    (hχ : π.IsStronglyCocartesian g₁ χ) : PreservesCartesianAt π d h h' d' c := by
  obtain ⟨a, φ, hφ⟩ := he x (IsHomLift.domain_eq π g₁ χ)
  obtain ⟨t, χ₀, hχ₀⟩ := hπ.exists_lift g₀ (IsHomLift.domain_eq π e φ)
  obtain ⟨a', ζ, hζ⟩ := hπ.exists_lift f (IsHomLift.domain_eq π e φ)
  obtain ⟨x', ξ, hξ⟩ := hπ.exists_lift f' (IsHomLift.codomain_eq π e φ)
  obtain ⟨t', χ₀', hχ₀'⟩ := hπ.exists_lift g₀' (IsHomLift.codomain_eq π f ζ)
  obtain ⟨c', χ', hχ'⟩ := hπ.exists_lift g₁' (IsHomLift.codomain_eq π f' ξ)
  have thin {A B : 𝒮} (k l : A ⟶ B) : k = l := Subsingleton.elim _ _
  -- the arrow at this side
  have l₁ : π.IsHomLift (g₀ ≫ d) (φ ≫ χ) := thin (e ≫ g₁) (g₀ ≫ d) ▸ inferInstance
  let φ₁ : t ⟶ c := IsStronglyCocartesian.map π g₀ χ₀ (g := d) rfl (φ ≫ χ)
  have e₁ : χ₀ ≫ φ₁ = φ ≫ χ := IsStronglyCocartesian.fac π g₀ χ₀ rfl _
  have k₁ := h₀ φ hφ χ₀ χ φ₁ hχ₀ hχ inferInstance e₁
  -- the arrow at the far side
  have l₂ : π.IsHomLift (f ≫ e') (φ ≫ ξ) := thin (e ≫ f') (f ≫ e') ▸ inferInstance
  let φ₂ : a' ⟶ x' := IsStronglyCocartesian.map π f ζ (g := e') rfl (φ ≫ ξ)
  have e₂ : ζ ≫ φ₂ = φ ≫ ξ := IsStronglyCocartesian.fac π f ζ rfl _
  have k₂ := hw φ hφ ζ ξ φ₂ hζ hξ inferInstance e₂
  -- the last arrow
  have l₃ : π.IsHomLift (g₀' ≫ d') (φ₂ ≫ χ') := thin (e' ≫ g₁') (g₀' ≫ d') ▸ inferInstance
  let φ₃ : t' ⟶ c' := IsStronglyCocartesian.map π g₀' χ₀' (g := d') rfl (φ₂ ≫ χ')
  have e₃ : χ₀' ≫ φ₃ = φ₂ ≫ χ' := IsStronglyCocartesian.fac π g₀' χ₀' rfl _
  have k₃ := h₁ φ₂ k₂ χ₀' χ' φ₃ hχ₀' hχ' inferInstance e₃
  -- the transports
  have l₄ : π.IsStronglyCocartesian (g₀ ≫ h) (ζ ≫ χ₀') :=
    thin (f ≫ g₀') (g₀ ≫ h) ▸ inferInstance
  let η : t ⟶ t' := IsStronglyCocartesian.map π g₀ χ₀ (g := h) rfl (ζ ≫ χ₀')
  have e₄ : χ₀ ≫ η = ζ ≫ χ₀' := IsStronglyCocartesian.fac π g₀ χ₀ rfl _
  have k₄ : π.IsStronglyCocartesian h η :=
    have : π.IsStronglyCocartesian (g₀ ≫ h) (χ₀ ≫ η) := e₄ ▸ l₄
    IsStronglyCocartesian.of_comp π (f := g₀) (φ := χ₀)
  have l₅ : π.IsStronglyCocartesian (g₁ ≫ h') (ξ ≫ χ') :=
    thin (f' ≫ g₁') (g₁ ≫ h') ▸ inferInstance
  let θ : c ⟶ c' := IsStronglyCocartesian.map π g₁ χ (g := h') rfl (ξ ≫ χ')
  have e₅ : χ ≫ θ = ξ ≫ χ' := IsStronglyCocartesian.fac π g₁ χ rfl _
  have k₅ : π.IsStronglyCocartesian h' θ :=
    have : π.IsStronglyCocartesian (g₁ ≫ h') (χ ≫ θ) := e₅ ▸ l₅
    IsStronglyCocartesian.of_comp π (f := g₁) (φ := χ)
  refine PreservesCartesianAt.of_exists ⟨t, t', c', φ₁, η, θ, φ₃, k₁, k₄, k₅, ?_, k₃⟩
  have l₆ : π.IsHomLift (d ≫ h') (η ≫ φ₃) := thin (h ≫ d') (d ≫ h') ▸ inferInstance
  refine IsStronglyCocartesian.ext π g₀ χ₀ (d ≫ h') ?_
  rw [reassoc_of% e₄, e₃, reassoc_of% e₂, reassoc_of% e₁, e₅]

attribute [local instance] TwoCells.homCategoryQCat

variable {P : Type u} [Category.{u} P] [Quiver.IsThin P] {X : SSet.{u}} {p : X ⟶ nerve P}
  [InnerFibration p]
  {R S R' S' T U T' U' : P} {e : R ⟶ S} {f : R ⟶ R'} {f' : S ⟶ S'} {e' : R' ⟶ S'}
  {d : T ⟶ U} {h : T ⟶ T'} {h' : U ⟶ U'} {d' : T' ⟶ U'}
  {g₀ : R ⟶ T} {g₁ : S ⟶ U} {g₀' : R' ⟶ T'} {g₁' : S' ⟶ U'}

/-- **Right adjointable squares around a cube.**  Let the objects that come from `S` generate those
over `U` under small colimits.  If the other faces at `S` and the one opposite to them are right
adjointable, so is the face at `U`. -/
theorem isRightAdjointableAlong_of_cube (hp : IsCoCartesianFibration p)
    (he : (indexFunctor p).HasCartesianAlong e)
    (hw : (indexFunctor p).PreservesCartesianAlong e f f' e')
    (h₀ : (indexFunctor p).PreservesCartesianAlong e g₀ g₁ d)
    (h₁ : (indexFunctor p).PreservesCartesianAlong e' g₀' g₁' d')
    {D : Transport p d} {D' : Transport p d'} {H₀ : Transport p h} {H₁ : Transport p h'}
    {r : fibreQCat p U ⟶ fibreQCat p T} {r' : fibreQCat p U' ⟶ fibreQCat p T'}
    (adj : Bicategory.Adjunction D.functor r) (adj' : Bicategory.Adjunction D'.functor r')
    (hH₀ : SSet.PreservesSmallColimits.{w} H₀.functor.hom)
    (hH₁ : SSet.PreservesSmallColimits.{w} H₁.functor.hom)
    (hr : SSet.PreservesSmallColimits.{w} r.hom) (hr' : SSet.PreservesSmallColimits.{w} r'.hom)
    (G : Transport p g₁) (hG : GeneratesSmall.{w} (fibreQCat p U).obj
      (Set.range (G.functor.hom.app (op ⦋0⦌)))) :
    IsRightAdjointableAlong p d h h' d' := by
  refine isRightAdjointableAlong_of_generated hp (Subsingleton.elim _ _) adj adj' hH₀ hH₁ hr hr' hG
    ?_
  rintro _ ⟨x, rfl⟩
  exact preservesCartesianAt_of_cube (hasCocartesianLifts_indexFunctor p hp) he hw h₀ h₁
    (G.isStronglyCocartesian_arrowAt (HomotopyCategory.mk x))

end InfinityCat

end
