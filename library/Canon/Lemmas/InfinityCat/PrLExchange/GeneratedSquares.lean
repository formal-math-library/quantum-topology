/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.RigidFamilies.CartesianCriterion
import Canon.Lemmas.InfinityCat.Presentable.ReflectiveImage
import Canon.Lemmas.InfinityCat.PrLExchange.AdjointableAlong

/-!
# Right adjointable squares on generators

Let the functors of a square keep small colimits and let two opposite ones have right adjoints that
do so too.  The square is right adjointable if one good square of objects lies over it for each
object of a set that generates the corner under small colimits.

## Main results

* `InfinityCat.TwoCells.isIso_of_generated`
* `InfinityCat.isRightAdjointableAlong_of_generated`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- The set `Q` of objects generates `C` under small colimits. -/
def GeneratesSmall (C : SSet.{u}) (Q : Set (C _⦋0⦌)) : Prop :=
  ∀ P : Set (C _⦋0⦌), Q ⊆ P → (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n))
    (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x →
      (∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P

/-- A transformation between functors that keep small colimits is invertible if it is on
generators. -/
theorem TwoCells.isIso_of_generated {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (hf : SSet.PreservesSmallColimits.{w} f.hom) (hg : SSet.PreservesSmallColimits.{w} g.hom)
    (θ : f ⟶ g) {Q : Set (C.obj _⦋0⦌)} (hQ : GeneratesSmall.{w} C.obj Q)
    (h : ∀ x ∈ Q, IsIso (TwoCells.app θ x)) : IsIso θ := by
  have := C.property
  have := D.property
  obtain ⟨a, a₀, a₁, rfl⟩ := TwoCells.exists_twoCell_eq θ
  have key (x : C.obj _⦋0⦌) : IsIso (TwoCells.app (TwoCells.twoCell a a₀ a₁) x) ↔
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ a))) := by
    rw [TwoCells.app_twoCell a a₀ a₁ x]
    refine Iff.trans (isInvertibleEdge_iff_isIso_class _).symm ?_
    exact ⟨isInvertibleEdge_of_edge_eq rfl, isInvertibleEdge_of_edge_eq rfl⟩
  refine ComplementaryLemmas.isIso_of_isIso_app _ fun x => (key x).2 ?_
  refine hQ {x | IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const x) (𝟙 Δ[1]) ≫ a)))} (fun x hx => (key x).1 (h x hx))
      (fun K hK c x hc hk => ?_) x
  refine IsColimitCocone.isInvertibleEdge_component a hc.choose ?_ ?_ hk
  · rw [a₀]
    exact (preservesSmallColimits_iff f.hom).1 hf K hK c x hc
  · rw [a₁]
    exact (preservesSmallColimits_iff g.hom).1 hg K hK c x hc

section Arrows

open ComplementaryLemmas

universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {π : 𝒳 ⥤ 𝒮}
  {R S R' S' : 𝒮} {f : R ⟶ S} {u : R ⟶ R'} {v : S ⟶ S'} {f' : R' ⟶ S'}

variable (π f u v f') in
/-- The square preserves the cartesian arrows to one object. -/
def PreservesCartesianAt (c : 𝒳) : Prop :=
  ∀ ⦃a : 𝒳⦄ (φ : a ⟶ c), π.IsCartesian f φ →
    ∀ ⦃a₁ c₁ : 𝒳⦄ (χa : a ⟶ a₁) (χc : c ⟶ c₁) (φ₁ : a₁ ⟶ c₁),
      π.IsStronglyCocartesian u χa → π.IsStronglyCocartesian v χc → π.IsHomLift f' φ₁ →
      χa ≫ φ₁ = φ ≫ χc → π.IsCartesian f' φ₁

open Functor in
/-- One good square of arrows suffices. -/
theorem PreservesCartesianAt.of_exists {c : 𝒳}
    (h : ∃ (a a₁ c₁ : 𝒳) (φ : a ⟶ c) (χa : a ⟶ a₁) (χc : c ⟶ c₁)
      (φ₁ : a₁ ⟶ c₁), π.IsCartesian f φ ∧ π.IsStronglyCocartesian u χa ∧
        π.IsStronglyCocartesian v χc ∧ χa ≫ φ₁ = φ ≫ χc ∧ π.IsCartesian f' φ₁) :
    PreservesCartesianAt π f u v f' c := by
  intro a₀ φ₀ hφ₀ a₂ c₂ χa₀ χc₀ φ₂ hχa₀ hχc₀ hφ₂ hsq₀
  obtain ⟨a, a₁, c₁, φ, χa, χc, φ₁, hφ, hχa, hχc, hsq, h₁⟩ := h
  let i : a₀ ≅ a := IsCartesian.domainUniqueUpToIso π f φ φ₀
  have hi : π.IsHomLift (𝟙 R) i.hom :=
    IsCartesian.domainUniqueUpToIso_inv_isHomLift π f φ φ₀
  have hiφ : i.hom ≫ φ = φ₀ := IsCartesian.fac π f φ φ₀
  have : π.IsStronglyCocartesian (𝟙 R ≫ u) (i.hom ≫ χa) := inferInstance
  rw [Category.id_comp] at this
  obtain ⟨α, hα, hα'⟩ :=
    exists_iso_of_isStronglyCocartesian (π := π) (f := u) χa₀ (i.hom ≫ χa)
  obtain ⟨γ, hγ, hγ'⟩ := exists_iso_of_isStronglyCocartesian (π := π) (f := v) χc χc₀
  have : π.IsHomLift f' (φ₁ ≫ γ.hom) := isHomLift_comp_of_id_right _ _
  have : π.IsHomLift f' (α.hom ≫ φ₁ ≫ γ.hom) := isHomLift_comp_of_id_left _ _
  have key : φ₂ = α.hom ≫ φ₁ ≫ γ.hom := IsStronglyCocartesian.ext π u χa₀ f' (by
    rw [hsq₀, reassoc_of% hα', reassoc_of% hsq, hγ', reassoc_of% hiφ])
  rw [key]
  infer_instance

variable {A : Type u₃} [Category.{v₃} A] {ιA : A ⥤ 𝒳} {B : Type u₄} [Category.{v₄} B] {ιB : B ⥤ 𝒳}
  {G : A ⥤ B} {H : B ⥤ A} {A' : Type u₅} [Category.{v₅} A'] {ιA' : A' ⥤ 𝒳} {B' : Type u₆}
  [Category.{v₆} B'] {ιB' : B' ⥤ 𝒳} {G' : A' ⥤ B'} {H' : B' ⥤ A'} {U : A ⥤ A'} {V : B ⥤ B'}

/-- Transports around a square that preserves the cartesian arrows to an object: the mate there is
invertible. -/
theorem isIso_mate_of_preservesCartesianAt (hA : π.IsFibreModel R ιA)
    (hB : π.IsFibreModel S ιB) (hA' : π.IsFibreModel R' ιA') (hB' : π.IsFibreModel S' ιB')
    (τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)) (hτ : ∀ y, π.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m))
    (τ' : ∀ y : A', ιA'.obj y ⟶ ιB'.obj (G'.obj y))
    (hτ' : ∀ y, π.IsStronglyCocartesian f' (τ' y))
    (hnat' : ∀ {y y' : A'} (m : y ⟶ y'), ιA'.map m ≫ τ' y' = τ' y ≫ ιB'.map (G'.map m))
    (μ : ∀ y : A, ιA.obj y ⟶ ιA'.obj (U.obj y)) (hμ : ∀ y, π.IsStronglyCocartesian u (μ y))
    (ν : ∀ z : B, ιB.obj z ⟶ ιB'.obj (V.obj z)) (hν : ∀ z, π.IsStronglyCocartesian v (ν z))
    (hnatV : ∀ {z z' : B} (m : z ⟶ z'), ιB.map m ≫ ν z' = ν z ≫ ιB'.map (V.map m))
    (α : ∀ y : A, V.obj (G.obj y) ≅ G'.obj (U.obj y))
    (hα : ∀ y, τ y ≫ ν (G.obj y) ≫ ιB'.map (α y).hom = μ y ≫ τ' (U.obj y))
    (adj : G ⊣ H) (adj' : G' ⊣ H') (x : B) (h : PreservesCartesianAt π f u v f' (ιB.obj x))
    (m : U.obj (H.obj x) ⟶ H'.obj (V.obj x))
    (hm : G'.map m ≫ adj'.counit.app (V.obj x) =
      (α (H.obj x)).inv ≫ V.map (adj.counit.app x)) : IsIso m := by
  have := hτ' (U.obj (H.obj x))
  have := hB'.isHomLift ((α (H.obj x)).inv ≫ V.map (adj.counit.app x))
  refine isIso_of_isCartesian (f' := f') hA' m
    (Functor.isCartesian_counit hA' hB' τ' hτ' hnat' adj' (V.obj x)) ?_
  refine (congrArg (π.IsCartesian f') ?_).mp (h _ (Functor.isCartesian_counit hA hB τ hτ hnat adj x)
    (μ (H.obj x)) (ν x) (τ' (U.obj (H.obj x)) ≫
      ιB'.map ((α (H.obj x)).inv ≫ V.map (adj.counit.app x))) (hμ _) (hν x)
    (Functor.isHomLift_comp_of_id_right _ _) ?_)
  · rw [← hm, ιB'.map_comp, ← reassoc_of% (hnat' m)]
  · rw [← reassoc_of% (hα (H.obj x)), ← ιB'.map_comp, Iso.hom_inv_id_assoc, Category.assoc]
    exact congrArg (τ _ ≫ ·) (hnatV (adj.counit.app x)).symm

end Arrows

variable {P : Type u} [Category.{u} P] {X : SSet.{u}} {p : X ⟶ nerve P} [InnerFibration p]
  {i j k l : P} {top : i ⟶ j} {left : i ⟶ k} {right : j ⟶ l} {bottom : k ⟶ l}

/-- **Right adjointable squares on generators.** -/
theorem isRightAdjointableAlong_of_generated (hp : IsCoCartesianFibration p)
    (w : top ≫ right = left ≫ bottom) {G : Transport p top} {G' : Transport p bottom}
    {U : Transport p left} {V : Transport p right}
    {H : fibreQCat p j ⟶ fibreQCat p i} {H' : fibreQCat p l ⟶ fibreQCat p k}
    (adj : Bicategory.Adjunction G.functor H) (adj' : Bicategory.Adjunction G'.functor H')
    (hU : SSet.PreservesSmallColimits.{w} U.functor.hom)
    (hV : SSet.PreservesSmallColimits.{w} V.functor.hom)
    (hH : SSet.PreservesSmallColimits.{w} H.hom) (hH' : SSet.PreservesSmallColimits.{w} H'.hom)
    {Q : Set ((fibreQCat p j).obj _⦋0⦌)} (hQ : GeneratesSmall.{w} (fibreQCat p j).obj Q)
    (h : ∀ x ∈ Q, PreservesCartesianAt (indexFunctor p) top left right bottom
      ((fibreHo p j).obj (HomotopyCategory.mk x))) :
    IsRightAdjointableAlong p top left right bottom := by
  obtain ⟨α, hα⟩ := ComplementaryLemmas.exists_isCompatibleTransformation hp w G U V G'
  refine ⟨G, U, V, G', α, hα, H, H', adj, adj', TwoCells.isIso_of_generated
    (PresentableObj.preservesSmallColimits_comp hH hU)
    (PresentableObj.preservesSmallColimits_comp hV hH') _ hQ fun x hx => ?_⟩
  exact isIso_mate_of_preservesCartesianAt
    (isFibreModel_fibreHo i) (isFibreModel_fibreHo j) (isFibreModel_fibreHo k)
    (isFibreModel_fibreHo l) G.arrowAt G.isStronglyCocartesian_arrowAt G.map_comp_arrowAt
    G'.arrowAt G'.isStronglyCocartesian_arrowAt G'.map_comp_arrowAt
    U.arrowAt U.isStronglyCocartesian_arrowAt V.arrowAt V.isStronglyCocartesian_arrowAt
    V.map_comp_arrowAt (squareIsoAt α) hα.arrowAt_comp (TwoCells.homotopyAdjunction adj)
    (TwoCells.homotopyAdjunction adj') (HomotopyCategory.mk x) (h x hx) _
    ((app_mate_counit adj adj' α.inv x).trans (congrArg (· ≫ _) ((Iso.hom_comp_eq_id _).1
      ((TwoCells.app_comp α.hom α.inv _).symm.trans
        ((congrArg (TwoCells.app · _) α.hom_inv_id).trans (TwoCells.app_id _ _))))))

end InfinityCat

end
