import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single

/-!
# Maps of sheaves that are constant on closed subspaces of a cover

Let a space be a smooth cover of a quotient stack, with connected fibres, and let the inverse image
of a sheaf be the sheaf of the locally constant functions on a closed subspace. Then every map from
the inverse image of another sheaf comes from the quotient stack. So do the endomorphisms of the
constant sheaf on a closed part, also for quotient stacks between the space and the quotient stack.

## Main results

* `WebsterWilliamson.QuotientStack.Map.exists_comp_eq_fromSpace`: quotient stacks with one space.
* `FurtherNotions.WebsterWilliamson.bijective_inverseImage_map`: maps from inverse images.
* `FurtherNotions.WebsterWilliamson.bijective_map_closedPart_constantTwist`: endomorphisms of constant
  sheaves on closed parts.
* `FurtherNotions.WebsterWilliamson.exists_iso_map_eq`: isomorphisms that come from isomorphisms.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k] {S T : QuotientStack k}

/-- The space of a quotient stack is a connected cover of every quotient stack with the same space
that lies over it. -/
theorem Map.exists_comp_eq_fromSpace {F : Type} [CommRing F] [Algebra k F]
    (h : S.fromSpace.IsConnectedCover F) (φ : Map S T)
    (hφ : ∀ (A : Type) [CommRing A] [Algebra k A], Function.Bijective (φ.onPoints (A := A))) :
    ∃ θ : Map T.spaceStack S, θ.IsConnectedCover F ∧ φ.comp θ = T.fromSpace := by
  let e (A : Type) [CommRing A] [Algebra k A] : S.Points A ≃ T.Points A := .ofBijective _ (hφ A)
  have he {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (x : T.Points A) : (e B).symm (mapPoint f x) = mapPoint f ((e A).symm x) := by
    rw [Equiv.symm_apply_eq]
    exact (congrArg _ ((e A).apply_symm_apply x).symm).trans (φ.onPoints_mapPoint f _).symm
  let θ : Map T.spaceStack S :=
    { onGroup := fun _ _ _ ↦ 1
      onPoints := fun {A} _ _ x ↦ (e A).symm x
      onGroup_mapGroup := fun _ _ ↦ (map_one _).symm
      onPoints_mapPoint := fun f x ↦ he f x
      onPoints_smul := fun _ _ ↦ (one_smul _ _).symm }
  have hθ {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : θ.onPoints (e A x) = x :=
    (e A).symm_apply_apply x
  have hm {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (x : S.Points A) (y : T.spaceStack.Points B) :
      y = mapPoint (S := T.spaceStack) f (e A x) ↔ θ.onPoints y = mapPoint f x := by
    refine (e B).symm.injective.eq_iff.symm.trans (Eq.congr_right ?_)
    exact (he f _).trans (congrArg _ ((e A).symm_apply_apply x))
  refine ⟨θ, ⟨fun A _ _ y ↦ ?_, fun L _ _ x y t h' ↦ ?_, fun A _ _ _ _ y P ↦ ?_⟩, ?_⟩
  · obtain ⟨B, _, _, _, _, x, t, hB, hx⟩ := h.exists_isUniversal A y
    refine ⟨B, _, _, _, ‹_›, e B x, t, hB, (congrArg _ (hθ x)).trans hx.smul_onPoints, ?_⟩
    intro C _ _ f x' g hx'
    refine (existsUnique_congr fun σ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_).2
      (hx.existsUnique f (θ.onPoints x') g hx')
    exact hm σ.1 x x'
  · obtain ⟨D, _, _, _, i, z, s, a, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
      h.exists_path L (θ.onPoints x) (θ.onPoints y) t h'
    refine ⟨D, _, ‹_›, _, i, e D z, s, a, b, ?_, h₂, h₃, ?_, h₅, ?_, h₇⟩
    · exact (congrArg _ (hθ z)).trans (h₁.trans (he i x).symm)
    · exact ((hm a z x).2 h₄.symm).symm
    · exact ((hm b z y).2 h₆.symm).symm
  · obtain ⟨c, hc, x, t, h'⟩ := h.exists_section A y P
    exact ⟨c, hc, e _ x, t, (congrArg _ (hθ x)).trans h'⟩
  · have key {U : QuotientStack k} {f g : Map U T} (h : f.onGroup = g.onGroup)
        (h' : @f.onPoints = @g.onPoints) : f = g := by
      cases f
      cases g
      cases h
      cases h'
      rfl
    exact key (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ MonoidHom.comp_one _)
      (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ funext (e A).apply_symm_apply)

end WebsterWilliamson.QuotientStack

namespace FurtherNotions.WebsterWilliamson

section Functors

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {L : A ⥤ B} {X Y X' Y' : A}

/-- A left adjoint is bijective on the maps to an object where the unit is an isomorphism. -/
theorem bijective_map_of_isIso_unit {G : B ⥤ A} (adj : L ⊣ G) (X : A) {Y : A}
    [IsIso (adj.unit.app Y)] : Function.Bijective (L.map (X := X) (Y := Y)) := by
  have h₁ (f : X ⟶ Y) : L.map f = (adj.homEquiv _ _).symm (f ≫ adj.unit.app Y) := by
    rw [Equiv.eq_symm_apply, adj.homEquiv_unit]
    exact (adj.unit.naturality f).symm
  exact (congrArg Function.Bijective (funext h₁)).mpr ((adj.homEquiv _ _).symm.bijective.comp
    (asIso (adj.unit.app Y)).homToEquiv.bijective)

/-- If the composite of a functor with a faithful functor is bijective on the maps between two
objects, then so is the functor. -/
theorem bijective_map_of_comp {N : B ⥤ C} [N.Faithful] {H : A ⥤ C} (c : L ⋙ N ≅ H)
    (h : Function.Bijective (H.map (X := X) (Y := Y))) :
    Function.Bijective (L.map (X := X) (Y := Y)) := by
  have h₁ (f : X ⟶ Y) : H.map f = c.inv.app X ≫ N.map (L.map f) ≫ c.hom.app Y :=
    (NatIso.naturality_1 c f).symm
  refine ⟨fun f g hfg ↦ h.1 (by rw [h₁, h₁, hfg]), fun g ↦ ?_⟩
  obtain ⟨f, hf⟩ := h.2 (c.inv.app X ≫ N.map g ≫ c.hom.app Y)
  refine ⟨f, N.map_injective ?_⟩
  rwa [h₁, cancel_epi, cancel_mono] at hf

/-- If a functor is bijective on the maps between two objects, then also for isomorphic objects. -/
theorem bijective_map_of_iso (e : X ≅ X') (e' : Y ≅ Y')
    (h : Function.Bijective (L.map (X := X') (Y := Y'))) :
    Function.Bijective (L.map (X := X) (Y := Y)) := by
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
    (((L.mapIso e).homCongr (L.mapIso e')).symm.bijective.comp
      (h.comp (e.homCongr e').bijective))
  simp

/-- Every isomorphism between the values of a functor at two isomorphic objects comes from an
isomorphism, if the functor is bijective on the endomorphisms of one of them. -/
theorem exists_iso_map_eq (h : Function.Bijective (L.map (X := X) (Y := X))) (w : X ≅ Y)
    (e : L.obj X ≅ L.obj Y) : ∃ w' : X ≅ Y, L.map w'.hom = e.hom := by
  obtain ⟨f, hf⟩ := h.2 (e.hom ≫ L.map w.inv)
  obtain ⟨g, hg⟩ := h.2 (L.map w.hom ≫ e.inv)
  have h₁ : f ≫ g = 𝟙 X := h.1 (by simp [hf, hg, ← L.map_comp_assoc])
  have h₂ : g ≫ f = 𝟙 X := h.1 (by simp [hf, hg, ← L.map_comp])
  exact ⟨⟨f, g, h₁, h₂⟩ ≪≫ w, by simp [hf, ← L.map_comp]⟩

end Functors

/-- The maps between two objects are the maps between their shifts in the derived category. -/
theorem bijective_shift_single {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (X Y : A) (d : ℤ) :
    Function.Bijective fun f : X ⟶ Y ↦ ((Plus.singleFunctor A 0).map f)⟦d⟧' :=
  ⟨fun _ _ h ↦ (Plus.singleFunctor A 0).map_injective ((shiftFunctor _ d).map_injective h),
    fun f ↦ by
      obtain ⟨f, rfl⟩ := (shiftFunctor _ d).map_surjective f
      obtain ⟨f, rfl⟩ := (Plus.singleFunctor A 0).map_surjective f
      exact ⟨f, rfl⟩⟩

/-- If an exact functor is bijective on the maps between two objects, then also for shifts of
them. -/
theorem bijective_map_twist {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {O O' : ℤ → A} {b : ℤ}
    (h : Function.Bijective (G.map (X := O b) (Y := O' b))) :
    Function.Bijective (G.mapDerivedPlus.map (X := twist O b) (Y := twist O' b)) := by
  refine (Function.Bijective.of_comp_iff _ (bijective_shift_single (O b) (O' b) (2 * b))).1 ?_
  let i (X : A) := shiftSingleIso G (2 * b) X
  refine (congrArg Function.Bijective (funext fun f ↦ ?_)).mpr
    (((i (O b)).homCongr (i (O' b))).symm.bijective.comp
      ((bijective_shift_single (G.obj (O b)) (G.obj (O' b)) (2 * b)).comp h))
  exact ((Iso.eq_comp_inv _).2 (map_comp_shiftSingleIso G (2 * b) f)).trans (Category.assoc _ _ _)

variable {k : Type} [Field k] [Fintype k] {T S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {φ : Map T S}
  (h : φ.IsConnectedCover F) {Z : Set (SemiInvariant T)}

include h

/-- Every map between the inverse images of two sheaves comes from a map of the sheaves, if the
second one is the sheaf of the locally constant functions on a closed subspace. -/
theorem bijective_inverseImage_map {R : Type} [CommRing R] (M : ℕᵒᵖ ⥤ ModuleCat.{0} R) (θ : Aut M)
    {U : OpenPart S} (hU : φ.IsComplement U Z) (X : Charts.WeilSheaf S F R)
    {Y : Charts.WeilSheaf S F R}
    (e : (inverseImage h.isSmooth R).obj Y ≅ locallyConstantSheaf F M θ Z) :
    Function.Bijective ((inverseImage h.isSmooth R).map (X := X) (Y := Y)) := by
  obtain ⟨v, a, hv⟩ := h.exists_adjunction
  let adj := adjointSectionsAdjunction R a
  have h₁ := h.isIso_counit M θ hU a hv
  have := h.faithful_inverseImage R
  have h₂ : IsIso (adj.counit.app ((inverseImage h.isSmooth R).obj Y)) :=
    (NatTrans.isIso_app_iff_of_iso adj.counit e).2 h₁
  have h₃ : (inverseImage h.isSmooth R).map (adj.unit.app Y) =
      inv (adj.counit.app ((inverseImage h.isSmooth R).obj Y)) :=
    IsIso.eq_inv_of_inv_hom_id (adj.left_triangle_components Y)
  have h₄ : IsIso ((inverseImage h.isSmooth R).map (adj.unit.app Y)) := h₃ ▸ inferInstance
  have h₅ : IsIso (adj.unit.app Y) := isIso_of_reflects_iso _ (inverseImage h.isSmooth R)
  exact bijective_map_of_isIso_unit adj X

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {P : QuotientStack k} {f : Map P S}
  (hf : f.IsSmooth) {θ : Map T P} (hθ : θ.IsConnectedCover F) (hfθ : f.comp θ = φ) {U : OpenPart S}
  (hU : φ.IsComplement U Z)

include hθ hfθ hU

/-- Every endomorphism of the inverse image of the constant sheaf on a closed part comes from an
endomorphism. -/
theorem bijective_map_closedPart_constantTwist (b : ℤ) :
    Function.Bijective ((inverseImage hf ℤ_[ℓ]).mapDerivedPlus.map
      (X := (Charts.closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b))
      (Y := (Charts.closedPart F ℤ_[ℓ] U false).obj (constantTwist F ℓ S b))) := by
  have := hθ.faithful_inverseImage ℤ_[ℓ]
  obtain ⟨i⟩ := nonempty_inverseImage_closedPartObj_iso h.isSmooth (adicQuotients ℓ ℤ_[ℓ])
    (scalarAut _ ((isUnit_natCard k ℓ).unit ^ (-b))) fun p : Chart T F ↦ hU p.ring p.point
  obtain ⟨j, -⟩ := exists_closedPartTwistIso F ℓ U b
  exact bijective_map_of_iso j.symm j.symm (bijective_map_twist _ (b := b) (bijective_map_of_comp
    (compositeIso F ℓ hf hθ.isSmooth h.isSmooth hfθ) (bijective_inverseImage_map h _ _ hU _ i)))

end FurtherNotions.WebsterWilliamson
