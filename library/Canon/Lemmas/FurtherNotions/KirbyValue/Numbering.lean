/-
The value of a family of bands does not depend on the numbering of the 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.MapValue
import Canon.Lemmas.FurtherNotions.KirbyPlug.Permutation
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# The numbering of the handles

The colours of the coupons in the picture of a family of bands are taken from a category in which
the 1-handles are numbered.  A permutation of the numbers is a functor of this category which keeps
the value with the handles put in.  So a family of bands has only one value.

## Main results

* `FurtherNotions.RelativeHandlebody.presentedVal_eq_map`: the value of a graph with carried colours.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.unique`: the value is unique.
-/

open Set Function Metric Topology CategoryTheory MonoidalCategory RibbonGraphB
open LatticeConjectures.Skein (mapSpaceFigure mapPt)

universe v u

noncomputable section

namespace FurtherNotions

namespace KirbyPlug

open Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ} {N N' : ℕ}

/-- A functor between the categories with the feet of `N` and of `N'` handles carries the feet of
the handle `j` to those of the handle `j'`. -/
structure CarriesHandle (F : Map (handles hθ R N) (handles hθ R N')) (j : Fin N) (j' : Fin N') :
    Prop where
  firstFoot (P : C) : F.functor.map (firstFoot P j) = firstFoot P j'
  secondFoot (P : C) : F.functor.map (secondFoot P j) = secondFoot P j'

namespace CarriesHandle

variable {F : Map (handles hθ R N) (handles hθ R N')} {j : Fin N} {j' : Fin N'}

/-- A functor that carries the handle `j` to the handle `j'` carries the coupon of its first foot to
that of the first foot of `j'`. -/
theorem firstPlug (h : CarriesHandle F j j') (A B : C) :
    F.functor.map (firstPlug j A B) = KirbyPlug.firstPlug j' A B := by
  rw [KirbyPlug.firstPlug, Functor.map_comp, Functor.map_comp, Map.functor_map_whiskerLeft,
    h.firstFoot, F.functor_map_incl]
  exact congrArg (· ≫ _) (F.functor_map_incl _)

/-- A functor that carries the handle `j` to the handle `j'` carries the coupon of its second foot
to that of the second foot of `j'`. -/
theorem secondPlug (h : CarriesHandle F j j') (A B : C) :
    F.functor.map (secondPlug j A B) = KirbyPlug.secondPlug j' A B := by
  rw [KirbyPlug.secondPlug, Functor.map_comp, Functor.map_comp, Map.functor_map_whiskerRight,
    Functor.map_comp, h.secondFoot, F.functor_map_incl, F.functor_map_incl]
  exact congrArg (· ≫ _) (F.functor_map_incl _)

end CarriesHandle

attribute [local instance] KirbyValue.rightRigidCategory in
/-- A functor that carries the handle `j` to the handle `j'` carries the coupons of both feet, with
any numbers of strands at the bottom and at the top. -/
theorem CarriesHandle.plug {F : Map (handles KirbyValue.isRibbon_twist kirbyRings N)
    (handles KirbyValue.isRibbon_twist kirbyRings N')} {j : Fin N} {j' : Fin N'}
    (h : CarriesHandle F j j') (e : Bool) (m n : ℕ) :
    F.functor.map (plug j e m n) = KirbyPlug.plug j' e m n := by
  cases e
  · exact h.firstPlug _ _
  · exact h.secondPlug _ _

end KirbyPlug

namespace RelativeHandlebody

open Kirby KirbyPlug Enlargement

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t n : ℕ}

/-- When a functor changes the colour over the feet on the floor or on the ceiling, the points of
the boundary are the images of the old ones. -/
theorem pts_footBoundary_map {C V : Type*} [Category C] [Category V] (F : C ⥤ V) (X : C) (n : ℕ) :
    (footBoundary (F.obj X) n).pts = mapPt F '' (footBoundary X n).pts := by
  ext a
  constructor
  · rintro ⟨i, hi, e, rfl⟩
    exact ⟨_, ⟨i, hi, e, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, e, rfl⟩, rfl⟩
    exact ⟨i, hi, e, rfl⟩

section

variable {N' : ℕ} {F : Map (handles KirbyValue.isRibbon_twist kirbyRings N)
  (handles KirbyValue.isRibbon_twist kirbyRings N')} {D : FeetDiagram N s t}
  {D' : FeetDiagram N' s t}

/-- **Values with carried colours.**  The value of a graph is natural in the category with the feet
of the handles. -/
theorem presentedVal_eq_map (h : D'.figure = mapSpaceFigure F.functor D.figure) :
    eqToHom (evalObj_footBoundary s).symm ≫
        D'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) ≫
        eqToHom (evalObj_footBoundary t) =
      F.functor.map (eqToHom (evalObj_footBoundary s).symm ≫
        D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) ≫
        eqToHom (evalObj_footBoundary t)) := by
  have key := presentedVal_heq (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (isRibbon_twistIso _ KirbyValue.isRibbon_twist) F.isRecolouring
    (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) (isCentred_footBoundary _ s)
    (isCentred_footBoundary _ t) (pts_footBoundary_map F.functor (KirbyPlug.strands 1) s)
    (pts_footBoundary_map F.functor (KirbyPlug.strands 1) t) D D' h
  have e {X Y X' Y' : KirbyFeet N} (p : X' = X) (f : X ⟶ Y) (q : Y = Y') :
      F.functor.map (eqToHom p ≫ f ≫ eqToHom q) ≍ F.functor.map f := by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  exact eq_of_heq ((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    (key.trans (e (evalObj_footBoundary s).symm _ (evalObj_footBoundary t)).symm)))

/-- A functor that keeps the parts with all handles put in keeps the value of a graph with the
handles put in. -/
theorem closedVal_eq_of_map
    (hF : ∀ {X Y : KirbyTangleCat} (f : (handles KirbyValue.isRibbon_twist kirbyRings N).Hom X Y),
      contract (F.map f) = contract f)
    (h : D'.figure = mapSpaceFigure F.functor D.figure) : closedVal D' = closedVal D :=
  (congrArg contract (presentedVal_eq_map h)).trans (hF _)

end

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}

/-- Pictures with carried colours. -/
theorem OneHandlebody.picture_map {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C') (X : C)
    {u : AttachingMap → Bool → Arrow C} {u' : AttachingMap → Bool → Arrow C'}
    (h : ∀ φ ∈ V.region.feet, ∀ e, u' φ e = F.mapArrow.obj (u φ e)) :
    V.picture ρ g (F.obj X) u' = mapSpaceFigure F (V.picture ρ g X u) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
    exact ⟨_, ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, rfl⟩
    exact ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
  · rintro ⟨φ, hφ, e, rfl⟩
    exact ⟨_, ⟨φ, hφ, e, rfl⟩, Prod.ext rfl (h φ hφ e).symm⟩
  · rintro ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
    exact ⟨φ, hφ, e, Prod.ext rfl (h φ hφ e).symm⟩

/-- **The value does not depend on the numbering of the handles**: a family of bands has only one
value at a cut. -/
theorem OneHandlebody.HasValue.unique {a b : Combination s t} (ha : V.HasValue ρ g a)
    (hb : V.HasValue ρ g b) : a = b := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  obtain ⟨N', ι', u', D', hu', hD', rfl⟩ := hb
  obtain ⟨σ, hσ'⟩ : ∃ σ : Fin N ≃ Fin N', ∀ j, ι' (σ j) = ι j :=
    ⟨(Equiv.ofInjective ι hu.injective).trans ((Equiv.setCongr (hu.range_eq.trans
      hu'.range_eq.symm)).trans (Equiv.ofInjective ι' hu'.injective).symm), fun j => by
        simp [Equiv.apply_ofInjective_symm]⟩
  obtain rfl : N = N' := by simpa using Fintype.card_congr σ
  obtain ⟨F, hF, hF', hc⟩ := exists_map_permutation (hθ := KirbyValue.isRibbon_twist)
    (R := kirbyRings) σ
  refine (closedVal_eq_of_map hc ?_).symm
  rw [hD, hD']
  refine picture_map F.functor (KirbyPlug.strands 1) fun φ hφ e => ?_
  obtain ⟨j, rfl⟩ := hu.range_eq.ge hφ
  rw [hu.colour_eq]
  refine Eq.trans ?_ (congrArg Arrow.mk
    ((⟨fun P => hF P j, fun P => hF' P j⟩ : CarriesHandle F j (σ j)).plug e _ _)).symm
  have key := hu'.colour_eq (σ j) e
  rwa [hσ'] at key

end RelativeHandlebody

end FurtherNotions

end
