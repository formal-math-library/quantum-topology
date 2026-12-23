/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.BordismComp

/-!
# Two refinements of one coloured graph

If two coloured upright graphs refine a third one, and the graph of the first refines that of the
second, then it does so with its colouring.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.exists_cancel`: for colourings.
* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.exists_cancel`: for graphs between coloured
  surfaces.
-/

open Set CategoryTheory TensorCat FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] {F F' H : C ⥤ C} (θ : F' ⋙ F ≅ H)

/-- The converse of `comp_transIso_hom`. -/
theorem comp_eq_of_comp_transIso {X Y Z X' Y' Z' : C} {f : X ≅ F.obj Y} {f' : X' ≅ F.obj Y'}
    {g : Y ≅ F'.obj Z} {g' : Y' ≅ F'.obj Z'} {l : X ⟶ X'} {n : Y ⟶ Y'} {m : Z ⟶ Z'}
    (h : l ≫ (transIso θ f' g').hom = (transIso θ f g).hom ≫ H.map m)
    (hn : n ≫ g'.hom = g.hom ≫ F'.map m) : l ≫ f'.hom = f.hom ≫ F.map n := by
  have h' := comp_transIso_hom θ (l := f.hom ≫ F.map n ≫ f'.inv) (f := f) (f' := f') (by simp) hn
  obtain rfl : l = f.hom ≫ F.map n ≫ f'.inv := (cancel_mono _).1 (h.trans h'.symm)
  simp

end FurtherTheory.GraphHQFT

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b c : G} {X Y Z : C}

theorem exists_compIso_left_eq (h : a * b = c) (f : X ≅ (T.F c).obj Z) (g : Y ≅ (T.F b).obj Z) :
    ∃ f' : X ≅ (T.F a).obj Y, T.compIso h f' g = f :=
  ⟨f ≪≫ T.splitIso h Z ≪≫ (T.F a).mapIso g.symm, by
    ext
    simp [compIso, transIso, splitIso]⟩

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace UprightGraph.Refinement

variable {V W Z : HQFT.Cobordism.{0} 2} {Γ'' : UprightGraph Z} {Γ' : UprightGraph W}
  {Γ : UprightGraph V} {j' : W.W → Z.W} {j : V.W → W.W} {j₁ : V.W → Z.W}

/-- A graph refines another one through a given embedding in one way only. -/
instance : Subsingleton (Γ'.Refinement Γ j) where
  allEq F F' := by
    have h₁ : F.arc = F'.arc := funext (F.arc_unique F')
    have h₂ : F.coupon = F'.coupon := funext fun c => by
      by_contra hc
      have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
      exact (Γ'.coupon_disjoint _ _ hc).ne_of_mem (mem_image_of_mem _ hq) (mem_image_of_mem _ hq)
        ((F.coupon_eq c hq).trans (F'.coupon_eq c hq).symm)
    cases F
    cases F'
    cases h₁
    cases h₂
    rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {g'' : C(↥Γ''.supportᶜ, X)}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {u'' : Γ''.Colouring φ g'' S} {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S}

theorem ColouringIso.exists_cancel (F' : Γ''.Refinement Γ' j') (hg' : Agree j' g'' g')
    {F : Γ'.Refinement Γ j} {hg : Agree j g' g} (E : F.ColouringIso hg u' u)
    {hg₁ : Agree (j' ∘ j) g'' g} (E₁ : (F'.comp F).ColouringIso hg₁ u'' u) :
    ∃ E' : F'.ColouringIso hg' u'' u', E'.comp hg' hg hg₁ E = E₁ := by
  choose θ hθ using fun r => S.action.exists_compIso_left_eq
    (arcElem_mul hg' hg hg₁ φ (F' := F') (F := F) (r'' := r) rfl rfl (u''.track r) (u'.track _)
      (u.track _)) (E₁.iso r) (E.iso (F'.arc r))
  have hθ' : compArcIso hg' hg hg₁ θ E.iso = E₁.iso := funext hθ
  refine ⟨⟨θ, fun c => ?_, fun c hc => ?_⟩, ?_⟩
  · by_cases hc : c ∈ range F.coupon
    · obtain ⟨c, rfl⟩ := hc
      have h := E₁.hom_comp c
      rw [← hθ', ← baseIso_comp hg' hg hg₁ θ E.iso (τ' := u'.couponTrack) c true,
        ← baseIso_comp hg' hg hg₁ θ E.iso (τ' := u'.couponTrack) c false] at h
      exact comp_eq_of_comp_transIso _ h (E.hom_comp c)
    · have hc' : F'.coupon c ∉ range (F'.comp F).coupon := fun ⟨a, ha⟩ =>
        hc ⟨a, F'.injective_coupon ha⟩
      rw [E.hom_inserted c hc, E₁.hom_inserted _ hc', ← hθ']
      exact congrArg Iso.hom (insertedIso_trans hg' hg hg₁ θ E.iso hc hc')
  · have hc' : c ∉ range (F'.comp F).coupon := fun ⟨a, ha⟩ => hc ⟨F.coupon a, ha⟩
    rw [E₁.hom_inserted c hc', ← hθ']
    exact congrArg Iso.hom (insertedIso_comp hg' hg hg₁ θ E.iso hc hc')
  · cases E₁
    cases hθ'
    rfl

end UprightGraph.Refinement

namespace UprightBordism.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {P₁ P' P : UprightBordism M N}

theorem exists_cancel (R₁ : P₁.Refinement P) (R' : P'.Refinement P)
    (θ : P'.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ P₁.space.W)
    (hθ : P'.space.orientation.IsPreserving P₁.space.orientation θ)
    (hR : ∀ v, θ (R'.toDiffeomorph v) = R₁.toDiffeomorph v) (F : P₁.graph.Refinement P'.graph θ) :
    ∃ R : P₁.Refinement P', R.toDiffeomorph = θ ∧ R.comp R' = R₁ := by
  obtain ⟨d, hd, hp₁, F₁, hg₁, E₁, hE₁⟩ := R₁
  obtain rfl : R'.toDiffeomorph.trans θ = d := Diffeomorph.ext hR
  obtain rfl : F.comp R'.refines = F₁ := Subsingleton.elim _ _
  have hg : UprightGraph.Refinement.Agree θ P₁.map P'.map := fun w₁ w' h => by
    rw [hg₁ w₁ (R'.back w') (h.trans (congrArg θ (R'.coe_back w').symm)),
      R'.agree w' (R'.back w') (R'.coe_back w').symm]
  have hp : ∀ m, θ (P'.place m) = P₁.place m := fun m =>
    (congrArg θ (R'.place_eq m).symm).trans (hp₁ m)
  obtain ⟨E, rfl⟩ := R'.colouringIso.exists_cancel F hg E₁
  refine ⟨⟨θ, hθ, hp, F, hg, E, fun i => ?_⟩, rfl, rfl⟩
  refine S.action.compIso_left_inj (UprightCobordism.between_mul_arcElem R'.refines R'.place_eq
    R'.agree i (P'.colouring.track _) (P.colouring.track _)) _ (Eq.trans ?_
      (R'.compIso_colourIso i).symm)
  exact (S.action.compIso_assoc _ _ _ _ _ _ _).trans ((congrArg (S.action.compIso _ _)
    (UprightGraph.Refinement.arcIso_comp hg R'.agree hg₁ E.iso R'.colouringIso.iso
      (UprightCobordism.arc_arcAt F hp i)
      (UprightCobordism.arc_arcAt R'.refines R'.place_eq i)).symm).trans (hE₁ i))

end UprightBordism.Refinement

end FurtherTheorems.GraphHQFT

end
