/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.ColouringIso

/-!
# Composition of refinements

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.comp`: a refinement of a refinement.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.comp`: its colouring.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

open FurtherTheory.GraphHQFT.RibbonGraph (portPlace_mem)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V W Z : HQFT.Cobordism.{0} 2} {Γ'' : UprightGraph Z} {Γ' : UprightGraph W}
  {Γ : UprightGraph V} {j' : W.W → Z.W} {j : V.W → W.W}

/-- A refinement of a refinement of a graph is a refinement of the graph. -/
def comp (F' : Γ''.Refinement Γ' j') (F : Γ'.Refinement Γ j) : Γ''.Refinement Γ (j' ∘ j) where
  continuous := F'.continuous.comp F.continuous
  injective := F'.injective.comp F.injective
  mapsTo_boundary := F'.mapsTo_boundary.comp F.mapsTo_boundary
  mapsTo_support := F'.mapsTo_support.comp F.mapsTo_support
  arc := F.arc ∘ F'.arc
  coupon := F'.coupon ∘ F.coupon
  injective_coupon := F'.injective_coupon.comp F.injective_coupon
  size_eq c := (F'.size_eq _).trans (F.size_eq c)
  arc_leg top c i := (congrArg F.arc (F'.arc_leg top _ i)).trans (F.arc_leg top c _)
  coupon_eq c p hp := (F'.coupon_eq _ hp).trans (congrArg j' (F.coupon_eq c hp))
  arc_eq r q hq := by
    obtain ⟨t, ht, h⟩ := F'.arc_eq r q hq
    obtain ⟨t', ht', h'⟩ := F.arc_eq (F'.arc r) (q.1, t, q.2.2) ⟨hq.1, ht, hq.2.2⟩
    exact ⟨t', ht', h.trans (congrArg j' h')⟩
  size_inserted c hc := by
    by_cases h : c ∈ range F'.coupon
    · obtain ⟨c, rfl⟩ := h
      exact (F'.size_eq c).trans (F.size_inserted c fun ⟨a, ha⟩ => hc ⟨a, congrArg _ ha⟩)
    · exact F'.size_inserted c h
  arc_inserted c hc i i' := by
    by_cases h : c ∈ range F'.coupon
    · obtain ⟨c, rfl⟩ := h
      have h := F.arc_inserted c (fun ⟨a, ha⟩ => hc ⟨a, congrArg _ ha⟩) (i.cast (F'.size_eq c))
        (i'.cast (F'.size_eq c))
      rwa [← F'.arc_leg, ← F'.arc_leg] at h
    · exact congrArg F.arc (F'.arc_inserted c h i i')
  coupon_inserted c hc i s hs t ht z hz := by
    by_cases h : c ∈ range F'.coupon
    · obtain ⟨c, rfl⟩ := h
      obtain ⟨t', ht', h⟩ := F.coupon_inserted c (fun ⟨a, ha⟩ => hc ⟨a, congrArg _ ha⟩)
        (i.cast (F'.size_eq c)) s hs t ht z hz
      rw [← F'.arc_leg] at h
      exact ⟨t', ht', (F'.coupon_eq c ⟨portPlace_mem (0 : Fin 1) hs, ht, hz⟩).trans
        (congrArg j' h)⟩
    · obtain ⟨t', ht', h⟩ := F'.coupon_inserted c h i s hs t ht z hz
      obtain ⟨t'', ht'', h'⟩ := F.arc_eq (F'.arc (Γ''.leg false ⟨c, i⟩)) (s, t', z) ⟨hs, ht', hz⟩
      exact ⟨t'', ht'', h.trans (congrArg j' h')⟩

variable {F' : Γ''.Refinement Γ' j'} {F : Γ'.Refinement Γ j}

theorem height_comp (r : Γ''.Arc) (t : I) :
    (F'.comp F).height r t = F.height (F'.arc r) (F'.height r t) :=
  (F'.comp F).eq_height ((F'.front_eq r t).trans (congrArg j' (F.front_eq (F'.arc r) _)))

variable {X : Type v'} [TopologicalSpace X] {x : X} {g'' : C(↥Γ''.supportᶜ, X)}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)}

include F' in
theorem Agree.comp (hg' : Agree j' g'' g') (hg : Agree j g' g) : Agree (j' ∘ j) g'' g := by
  intro w'' w h
  have hw : j w ∈ Γ'.supportᶜ := fun hw => w''.2 (h ▸ F'.mapsTo_support hw)
  exact (hg' w'' ⟨j w, hw⟩ h).trans (hg ⟨j w, hw⟩ w rfl)

variable (hg' : Agree j' g'' g') (hg : Agree j g' g) (hg'' : Agree (j' ∘ j) g'' g)

theorem arcClass_trans {r'' : Γ''.Arc} {r' : Γ'.Arc} {r : Γ.Arc} (hr' : F'.arc r'' = r')
    (hr : F.arc r' = r) : (F'.arcClass hg' hr').trans (F.arcClass hg hr) =
      (F'.comp F).arcClass hg'' ((congrArg F.arc hr').trans hr) := by
  subst hr' hr
  have h := along_comp (κ := g.comp (Γ.front (F.arc (F'.arc r''))))
    (κ' := g'.comp (Γ'.front (F'.arc r''))) (F.height _)
    (fun t => (F.map_front_eq hg rfl t).symm) (s := F'.height r'' 1) (t := 1)
    (F'.map_front_eq hg' rfl 1) rfl
  rw [arcClass, h, arcClass, along_trans]
  exact along_congr (height_comp r'' 1).symm rfl _ _

theorem couponClass_trans (c : Γ.Coupon) :
    (F'.couponClass hg' (F.coupon c)).trans (F.couponClass hg c) =
      (F'.comp F).couponClass hg'' c := by
  have h := along_comp (κ := g.comp (Γ.couponFront c)) (κ' := g'.comp (Γ'.couponFront (F.coupon c)))
    (.id _) (fun p => (F.map_couponFront_eq hg c p).symm) (s := (unitHalf, unitHalf))
    (t := (unitHalf, unitHalf)) (F'.map_couponFront_eq hg' (F.coupon c) _) rfl
  rw [couponClass, h, couponClass]
  exact along_trans _ _ _

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

theorem arcElem_mul {r'' : Γ''.Arc} {r' : Γ'.Arc} {r : Γ.Arc} (hr' : F'.arc r'' = r')
    (hr : F.arc r' = r) (ρ'' : Path.Homotopic.Quotient x (g'' (Γ''.front r'' 1)))
    (ρ' : Path.Homotopic.Quotient x (g' (Γ'.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    F'.arcElem hg' φ hr' ρ'' ρ' * F.arcElem hg φ hr ρ' ρ =
      (F'.comp F).arcElem hg'' φ ((congrArg F.arc hr').trans hr) ρ'' ρ := by
  rw [arcElem, arcElem, between_mul, arcClass_trans hg' hg hg'']
  rfl

theorem couponElem_mul {c : Γ.Coupon}
    (τ'' : Path.Homotopic.Quotient x (g'' (Γ''.couponFront (F'.coupon (F.coupon c))
      (unitHalf, unitHalf))))
    (τ' : Path.Homotopic.Quotient x (g' (Γ'.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) :
    F'.couponElem hg' φ τ'' τ' * F.couponElem hg φ τ' τ =
      (F'.comp F).couponElem hg'' φ τ'' τ := by
  rw [couponElem, couponElem, between_mul, couponClass_trans hg' hg hg'']
  rfl

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ}

section Data

variable {ρ'' : ∀ r, Path.Homotopic.Quotient x (g'' (Γ''.front r 1))}
  {ρ' : ∀ r, Path.Homotopic.Quotient x (g' (Γ'.front r 1))}
  {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))}
  {U'' : Γ''.Arc → C} {U' : Γ'.Arc → C} {U : Γ.Arc → C}
  (κ' : ∀ r, U'' r ≅ (S.action.F (F'.arcElem hg' φ rfl (ρ'' r) (ρ' (F'.arc r)))).obj
    (U' (F'.arc r)))
  (κ : ∀ r, U' r ≅ (S.action.F (F.arcElem hg φ rfl (ρ' r) (ρ (F.arc r)))).obj (U (F.arc r)))

/-- The isomorphism of the colours for a composite. -/
def compArcIso (r : Γ''.Arc) : U'' r ≅ (S.action.F ((F'.comp F).arcElem hg'' φ rfl (ρ'' r)
    (ρ ((F'.comp F).arc r)))).obj (U ((F'.comp F).arc r)) :=
  S.action.compIso (arcElem_mul hg' hg hg'' φ rfl rfl _ _ _) (κ' r) (κ (F'.arc r))

theorem arcIso_comp {r'' : Γ''.Arc} {r' : Γ'.Arc} {r : Γ.Arc} (hr' : F'.arc r'' = r')
    (hr : F.arc r' = r) : (F'.comp F).arcIso hg'' (compArcIso hg' hg hg'' κ' κ)
        ((congrArg F.arc hr').trans hr) =
      S.action.compIso (arcElem_mul hg' hg hg'' φ hr' hr _ _ _) (F'.arcIso hg' κ' hr')
        (F.arcIso hg κ hr) := by
  subst hr' hr
  rfl

variable {τ'' : ∀ c, Path.Homotopic.Quotient x (g'' (Γ''.couponFront c (unitHalf, unitHalf)))}
  {τ' : ∀ c, Path.Homotopic.Quotient x (g' (Γ'.couponFront c (unitHalf, unitHalf)))}
  {τ : ∀ c, Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))}

theorem baseIso_comp (c : Γ.Coupon) (top : Bool) :
    S.action.compIso (couponElem_mul hg' hg hg'' φ _ _ _)
        (F'.baseIso hg' (τ' := τ'') (τ := τ') κ' (F.coupon c) top)
        (F.baseIso hg (τ := τ) κ c top) =
      (F'.comp F).baseIso hg'' (τ' := τ'') (τ := τ) (compArcIso hg' hg hg'' κ' κ) c top := by
  refine (tensorIso_transIso (S.action.mulIso (couponElem_mul hg' hg hg'' φ _ _ _)) _ _ _ _
    _).symm.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
  exact (S.action.moveIso_comp _ _ _ _ (arcElem_mul hg' hg hg'' φ _ _ _ _ _) _
    ((F'.comp F).elem_mul_arcElem hg'' φ top c i _ _ _ _).symm).trans
      (congrArg (S.action.moveIso _) (arcIso_comp hg' hg hg'' κ' κ _ _).symm)

theorem insertedIso_comp {c : Γ''.Coupon} (hc : c ∉ range F'.coupon)
    (hc' : c ∉ range (F'.comp F).coupon) :
    (F'.comp F).insertedIso hg'' (τ' := τ'') (compArcIso hg' hg hg'' κ' κ) hc' =
      F'.insertedIso hg' (τ' := τ'') κ' hc := by
  refine congrArg (tensorIso _ _) (funext fun i => ?_)
  have h₀ := arcIso_comp hg' hg hg'' κ' κ (r'' := Γ''.leg false ⟨c, i⟩) rfl rfl
  have h₁ := arcIso_comp hg' hg hg'' κ' κ (F'.arc_inserted c hc i i) rfl
  have h : elem φ (a := ⟨c, i⟩) (τ'' c) (ρ'' (Γ''.leg false ⟨c, i⟩)) *
      F'.arcElem hg' φ rfl (ρ'' (Γ''.leg false ⟨c, i⟩)) (ρ' (F'.arc (Γ''.leg false ⟨c, i⟩))) *
        F.arcElem hg φ rfl (ρ' (F'.arc (Γ''.leg false ⟨c, i⟩))) (ρ _) =
      elem φ (a := ⟨c, i⟩) (τ'' c) (ρ'' (Γ''.leg false ⟨c, i⟩)) *
        (F'.comp F).arcElem hg'' φ rfl (ρ'' (Γ''.leg false ⟨c, i⟩)) (ρ _) := by
    rw [mul_assoc]
    exact congrArg _ (arcElem_mul hg' hg hg'' φ rfl rfl _ _ _)
  refine Eq.trans (congrArg₂ (fun A B => A ≪≫ Iso.symm B)
    ((congrArg (S.action.compIso rfl (Iso.refl _)) h₀).trans
      (S.action.compIso_assoc _ _ _ rfl h _ rfl).symm)
    ((congrArg (S.action.compIso _ (Iso.refl _)) h₁).trans
      (S.action.compIso_assoc _ _ _ (F'.elem_mul_arcElem_inserted hg' φ hc i i
        (F'.arc_inserted c hc i i) rfl _ _ _ _) h _ _).symm))
    (S.action.compIso_trans_symm h _ _ _)

theorem insertedIso_trans {c : Γ'.Coupon} (hc : c ∉ range F.coupon)
    (hc' : F'.coupon c ∉ range (F'.comp F).coupon) :
    (F'.comp F).insertedIso hg'' (τ' := τ'') (compArcIso hg' hg hg'' κ' κ) hc' ≪≫
        F'.baseIso hg' (τ := τ') κ' c true =
      F'.baseIso hg' κ' c false ≪≫ (S.action.F _).mapIso (F.insertedIso hg (τ' := τ') κ hc) := by
  refine (tensorIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
    (tensorIso_map _ _ _ _ _).symm)
  set i' := i.cast (F'.size_eq c)
  have e₀ := F'.arc_leg false c i
  have e₁ := F'.arc_leg true c i
  have e := F.arc_inserted c hc i' i'
  have h₀ := arcIso_comp hg' hg hg'' κ' κ e₀ rfl
  have h₁ := arcIso_comp hg' hg hg'' κ' κ e₁ e
  have h : F'.couponElem hg' φ (τ'' (F'.coupon c)) (τ' c) *
      (elem φ (a := ⟨c, i'⟩) (τ' c) (ρ' (Γ'.leg false ⟨c, i'⟩)) *
        F.arcElem hg φ rfl (ρ' (Γ'.leg false ⟨c, i'⟩)) (ρ _)) =
      elem φ (a := ⟨F'.coupon c, i⟩) (τ'' (F'.coupon c)) (ρ'' (Γ''.leg false ⟨F'.coupon c, i⟩)) *
        (F'.comp F).arcElem hg'' φ ((congrArg F.arc e₀).trans rfl)
          (ρ'' (Γ''.leg false ⟨F'.coupon c, i⟩)) (ρ _) := by
    rw [← arcElem_mul hg' hg hg'' φ e₀ rfl _ (ρ' (Γ'.leg false ⟨c, i'⟩)), ← mul_assoc, ← mul_assoc]
    exact congrArg (· * _) (F'.elem_mul_arcElem hg' φ false c i _ _ _ _).symm
  refine (congrArg (· ≪≫ _) ((slotIso_congr _ _ _ _ _ _ _ ((congrArg F.arc e₀).trans rfl)
    ((congrArg F.arc e₁).trans e)).trans (congrArg₂ (fun A B => A ≪≫ Iso.symm B)
      ((congrArg (S.action.compIso rfl (Iso.refl _)) h₀).trans
        (S.action.compIso_moveIso_comp (F'.elem_mul_arcElem hg' φ false c i _ _ _ _).symm _ _ _
          rfl h rfl).symm)
      ((congrArg (S.action.compIso _ (Iso.refl _)) h₁).trans
        (S.action.compIso_moveIso_comp (F'.elem_mul_arcElem hg' φ true c i _ _ _ _).symm _ _ _
          (F.elem_mul_arcElem_inserted hg φ hc i' i' e rfl _ _ _ _) h _).symm)))).trans ?_
  exact S.action.compIso_trans_symm_trans h _ _ _ _

end Data

/-- If the colouring of a refinement is that of the graph, and this one refines another graph with
its colouring, then the first colouring is that of the last graph. -/
def ColouringIso.comp {u'' : Γ''.Colouring φ g'' S} {u' : Γ'.Colouring φ g' S}
    {u : Γ.Colouring φ g S} (E' : F'.ColouringIso hg' u'' u') (E : F.ColouringIso hg u' u) :
    (F'.comp F).ColouringIso hg'' u'' u where
  iso := compArcIso hg' hg hg'' E'.iso E.iso
  hom_comp c := by
    rw [← baseIso_comp hg' hg hg'' E'.iso E.iso (τ' := u'.couponTrack) c true,
      ← baseIso_comp hg' hg hg'' E'.iso E.iso (τ' := u'.couponTrack) c false]
    exact comp_transIso_hom _ (E'.hom_comp (F.coupon c)) (E.hom_comp c)
  hom_inserted c hc := by
    by_cases h : c ∈ range F'.coupon
    · obtain ⟨c, rfl⟩ := h
      have hc' : c ∉ range F.coupon := fun ⟨a, ha⟩ => hc ⟨a, congrArg _ ha⟩
      have h₁ := E'.hom_comp c
      rw [E.hom_inserted c hc'] at h₁
      rw [← cancel_mono (F'.baseIso hg' E'.iso c true).hom]
      exact h₁.trans (congrArg Iso.hom (insertedIso_trans hg' hg hg'' E'.iso E.iso hc' hc)).symm
    · rw [E'.hom_inserted c h]
      exact (congrArg Iso.hom (insertedIso_comp hg' hg hg'' E'.iso E.iso h hc)).symm

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
