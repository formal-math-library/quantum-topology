import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Translation

/-!
# Inverse images of cohomology classes on a closed substack

The inverse image of a cohomology class for a smooth map of quotient stacks has a restriction to
every closed substack. If the restriction of the map to the closed substack is smooth, then it
determines the restriction of the inverse image.

## Main definitions

* `WebsterWilliamson.QuotientStack.Equations.inclusion E`: the inclusion of the closed substack.
* `WebsterWilliamson.QuotientStack.Equations.restrictionMap`: the restriction of inverse images of
  sheaves.

## Main results

* `StatementNotions.EtaleCohomology.extMap_comp_mk₀`: natural transformations of exact functors.
* `WebsterWilliamson.QuotientStack.Equations.extMap_comp_restriction`: the restriction of inverse
  images of cohomology classes.
* `WebsterWilliamson.QuotientStack.Equations.extMap_comp_eq`: maps that agree on the closed
  substack.
-/

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits Opposite StatementNotions.EtaleCohomology
  StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {B : Type u'} [Category.{v'} B]
  [Abelian B] [HasExt.{w'} B] {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{w''} C]
  (R : Type*) [CommRing R] [Linear R A] [Linear R B] [Linear R C] {X Y : A} {X' Y' : B}
  {X'' Y'' : C} (V : A ⥤ B) [V.Additive] [V.Linear R] [PreservesFiniteLimits V]
  [PreservesFiniteColimits V] {e : V.obj X ≅ X'} {f : V.obj Y ≅ Y'} (W : A ⥤ C) [W.Additive]
  [W.Linear R] [PreservesFiniteLimits W] [PreservesFiniteColimits W] {e' : W.obj X ≅ X''}
  {f' : W.obj Y ≅ Y''}
  {D : C ⥤ B} [D.Additive] [PreservesFiniteLimits D] [PreservesFiniteColimits D] {n : ℕ}

/-- The action of exact functors on extensions respects natural transformations. -/
theorem extMap_comp_mk₀ [EnoughInjectives A] (η : V ⟶ W ⋙ D) {a : X' ⟶ D.obj X''}
    {b : Y' ⟶ D.obj Y''} (ha : η.app X ≫ D.map e'.hom = e.hom ≫ a)
    (hb : η.app Y ≫ D.map f'.hom = f.hom ≫ b) (x : Ext X Y n) :
    (extMap R V e f n x).comp (Ext.mk₀ b) (add_zero n) =
      (Ext.mk₀ a).comp ((extMap R W e' f' n x).mapExactFunctor D) (zero_add n) := by
  have := comp_preservesFiniteLimits W D
  have := comp_preservesFiniteColimits W D
  have ha' : e.inv ≫ η.app X = a ≫ D.map e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, ← D.map_comp, e'.hom_inv_id,
      D.map_id]
    exact (Category.comp_id _).symm
  have h := mapExactFunctor_comp_mk₀_app η x
  rw [mapExactFunctor_functor_comp] at h
  rw [extMap_apply, extMap_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ← hb, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_third_deg_zero (x.mapExactFunctor V), h]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, ha']

end StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Equations

/-- The inclusion of a closed substack. -/
def inclusion {k : Type} [CommRing k] {S : QuotientStack k} (E : Equations S) :
    Map E.closedStack S where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (E : Equations S) {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)
  (hE : (φ.comp E.inclusion).IsSmooth)

/-- The image of the closed part of a chart, as a chart over the image of the chart. -/
def closedChartMap (p : Chart S F) :
    (chartMap hE).obj ((E.closedChart F).obj p) ⟶ (chartMap hφ).obj p :=
  .mk (Ideal.Quotient.mkₐ k (E.ideal p.point)) 0 (fun _ ↦ rfl) 1
    ((one_smul _ _).trans (φ.onPoints_mapPoint _ _)) le_rfl

theorem closedChartMap_comp {p q : Chart S F} (f : p ⟶ q) :
    E.closedChartMap hφ hE p ≫ (chartMap hφ).map f =
      (chartMap hE).map ((E.closedChart F).map f) ≫ E.closedChartMap hφ hE q := by
  let π := Ideal.Quotient.mkₐ k (E.ideal p.point)
  have h : mapGroup π (φ.onGroup _ f.translation) * 1 =
      (1 : T.Group (p.ring ⧸ E.ideal p.point)) * φ.onGroup _ (mapGroup π f.translation) := by
    rw [one_mul, mul_one, φ.onGroup_mapGroup]
  refine Chart.Hom.ext rfl ((zero_add _).trans (add_zero _).symm) (h.trans ?_)
  exact congrArg (· * φ.onGroup _ (mapGroup π f.translation))
    (map_one (mapGroup (S := T) (E.closedAlgHom f))).symm

variable (R : Type) [CommRing R]

/-- The restriction of the inverse images of sheaves to the closed substack. -/
def restrictionMap : inverseImage (F := F) hφ R ⟶ inverseImage hE R ⋙ E.directImage F R where
  app M := ⟨{
    app p := M.obj.map (E.closedChartMap hφ hE p.unop).op
    naturality p q f := by
      have := congr(M.obj.map $(E.closedChartMap_comp hφ hE f.unop).op)
      exact (M.obj.map_comp _ _).symm.trans (this.trans (M.obj.map_comp _ _)) }⟩
  naturality M M' f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    (f.hom.naturality (E.closedChartMap hφ hE p.unop).op).symm))

variable {R} {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- The restriction of locally constant functions. -/
theorem restrictionMap_comp_locallyConstantIso
    (h₁ : ∀ p : Chart S F, ((chartMap hφ).obj p).locus ∅ = p.locus ∅)
    (h₂ : ∀ p : Chart E.closedStack F, ((chartMap hE).obj p).locus ∅ = p.locus ∅) :
    (E.restrictionMap hφ hE R).app (locallyConstantSheaf F M θ ∅) ≫
        (E.directImage F R).map (locallyConstantIso hE θ h₂).hom =
      (locallyConstantIso hφ θ h₁).hom ≫ E.restriction F M θ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  refine LocallyConstant.ext fun P ↦ ?_
  exact ConcreteCategory.congr_hom (Category.comp_id (M.map (𝟙 _))) _

section Classes

variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {b : ℤ} {n : ℕ}
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (y : Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf T F ℓ)
    (Charts.constantSheaf F ℓ ∅ b) n)

/-- The restriction of the inverse image of a cohomology class is the direct image of the inverse
image for the restriction of the map. -/
theorem extMap_comp_restriction :
    Ext.comp (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (extMap ℤ_[ℓ]
        (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b) n y)
          (Ext.mk₀ (E.restriction F _ _)) (add_zero n) =
      Ext.comp (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
        (Ext.mk₀ (E.restriction F _ (regularAut ℓ))) ((extMap ℤ_[ℓ] (inverseImage hE ℤ_[ℓ])
          (regularIso F hE ℓ) (constantIso F hE ℓ b) n y).mapExactFunctor (E.directImage F ℤ_[ℓ]))
            (zero_add n) := by
  refine extMap_comp_mk₀ ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (inverseImage hE ℤ_[ℓ])
    (E.restrictionMap (F := F) hφ hE ℤ_[ℓ]) ?_ ?_ y
  · exact E.restrictionMap_comp_locallyConstantIso hφ hE _ _ _
  · exact E.restrictionMap_comp_locallyConstantIso hφ hE _ _ _

variable {y} {φ' : Map S T} (hφ' : φ'.IsSmooth) (hE' : (φ'.comp E.inclusion).IsSmooth)

include hE hE' in
/-- **Maps that agree on a closed substack.** The inverse images of a cohomology class for two maps
have the same restriction to a closed substack if the restrictions of the maps are related. -/
theorem extMap_comp_eq (h : (φ.comp E.inclusion).Translation (φ'.comp E.inclusion))
    {Y : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} {s : Charts.constantSheaf F ℓ ∅ b ⟶ Y}
    (hs : IsOpenQuotient (Charts.openSubstack_of_hom F E.openPart) s) :
    (extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (regularIso F hφ ℓ) (constantIso F hφ ℓ b) n y).comp
        (Ext.mk₀ s) (add_zero n) =
      (extMap ℤ_[ℓ] (inverseImage hφ' ℤ_[ℓ]) (regularIso F hφ' ℓ) (constantIso F hφ' ℓ b) n y).comp
        (Ext.mk₀ s) (add_zero n) := by
  let r : Charts.constantSheaf F ℓ ∅ b ⟶ (E.directImage F _).obj (Charts.constantSheaf F ℓ ∅ b) :=
    E.restriction F _ _
  have hr : IsOpenQuotient (Charts.openSubstack_of_hom F E.openPart) r :=
    E.isOpenQuotient_restriction _ _
  obtain ⟨e, rfl⟩ := hr.exists_iso hs
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_third_deg_zero]
  refine congrArg (Ext.comp · (Ext.mk₀ e.hom) (add_zero n)) ?_
  refine (E.extMap_comp_restriction hφ hE y).trans (.trans ?_
    (E.extMap_comp_restriction hφ' hE' y).symm)
  rw [h.extMap_eq F hE hE']

end Classes

end WebsterWilliamson.QuotientStack.Equations
