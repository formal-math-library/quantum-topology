import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernTransfer
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LevelTorsion

/-!
# Inverse images of Chern classes

The inverse image for a smooth map of quotient stacks takes the Chern class of a character to that
of the composite of the character with the map.

## Main definitions and results

* `WebsterWilliamson.lineTensorIso`: the inverse image of the tensor product with a presheaf on
  algebras with a line bundle.
* `WebsterWilliamson.inverseImage_chernAction`: the inverse image of the Chern class.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson
open FurtherNotions.WebsterWilliamson StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S T : QuotientStack k} {χ : Character S} (ℓ : ℕ) [Fact ℓ.Prime] {φ : Map T S} (hφ : φ.IsSmooth)

theorem inverseImageTensorIso_groupSection (M : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) {p : (Chart T F)ᵒᵖ}
    (m : M.obj ((chartMap hφ).op.obj p)) (n : N.obj.obj ((chartMap hφ).op.obj p)) :
    ((inverseImageTensorIso hφ M).hom.app N).hom.app p
        (groupSection (M := (chartMap hφ).op ⋙ M) ((inverseImage hφ ℤ_[ℓ]).obj N) m n) =
      (groupSection N m n : (((groupTensor _ ℓ).obj M).obj N).obj.obj ((chartMap hφ).op.obj p)) :=
  pulledTensorIso_tensorSection (chartMap hφ) _ n

variable (χ) in
/-- The line bundles of the composite of a character with a map. -/
theorem lineCharts_map_chartMap {p q : Chart T F} (f : p ⟶ q) :
    (χ.lineCharts F).map ((chartMap hφ).map f) = ((χ.pullback φ).lineCharts F).map f :=
  LineChart.Hom.ext rfl rfl rfl

variable (χ) in
/-- The values of a presheaf at the line bundles of the composite of a character with a map. -/
def pullbackLineIso (M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ) :
    (chartMap hφ).op ⋙ (χ.lineCharts F).op ⋙ M ≅ ((χ.pullback φ).lineCharts F).op ⋙ M :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {p q} f ↦ (Category.comp_id _).trans
    ((congrArg (fun g : (χ.lineCharts F).obj ((chartMap hφ).obj q.unop) ⟶ (χ.lineCharts F).obj
      ((chartMap hφ).obj p.unop) ↦ M.map g.op) (lineCharts_map_chartMap χ @hφ f.unop)).trans
        (Category.id_comp _).symm)

variable (χ) in
/-- The inverse image of the tensor product with a presheaf on algebras with a line bundle. -/
def lineTensorIso (M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ) :
    (groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ M) ⋙ inverseImage hφ ℤ_[ℓ] ≅
      inverseImage hφ ℤ_[ℓ] ⋙
        (groupTensor (etaleTopology T F) ℓ).obj (((χ.pullback φ).lineCharts F).op ⋙ M) :=
  (inverseImageTensorIso @hφ ((χ.lineCharts F).op ⋙ M)).symm ≪≫
    Functor.isoWhiskerLeft _ ((groupTensor (etaleTopology T F) ℓ).mapIso (pullbackLineIso χ @hφ M))

theorem lineTensorIso_groupSection (M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) {p : (Chart T F)ᵒᵖ}
    (m : M.obj ((χ.lineCharts F).op.obj ((chartMap hφ).op.obj p)))
    (n : N.obj.obj ((chartMap hφ).op.obj p)) :
    ((lineTensorIso χ ℓ hφ M).inv.app N).hom.app p
        (groupSection (X := p) (M := ((χ.pullback φ).lineCharts F).op ⋙ M)
          ((inverseImage hφ ℤ_[ℓ]).obj N) m n) =
      (groupSection (X := (chartMap hφ).op.obj p) (M := (χ.lineCharts F).op ⋙ M) N m n :
        (((groupTensor _ ℓ).obj _).obj N).obj.obj ((chartMap hφ).op.obj p)) := by
  have h₁ := groupTensor_map_groupSection (X := p) (N := (inverseImage hφ ℤ_[ℓ]).obj N)
    (pullbackLineIso χ hφ M).inv m n
  have h₂ := inverseImageTensorIso_groupSection ℓ @hφ ((χ.lineCharts F).op ⋙ M) N m n
  exact (congrArg (((inverseImageTensorIso @hφ ((χ.lineCharts F).op ⋙ M)).hom.app N).hom.app p)
    h₁).trans h₂

/-- A map from the inverse image of a tensor product is determined by its values at the products of
two sections. -/
theorem inverseImage_groupTensor_hom_ext {M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ}
    {N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {Z : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
    {f g : (inverseImage hφ ℤ_[ℓ]).obj (((groupTensor (etaleTopology S F) ℓ).obj
      ((χ.lineCharts F).op ⋙ M)).obj N) ⟶ Z}
    (h : ∀ (p : (Chart T F)ᵒᵖ) (m : M.obj ((χ.lineCharts F).op.obj ((chartMap hφ).op.obj p)))
      (n : N.obj.obj ((chartMap hφ).op.obj p)),
      f.hom.app p (groupSection (X := (chartMap hφ).op.obj p) (M := (χ.lineCharts F).op ⋙ M) N m n :
        (((groupTensor _ ℓ).obj _).obj N).obj.obj ((chartMap hφ).op.obj p)) =
      g.hom.app p (groupSection (X := (chartMap hφ).op.obj p) (M := (χ.lineCharts F).op ⋙ M) N m n :
        (((groupTensor _ ℓ).obj _).obj N).obj.obj ((chartMap hφ).op.obj p))) : f = g := by
  refine (cancel_epi ((lineTensorIso χ ℓ @hφ M).inv.app N)).1 (groupTensor_hom_ext fun p m n ↦ ?_)
  have h₁ := lineTensorIso_groupSection ℓ @hφ (χ := χ) M N (p := p) m n
  exact (congrArg (f.hom.app p) h₁).trans ((h p m n).trans (congrArg (g.hom.app p) h₁.symm))

theorem lineTensorIso_hom_groupSection (M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) {p : (Chart T F)ᵒᵖ}
    (m : M.obj ((χ.lineCharts F).op.obj ((chartMap hφ).op.obj p)))
    (n : N.obj.obj ((chartMap hφ).op.obj p)) :
    ((lineTensorIso χ ℓ hφ M).hom.app N).hom.app p
      (groupSection (X := (chartMap hφ).op.obj p) (M := (χ.lineCharts F).op ⋙ M) N m n :
        (((groupTensor _ ℓ).obj _).obj N).obj.obj ((chartMap hφ).op.obj p)) =
      groupSection (X := p) (M := ((χ.pullback φ).lineCharts F).op ⋙ M)
        ((inverseImage hφ ℤ_[ℓ]).obj N) m n := by
  have h₁ := lineTensorIso_groupSection ℓ @hφ (χ := χ) M N (p := p) m n
  exact (congrArg (((lineTensorIso χ ℓ hφ M).hom.app N).hom.app p) h₁.symm).trans
    congr(($((lineTensorIso χ ℓ hφ M).inv_hom_id_app N)).hom.app p _)

theorem map_comp_lineTensorIso {M M' : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} (f : M ⟶ M')
    (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    (inverseImage hφ ℤ_[ℓ]).map (((groupTensor (etaleTopology S F) ℓ).map
        (Functor.whiskerLeft (χ.lineCharts F).op f)).app N) ≫
      (lineTensorIso χ ℓ hφ M').hom.app N = (lineTensorIso χ ℓ hφ M).hom.app N ≫
        ((groupTensor (etaleTopology T F) ℓ).map (Functor.whiskerLeft
          ((χ.pullback φ).lineCharts F).op f)).app ((inverseImage hφ ℤ_[ℓ]).obj N) := by
  refine inverseImage_groupTensor_hom_ext ℓ @hφ fun p m n ↦ ?_
  have h₁ := groupTensor_map_groupSection (N := N) (X := (chartMap hφ).op.obj p)
    (Functor.whiskerLeft (χ.lineCharts F).op f) m n
  have h₂ := lineTensorIso_hom_groupSection ℓ @hφ (χ := χ) M' N (p := p) (f.app _ m) n
  have h₃ := lineTensorIso_hom_groupSection ℓ @hφ (χ := χ) M N (p := p) m n
  have h₄ := groupTensor_map_groupSection (N := (inverseImage hφ ℤ_[ℓ]).obj N) (X := p)
    (Functor.whiskerLeft ((χ.pullback φ).lineCharts F).op f) m n
  exact (congrArg (((lineTensorIso χ ℓ hφ M').hom.app N).hom.app p) h₁).trans (h₂.trans
    (h₄.symm.trans (congrArg ((((groupTensor (etaleTopology T F) ℓ).map (Functor.whiskerLeft
      ((χ.pullback φ).lineCharts F).op f)).app ((inverseImage hφ ℤ_[ℓ]).obj N)).hom.app p)
      h₃.symm)))

theorem inverseImage_map_const (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    (inverseImage hφ ℤ_[ℓ]).map
        ((exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose.hom.app N) =
      (lineTensorIso χ ℓ hφ ((Functor.const _).obj (.of ℤ ℤ))).hom.app N ≫
        (exists_groupTensor_const_iso (etaleTopology T F) ℓ).choose.hom.app
          ((inverseImage hφ ℤ_[ℓ]).obj N) := by
  refine inverseImage_groupTensor_hom_ext (χ := χ) (M := (Functor.const _).obj (.of ℤ ℤ)) ℓ @hφ
    fun p m n ↦ ?_
  have h₁ := (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose_spec N
    ((chartMap hφ).op.obj p) m n
  have h₂ := (exists_groupTensor_const_iso (etaleTopology T F) ℓ).choose_spec
    ((inverseImage hφ ℤ_[ℓ]).obj N) p m n
  have h₃ := lineTensorIso_hom_groupSection ℓ @hφ (χ := χ) ((Functor.const _).obj (.of ℤ ℤ)) N
    (p := p) m n
  exact h₁.trans (h₂.symm.trans (congrArg (((exists_groupTensor_const_iso
    (etaleTopology T F) ℓ).choose.hom.app ((inverseImage hφ ℤ_[ℓ]).obj N)).hom.app p) h₃.symm))

variable [NeZero (ℓ : k)]

theorem inverseImage_map_tateTwist (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    (inverseImage hφ ℤ_[ℓ]).map ((exists_tateTwist_hom F χ ℓ).choose.app N) ≫
        (unitTwistPullIso F ℓ hφ _).hom.app N =
      (lineTensorIso χ ℓ hφ (tateTwist k F ℓ)).hom.app N ≫
        (exists_tateTwist_hom F (χ.pullback φ) ℓ).choose.app ((inverseImage hφ ℤ_[ℓ]).obj N) := by
  refine inverseImage_groupTensor_hom_ext (χ := χ) (M := tateTwist k F ℓ) ℓ @hφ
    fun p (m : ℤ_[ℓ]) n ↦ ?_
  have h₁ := (exists_tateTwist_hom F χ ℓ).choose_spec N ((chartMap hφ).op.obj p) m n
  have h₂ := (exists_tateTwist_hom F (χ.pullback φ) ℓ).choose_spec
    ((inverseImage hφ ℤ_[ℓ]).obj N) p m n
  have h₃ := lineTensorIso_hom_groupSection ℓ @hφ (χ := χ) (tateTwist k F ℓ) N (p := p) m n
  exact h₁.trans (h₂.symm.trans (congrArg (((exists_tateTwist_hom F (χ.pullback φ) ℓ).choose.app
    ((inverseImage hφ ℤ_[ℓ]).obj N)).hom.app p) h₃.symm))

variable [IsAlgClosed F] (J : UnitsResolution.{0, 0} k)

/-- The inverse image of the Chern class. -/
theorem inverseImage_chernAction {χ' : Character T} (hχ : χ.pullback φ = χ')
    {N : Plus (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))} (hN : IsLevelTorsion ℓ N) :
    (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map (χ.chernAction ℓ J hN) ≫
      (tateShiftPullIso F ℓ hφ).hom.app N = χ'.chernAction ℓ J (hN.inverseImage hφ) := by
  subst hχ
  exact map_chernAction ℓ J (lineTensorIso χ ℓ @hφ) (map_comp_lineTensorIso ℓ @hφ)
    (inverseImage_map_const ℓ @hφ) (unitTwistPullIso F ℓ @hφ _)
    (inverseImage_map_tateTwist ℓ @hφ) hN (hN.inverseImage @hφ) rfl

end WebsterWilliamson
