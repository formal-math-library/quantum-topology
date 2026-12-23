import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernTransfer
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LevelTorsion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateShift
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TensorFunctors

/-!
# Chern classes and tensor products

The tensor product with a flat presheaf takes the Chern class on a torsion complex to the Chern
class on the tensor product.

## Main definitions

* `WebsterWilliamson.groupTensorComm J M Q`: the tensor products with two presheaves commute.
* `WebsterWilliamson.tateShiftTensorIso ℓ Q`: the tensor product with a Tate twist.

## Main results

* `WebsterWilliamson.sheafTensor_chernAction`
-/

open CategoryTheory Limits Opposite DerivedCategory
open StatementNotions.EtaleCohomology FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Exchange

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C} {ℓ : ℕ}
  [Fact ℓ.Prime] {M M' : Cᵒᵖ ⥤ ModuleCat.{0} ℤ} {Q : Cᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]}
  {N N₁ N₂ : Sheaf J (ModuleCat.{0} ℤ_[ℓ])}

/-- A map from a tensor product is determined by its values at the products of three sections. -/
theorem sheafTensor_groupTensor_hom_ext
    {f g : ((sheafTensor J ℤ_[ℓ]).obj Q).obj (((groupTensor J ℓ).obj M).obj N) ⟶ N₁}
    (h : ∀ X (m : M.obj X) (q : Q.obj X) (n : N.obj.obj X),
      f.hom.app X (tensorSection (((groupTensor J ℓ).obj M).obj N) q (groupSection N m n)) =
        g.hom.app X (tensorSection (((groupTensor J ℓ).obj M).obj N) q (groupSection N m n))) :
    f = g := by
  refine sheafTensor_hom_ext₂ (P := M ⋙ ModuleCat.extendScalars _) fun X p q n ↦ ?_
  have key {A : ModuleCat.{0} ℤ} {P B B' D : ModuleCat.{0} ℤ_[ℓ]} (i : A → P)
      (hi : ∀ φ ψ : P ⟶ B', (∀ a, φ (i a) = ψ (i a)) → φ = ψ) (t : P →ₗ[ℤ_[ℓ]] D)
      (s : D →ₗ[ℤ_[ℓ]] B) (f g : B ⟶ B') (h : ∀ a, f (s (t (i a))) = g (s (t (i a)))) (p : P) :
      f (s (t p)) = g (s (t p)) :=
    ConcreteCategory.congr_hom
      (hi (ModuleCat.ofHom (s ∘ₗ t) ≫ f) (ModuleCat.ofHom (s ∘ₗ t) ≫ g) h) p
  exact key (A := M.obj X) _ (fun _ _ ↦ ModuleCat.ExtendScalars.hom_ext)
    (LinearMap.flip (tensorSection (P := M ⋙ ModuleCat.extendScalars _) N) n)
    (tensorSection (((groupTensor J ℓ).obj M).obj N) q) (f.hom.app X) (g.hom.app X) (h X · q n) p

variable (J M Q) in
/-- The tensor products with a presheaf of groups and with one of `ℓ`-adic modules commute. -/
def groupTensorComm : (groupTensor J ℓ).obj M ⋙ (sheafTensor J ℤ_[ℓ]).obj Q ≅
    (sheafTensor J ℤ_[ℓ]).obj Q ⋙ (groupTensor J ℓ).obj M :=
  sheafTensorComm J (M ⋙ ModuleCat.extendScalars _) Q

theorem groupTensorComm_groupSection {X : Cᵒᵖ} (m : M.obj X) (q : Q.obj X) (n : N.obj.obj X) :
    ((groupTensorComm J M Q).hom.app N).hom.app X
        (tensorSection (((groupTensor J ℓ).obj M).obj N) q (groupSection N m n)) =
      groupSection (((sheafTensor J ℤ_[ℓ]).obj Q).obj N) m (tensorSection N q n) :=
  sheafTensorComm_tensorSection _ q n

/-- Two maps from tensor products that have the same values at the products of sections. -/
theorem sheafTensor_map_comp_eq {t : ((groupTensor J ℓ).obj M).obj N ⟶ N₁}
    {u : ((sheafTensor J ℤ_[ℓ]).obj Q).obj N₁ ⟶ N₂}
    {t' : ((groupTensor J ℓ).obj M).obj (((sheafTensor J ℤ_[ℓ]).obj Q).obj N) ⟶ N₂}
    (h : ∀ X (m : M.obj X) (q : Q.obj X) (n : N.obj.obj X),
      u.hom.app X (tensorSection N₁ q (t.hom.app X (groupSection N m n))) =
        t'.hom.app X (groupSection _ m (tensorSection N q n))) :
    ((sheafTensor J ℤ_[ℓ]).obj Q).map t ≫ u = (groupTensorComm J M Q).hom.app N ≫ t' := by
  have comp {A B D : Sheaf J (ModuleCat.{0} ℤ_[ℓ])} (a : A ⟶ B) (b : B ⟶ D) {X} (x : A.obj.obj X) :
      (a ≫ b).hom.app X x = b.hom.app X (a.hom.app X x) := rfl
  refine sheafTensor_groupTensor_hom_ext fun X m q n ↦ ?_
  refine (comp _ _ _).trans (.trans ?_ (comp _ _ _).symm)
  exact (congrArg (u.hom.app X) (sheafTensor_obj_map_tensorSection t q _)).trans
    ((h X m q n).trans (congrArg (t'.hom.app X) (groupTensorComm_groupSection m q n)).symm)

/-- The exchange of two tensor products is natural in the presheaf of groups. -/
theorem groupTensorComm_naturality (f : M ⟶ M') :
    ((sheafTensor J ℤ_[ℓ]).obj Q).map (((groupTensor J ℓ).map f).app N) ≫
        (groupTensorComm J M' Q).hom.app N =
      (groupTensorComm J M Q).hom.app N ≫
        ((groupTensor J ℓ).map f).app (((sheafTensor J ℤ_[ℓ]).obj Q).obj N) :=
  sheafTensor_map_comp_eq fun X m q n ↦ by
    rw [groupTensor_map_groupSection, groupTensor_map_groupSection, groupTensorComm_groupSection]

variable (N Q) in
theorem sheafTensor_map_const_iso :
    ((sheafTensor J ℤ_[ℓ]).obj Q).map ((exists_groupTensor_const_iso J ℓ).choose.hom.app N) =
      (groupTensorComm J ((Functor.const _).obj (.of ℤ ℤ)) Q).hom.app N ≫
        (exists_groupTensor_const_iso J ℓ).choose.hom.app
          (((sheafTensor J ℤ_[ℓ]).obj Q).obj N) := by
  have h := (exists_groupTensor_const_iso J ℓ).choose_spec
  refine (Category.comp_id _).symm.trans (sheafTensor_map_comp_eq (N₂ :=
    ((sheafTensor J ℤ_[ℓ]).obj Q).obj N) (u := 𝟙 _) fun X m q n ↦ ?_)
  exact (congrArg (tensorSection N q) (h N X m n)).trans
    ((map_smul (tensorSection N q) _ n).trans (h _ X m (tensorSection N q n)).symm)

end Exchange

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} {χ : Character S} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {Q : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ_[ℓ]}

theorem sheafTensor_map_tateTwist (N : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    ((sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).map
        ((exists_tateTwist_hom F χ ℓ).choose.app N) ≫
        (tensorTwistIso Q (twistUnit k ℓ 1)).hom.app N =
      (groupTensorComm (etaleTopology S F) ((χ.lineCharts F).op ⋙ tateTwist k F ℓ) Q).hom.app N ≫
        (exists_tateTwist_hom F χ ℓ).choose.app
          (((sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).obj N) := by
  have h := (exists_tateTwist_hom F χ ℓ).choose_spec
  refine sheafTensor_map_comp_eq fun X (m : ℤ_[ℓ]) q n ↦ ?_
  have h₁ := congrArg (tensorSection ((unitTwist S F (twistUnit k ℓ 1)).obj N) q) (h N X m n)
  refine (congrArg ((tensorTwistMap Q N (twistUnit k ℓ 1)).hom.app X) h₁).trans ?_
  exact (tensorTwistMap_tensorSection (N := N) _ q (m • n)).trans
    ((map_smul (tensorSection N q) m n).trans (h _ X m (tensorSection N q n)).symm)

variable [∀ X, Module.Flat ℤ_[ℓ] (Q.obj X)]

variable (ℓ Q) in
/-- The tensor product with a Tate twist with a shift by two. -/
def tateShiftTensorIso :
    tateShift F S ℓ ⋙ ((sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).mapDerivedPlus ≅
      ((sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).mapDerivedPlus ⋙ tateShift F S ℓ :=
  doubleShiftIso (tensorTwistIso Q (twistUnit k ℓ 1))

variable [IsAlgClosed F] (J : UnitsResolution.{0, 0} k)

/-- The tensor product with a presheaf respects the Chern class. -/
theorem sheafTensor_chernAction {N : WeilComplex S F ℓ} (hN : IsLevelTorsion ℓ N) :
    ((sheafTensor (etaleTopology S F) ℤ_[ℓ]).obj Q).mapDerivedPlus.map (χ.chernAction ℓ J hN) ≫
      (tateShiftTensorIso ℓ Q).hom.app N = χ.chernAction ℓ J (hN.sheafTensor Q) :=
  map_chernAction ℓ J (fun M ↦ groupTensorComm _ ((χ.lineCharts F).op ⋙ M) Q)
    (fun _ _ ↦ groupTensorComm_naturality _) (sheafTensor_map_const_iso Q) (tensorTwistIso Q _)
    sheafTensor_map_tateTwist hN (hN.sheafTensor Q) rfl

end WebsterWilliamson
