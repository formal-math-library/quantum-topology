import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernAction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernValues
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LevelTorsion
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SingleConnecting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExistence
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf

/-!
# Chern classes on constant sheaves

On constant sheaves the Chern class as a natural map is the product with the Chern class in the
cohomology.

## Main results

* `WebsterWilliamson.exists_chernClasses_chernAction`
-/

open CategoryTheory DerivedCategory FurtherNotions.WebsterWilliamson StatementNotions.EtaleCohomology

universe w

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

section Constant

variable {Z : Set (SemiInvariant S)} {b : ℤ}

theorem pow_level_smul_constantSheaf {p : (Chart S F)ᵒᵖ} (s : (constantSheaf F ℓ Z b).obj.obj p) :
    (ℓ : ℤ_[ℓ]) ^ p.unop.level • s = 0 :=
  LocallyConstant.ext fun P ↦
    (Nat.cast_pow (α := ℤ_[ℓ]) ℓ _ ▸ Nat.cast_smul_eq_nsmul ℤ_[ℓ] _ _).trans
      (ConcreteCategory.congr_hom (Adic.smul_id_ringModIdeals (R := ℤ_[ℓ]) ℓ p.unop.level) (s.1 P))

variable (F S ℓ Z b) in
theorem isLevelTorsion_constantSheaf :
    IsLevelTorsion ℓ ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ Z b)) :=
  isLevelTorsion_singleFunctor fun _ ↦ pow_level_smul_constantSheaf

variable (F S ℓ b) in
theorem isLevelTorsion_constantTwist :
    IsLevelTorsion ℓ (FurtherNotions.WebsterWilliamson.constantTwist F ℓ S b) :=
  (isLevelTorsion_constantSheaf F S ℓ ∅ b).shift _

end Constant

variable [IsAlgClosed F] (χ : Character S) (J : UnitsResolution.{0, 0} k) {b b' : ℤ}

section Sequence

variable (h : b + 1 = b')

variable {χ J h} in
theorem comp_chernExtension_q {v : ((groupTensor (etaleTopology S F) ℓ).obj
      ((χ.lineCharts F).op ⋙ lineRoots F ℓ J)).obj (constantSheaf F ℓ ∅ b) ⟶
        (χ.chernExtension F J ℓ h).B}
    (hv : ∀ p (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)) n,
      (v ≫ (χ.chernExtension F J ℓ h).q).hom.app p
          (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x n) =
        ((id ((rootDegree F ℓ J).app _ x) : ℤ) : ℤ_[ℓ]) • n) :
    v ≫ (χ.chernExtension F J ℓ h).q =
      (chernSequence F χ ℓ J).β.app (constantSheaf F ℓ ∅ b) ≫
        (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose.hom.app _ := by
  let e := (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose
  refine groupTensor_hom_ext fun p x n ↦ (hv p x n).trans (Eq.symm ?_)
  refine (congrArg ((e.hom.app _).hom.app p) (groupTensor_map_groupSection _ x n)).trans ?_
  exact (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose_spec _ p _ n

variable {χ J h} in
theorem constantRootsι_comp {u : ((groupTensor (etaleTopology S F) ℓ).obj
      ((χ.lineCharts F).op ⋙ constantRoots F ℓ J)).obj (constantSheaf F ℓ ∅ b) ⟶
        (χ.chernExtension F J ℓ h).A}
    (hu : ∀ p (r : ℤ_[ℓ]) (n : (constantSheaf F ℓ ∅ b : Sheaf (etaleTopology S F) _).obj.obj p),
      u.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ constantRoots F ℓ J) _
        ((constantRootsι F ℓ J).app _ r) n) = -(χ.chernExtension F J ℓ h).i.hom.app p
          ((constantTwist F ∅ h).hom.hom.app p (r • n))) :
    (chernSequence F χ ℓ J).α'.app (constantSheaf F ℓ ∅ b) ≫ u =
      ((-(exists_tateTwist_hom F χ ℓ).choose).app _ ≫ (constantTwist F ∅ h).hom) ≫
        (χ.chernExtension F J ℓ h).i := by
  refine groupTensor_hom_ext fun p r n ↦
    (congrArg (u.hom.app p) (groupTensor_map_groupSection _ r n)).trans ((hu p r n).trans ?_)
  have key {A B C D : WeilSheaf S F ℤ_[ℓ]} (f : A ⟶ B) (g : B ⟶ C) (g' : C ⟶ D) {p}
      (x : A.obj.obj p) (y : B.obj.obj p) (h : f.hom.app p x = y) :
      -g'.hom.app p (g.hom.app p y) = (((-f) ≫ g) ≫ g').hom.app p x := by
    subst h
    exact ((congrArg (g'.hom.app p) (map_neg (g.hom.app p).hom (f.hom.app p x))).trans
      (map_neg (g'.hom.app p).hom _)).symm
  exact key _ _ _ _ _ ((exists_tateTwist_hom F χ ℓ).choose_spec _ p r n)

/-- On constant sheaves the Chern class is the class of the Kummer sequence. -/
theorem chernAction_constantTwist [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] :
    χ.chernAction ℓ J (isLevelTorsion_constantTwist F S ℓ b) ≫ (tateShiftConstantIso F S ℓ h).hom =
      twistExt (χ.chernExtension F J ℓ h).extClass (by lia) := by
  obtain ⟨v₀, v, u, h₁, h₂, h₃, h₄⟩ := exists_chernExtension_maps (F := F) χ ℓ J h
  let T := groupTensor (etaleTopology S F) ℓ
  have i₁ : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b))) :=
    isIso_torsionRoots J χ (isLevelTorsion_constantSheaf F S ℓ ∅ b)
  have i₂ : IsIso ((NatTrans.mapDerivedPlus (chernSequence F χ ℓ J).γ).app
      (((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ ∅ b))⟦2 * b⟧)) :=
    isIso_torsionRoots J χ (isLevelTorsion_constantTwist F S ℓ b)
  have key {M M' M'' : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} (f : M ⟶ M') (g : M' ⟶ M'') :
      (T.map (Functor.whiskerLeft (χ.lineCharts F).op (f ≫ g))).app (constantSheaf F ℓ ∅ b) =
        (T.map (Functor.whiskerLeft (χ.lineCharts F).op f)).app _ ≫
          (T.map (Functor.whiskerLeft (χ.lineCharts F).op g)).app _ := by
    rw [Functor.whiskerLeft_comp, Functor.map_comp]
    rfl
  exact doubleConnecting_comp_shiftIso (chernSequence F χ ℓ J)
    (exists_groupTensor_const_iso (etaleTopology S F) ℓ).choose
    (-(exists_tateTwist_hom F χ ℓ).choose) (constantTwist F ∅ h) (χ.chernExtension F J ℓ h)
    (by lia) h₁ (comp_chernExtension_q h₂) (constantRootsι_comp h₄)
    (h₃.trans ((congrArg (· ≫ v₀) (key _ _)).trans (Category.assoc _ _ _)))

end Sequence

variable (ℓ) in
/-- On constant sheaves the natural maps are the products with Chern classes. -/
theorem exists_chernClasses_chernAction
    [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] :
    ∃ c : ChernClasses.{w} k F ℓ,
      ∀ {S : QuotientStack k} (χ : Character S) {b b' : ℤ} (h : b + 1 = b'),
        χ.chernAction ℓ J (isLevelTorsion_constantTwist F S ℓ b) ≫
          (tateShiftConstantIso F S ℓ h).hom = chernMap c χ h := by
  obtain ⟨c, hc⟩ := exists_chernClasses.{w} F ℓ J
  refine ⟨c, fun χ _ _ h ↦ (chernAction_constantTwist χ J h).trans ?_⟩
  rw [chernMap, hc]

end WebsterWilliamson
