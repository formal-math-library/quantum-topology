import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.LevelRoots
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateTensor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.RegularTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExtension

/-!
# The Chern class of a line bundle and systems of roots

The tensor products of a constant sheaf with the presheaves of systems of roots of homogeneous units
map to the sequence of four terms with the Chern class of a line bundle.

## Main results

* `WebsterWilliamson.exists_chernExtension_maps`
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) (ℓ : ℕ) [Fact ℓ.Prime] (J : UnitsResolution.{0, 0} k)
  {b b' : ℤ}

section Maps

variable {ℓ} {M M' : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} {N N' : WeilSheaf S F ℤ_[ℓ]}

theorem groupTensor_map_comp_apply (f : M ⟶ M')
    (g : ((groupTensor (etaleTopology S F) ℓ).obj M').obj N ⟶ N') {p : (Chart S F)ᵒᵖ} (x : M.obj p)
    (n : N.obj.obj p) : (((groupTensor (etaleTopology S F) ℓ).map f).app N ≫ g).hom.app p
      (groupSection N x n) = g.hom.app p (groupSection N (f.app p x) n) :=
  congrArg (g.hom.app p) (groupTensor_map_groupSection f x n)

variable {J} [NeZero (ℓ : k)] {u : ℤ_[ℓ]ˣ}
  {v : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ lineRoots F ℓ J)).obj
    (constantSheaf F ℓ ∅ b) ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1)}
  (hv : ∀ p (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)),
    v.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x
      (constantOne F ℓ b p)) = kummerCocycle J ℓ p.unop.level _
        ⟨levelRoot χ J _ p x, mem_rootGroup.2 ⟨_, (pow_smul_lineRoot χ J p x).symm⟩⟩)

include hv in
/-- The class of the boundary of a root of a homogeneous unit is given by the degree. -/
theorem comp_kummerProjection (hu : twistUnit k ℓ b = u)
    {t : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ lineRoots F ℓ J)).obj
      (constantSheaf F ℓ ∅ b) ⟶ constantSheaf F ℓ ∅ b}
    (ht : ∀ p (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)),
      t.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x
        (constantOne F ℓ b p)) = (x.1.2.2 : ℤ_[ℓ]) • constantOne F ℓ b p) :
    v ≫ χ.kummerProjection F u J = t ≫ χ.kummerHom J ℓ hu := by
  have h (p : (Chart S F)ᵒᵖ) : (χ.kummerHom J ℓ hu).hom.app p (constantOne F ℓ b p) =
      χ.kummerClass u p.unop (χ.coordinateRoot ℓ J p.unop) :=
    (χ.kummerHom_const J ℓ hu p.unop (Submodule.Quotient.mk 1)).trans (one_smul ℤ_[ℓ] _)
  refine constantTensor_hom_ext fun p x ↦ ?_
  refine (congrArg ((χ.kummerProjection F _ J).hom.app p) (hv p x)).trans
    ((χ.kummerClass_eq_zsmul _ (pow_smul_lineRoot χ J p x)).trans
      ((Int.cast_smul_eq_zsmul ℤ_[ℓ] _ _).symm.trans ((congrArg _ (h p).symm).trans ?_)))
  exact (map_smul ((χ.kummerHom J ℓ hu).hom.app p).hom _ _).symm.trans
    (congrArg ((χ.kummerHom J ℓ hu).hom.app p) (ht p x)).symm

variable {w : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙
    rootPresheaf ℓ (0 : fieldRoots k F ℓ ⟶ resolution F J))).obj (constantSheaf F ℓ ∅ b) ⟶
      (adjointSections ℤ_[ℓ] χ.adjunction).obj
        (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u)}
  (hw : ∀ p (x : (rootPresheaf ℓ (0 : fieldRoots k F ℓ ⟶ resolution F J)).obj
      ((χ.lineCharts F).op.obj p)),
    w.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ 0) _ x
      (constantOne F ℓ b p)) = PowerTorsion.mk (levelRoot χ J 0 p x)
        ((pow_smul_levelRoot χ J 0 p x).trans (map_zero _)))

include hv hw in
/-- The boundary of a root does not change if it is divided by a constant. -/
theorem rootDifference_comp_kummerDifferential :
    ((groupTensor _ ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op (rootDifference F ℓ J))).app _ ≫
      w ≫ χ.kummerDifferential F u J =
        ((groupTensor _ ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
          (constantRootsπ F ℓ J ≫ torsionRootsι F ℓ J))).app _ ≫
            ((groupTensor _ ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
              (unitRootsι F ℓ J))).app _ ≫ v := by
  refine constantTensor_hom_ext fun p x ↦ (groupTensor_map_comp_apply _ _ _ _).trans
    ((congrArg ((χ.kummerDifferential F u J).hom.app p) (hw p _)).trans
      (Eq.trans ?_ ((groupTensor_map_comp_apply _ _ _ _).trans
        ((groupTensor_map_comp_apply _ _ _ _).trans (hv p _))).symm))
  refine Subtype.ext (PowerTorsion.ext ((PowerTorsion.val_map_rfl (J.d 0 _) _).trans ?_))
  refine (congrArg (J.d 0 _) (levelRoot_rootDifference χ J p x)).trans
    ((map_sub (J.d 0 _) _ _).trans ?_)
  exact (congrArg (_ - ·) ((J.d_eq_zero_iff _).2 ⟨_, rfl⟩)).trans (sub_zero _)

variable [IsAlgClosed F]

include hw in
/-- The inverse of a root of unity in the field, as the quotient of the system of ones by a system
of roots in the field. -/
theorem rootDifference_constantRootsι (p : (Chart S F)ᵒᵖ) (r : ℤ_[ℓ]) :
    w.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ 0) _
      ((rootDifference F ℓ J).app _ ((constantRootsι F ℓ J).app _ r)) (constantOne F ℓ b p)) =
        -(r • (rootCocycles ℓ p.unop.level J _ (.map le_rfl (Units.map
          (algebraMap F ((χ.chart p.unop).locusRing ∅)).toMonoidHom).toAdditive
            (rootOfUnity k F ℓ p.unop.level))).1) := by
  refine (hw p _).trans (PowerTorsion.ext ?_)
  have h₀ : levelRoot χ J _ p ((constantRootsι F ℓ J).app _ r) = 0 := map_zero (J.map 0 _)
  refine (levelRoot_rootDifference χ J p _).trans ?_
  rw [h₀, zero_sub]
  refine congrArg Neg.neg ?_
  let ε : PowerTorsion ℓ p.unop.level (Additive ((χ.chart p.unop).locusRing ∅)ˣ) →ₗ[ℤ_[ℓ]] _ :=
    PowerTorsion.map le_rfl (J.ε ((χ.chart p.unop).locusRing ∅))
  let c : PowerTorsion ℓ p.unop.level (Additive Fˣ) →ₗ[ℤ_[ℓ]] _ := PowerTorsion.map le_rfl
    (Units.map (algebraMap F ((χ.chart p.unop).locusRing ∅)).toMonoidHom).toAdditive
  refine Eq.trans ?_ (congrArg PowerTorsion.val (map_smul (ε ∘ₗ c) r _))
  exact ((PowerTorsion.val_map_rfl _ _).trans
    (congrArg (J.ε _) (PowerTorsion.val_map_rfl _ _))).symm

end Maps

variable [NeZero (ℓ : k)] [IsAlgClosed F]

section Constants

variable {ℓ}

omit [Fintype k] [Algebra.IsAlgebraic k F] in
theorem rootFunction_rootOfUnity (q : Chart S F) (Z : Set (SemiInvariant S)) :
    rootFunction ℓ Z q (.map le_rfl
      (Units.map (algebraMap F (q.locusRing Z)).toMonoidHom).toAdditive
        (rootOfUnity k F ℓ q.level)) = .const _ (Submodule.Quotient.mk 1) :=
  LocallyConstant.ext fun P ↦ (rootIndex_eq_mk_iff P _ 1).2 (by
    rw [PowerTorsion.val_map_rfl, one_smul]
    rfl)

/-- The constant function `1` as a root of unity. -/
theorem constantRoots_constantOne (p : (Chart S F)ᵒᵖ) :
    (χ.constantRoots J ℓ b).hom.app p (constantOne F ℓ b p) = rootCocycles ℓ p.unop.level J _
      (.map le_rfl (Units.map (algebraMap F ((χ.chart p.unop).locusRing ∅)).toMonoidHom).toAdditive
        (rootOfUnity k F ℓ p.unop.level)) := by
  have h₁ : χ.constantRoots J ℓ b ≫ (adjointSections ℤ_[ℓ] χ.adjunction).map
      (cocycleFunction F ℓ ∅ J b) = (adjointSectionsAdjunction ℤ_[ℓ] χ.adjunction).homEquiv _ _
        (constantIso F χ.isSmooth_projection ℓ b).hom := by
    rw [Character.constantRoots, ← Adjunction.homEquiv_naturality_right, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  have h₂ : Function.Injective ((cocycleFunction F ℓ ∅ J b).hom.app (op (χ.chart p.unop))) :=
    injective_rootFunction.comp (rootCocycles ℓ p.unop.level J _).symm.injective
  have h₃ : (χ.adjunction.counit.app p.unop).power = 0 :=
    (congrArg Chart.Hom.power (χ.counit_adjunction p.unop)).trans χ.power_chartProjection
  refine h₂ ((congr(($h₁).hom.app p (constantOne F ℓ b p))).trans ?_)
  refine Eq.trans ?_ ((rootFunction_rootOfUnity (χ.chart p.unop) ∅).symm.trans
    (congrArg (rootFunction ℓ ∅ (χ.chart p.unop)) (LinearEquiv.symm_apply_apply _ _).symm))
  rw [Adjunction.homEquiv_unit]
  refine LocallyConstant.ext fun P ↦
    (valueMap_scalarAut_mk (χ.adjunction.counit.app p.unop) (twistUnit k ℓ b) 1).trans ?_
  rw [h₃, zpow_zero, Units.val_one, one_smul]
  rfl

variable {J} (h : b + 1 = b')

theorem rootDifference_eq_neg
    {w : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙
      rootPresheaf ℓ (0 : fieldRoots k F ℓ ⟶ resolution F J))).obj (constantSheaf F ℓ ∅ b) ⟶
        (χ.chernExtension F J ℓ h).A}
    (hw : ∀ p (r : ℤ_[ℓ]), w.hom.app p (groupSection
      (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ 0) _
        ((rootDifference F ℓ J).app _ ((constantRootsι F ℓ J).app _ r)) (constantOne F ℓ b p)) =
          -(χ.chernExtension F J ℓ h).i.hom.app p (r • constantOne F ℓ b' p))
    (p : (Chart S F)ᵒᵖ) (r : ℤ_[ℓ])
    (n : (constantSheaf F ℓ ∅ b : Sheaf (etaleTopology S F) _).obj.obj p) :
    w.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ 0) _
      ((rootDifference F ℓ J).app _ ((constantRootsι F ℓ J).app _ r)) n) =
        -(χ.chernExtension F J ℓ h).i.hom.app p ((constantTwist F ∅ h).hom.hom.app p (r • n)) := by
  obtain ⟨s, hs⟩ := exists_tateTwist_hom F χ ℓ
  have e (p : (Chart S F)ᵒᵖ) (r : ℤ_[ℓ])
      (n : (constantSheaf F ℓ ∅ b : Sheaf (etaleTopology S F) _).obj.obj p) :=
    congrArg (fun z ↦ -(χ.chernExtension F J ℓ h).i.hom.app p
      ((constantTwist F ∅ h).hom.hom.app p z)) (hs _ p r n)
  have key : ((groupTensor (etaleTopology S F) ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op
      (constantRootsι F ℓ J ≫ rootDifference F ℓ J))).app _ ≫ w =
        -(s.app _ ≫ (constantTwist F ∅ h).hom ≫ (χ.chernExtension F J ℓ h).i) :=
    constantTensor_hom_ext fun p (r : ℤ_[ℓ]) ↦ (groupTensor_map_comp_apply _ _ _ _).trans
      ((hw p r).trans (e p r _).symm)
  have h₁ := groupTensor_map_comp_apply (Functor.whiskerLeft (χ.lineCharts F).op
    (constantRootsι F ℓ J ≫ rootDifference F ℓ J)) w (p := p) r n
  have h₂ := congr(($key).hom.app p
    (groupSection (M := (χ.lineCharts F).op ⋙ tateTwist k F ℓ) _ r n))
  exact h₁.symm.trans (h₂.trans (e p r n))

end Constants

/-- The systems of roots of homogeneous units map to the exact sequence with the Chern class. -/
theorem exists_chernExtension_maps (h : b + 1 = b') :
    ∃ (v₀ : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ unitRoots F ℓ J)).obj
        (constantSheaf F ℓ ∅ b) ⟶ (χ.chernExtension F J ℓ h).Q)
      (v : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ lineRoots F ℓ J)).obj
        (constantSheaf F ℓ ∅ b) ⟶ (χ.chernExtension F J ℓ h).B)
      (w : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ constantRoots F ℓ J)).obj
        (constantSheaf F ℓ ∅ b) ⟶ (χ.chernExtension F J ℓ h).A),
      ((groupTensor _ ℓ).map (Functor.whiskerLeft (χ.lineCharts F).op (unitRootsι F ℓ J))).app _ ≫
        v = v₀ ≫ (χ.chernExtension F J ℓ h).j ∧
      (∀ p (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)) n,
        (v ≫ (χ.chernExtension F J ℓ h).q).hom.app p
            (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x n) =
          ((id ((rootDegree F ℓ J).app _ x) : ℤ) : ℤ_[ℓ]) • n) ∧
      w ≫ (χ.chernExtension F J ℓ h).p = ((groupTensor _ ℓ).map
        (Functor.whiskerLeft (χ.lineCharts F).op (constantRootsπ F ℓ J ≫ torsionRootsι F ℓ J))).app
          _ ≫ v₀ ∧
      ∀ p (r : ℤ_[ℓ]) (n : (constantSheaf F ℓ ∅ b : Sheaf (etaleTopology S F) _).obj.obj p),
        w.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ constantRoots F ℓ J) _
          ((constantRootsι F ℓ J).app _ r) n) =
            -(χ.chernExtension F J ℓ h).i.hom.app p
              ((constantTwist F ∅ h).hom.hom.app p (r • n)) := by
  have hu : twistUnit k ℓ b = (isUnit_natCard k ℓ).unit ^ (1 - b') :=
    congrArg ((isUnit_natCard k ℓ).unit ^ ·) (by lia : -b = 1 - b')
  let E := χ.chernExtension F J ℓ h
  let T := groupTensor (etaleTopology S F) ℓ
  obtain ⟨v, hv⟩ := exists_lineRoots_hom F χ J hu
  obtain ⟨w, hw⟩ := exists_zeroRoots_hom χ J hu (fieldRoots k F ℓ)
  obtain ⟨d, hd⟩ := exists_groupTensor_const_iso (etaleTopology S F) ℓ
  let t := (T.map (Functor.whiskerLeft (χ.lineCharts F).op (rootDegree F ℓ J))).app
    (constantSheaf F ℓ ∅ b) ≫ d.hom.app _
  have ht (p) (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p))
      (n : (constantSheaf F ℓ ∅ b : Sheaf (etaleTopology S F) _).obj.obj p) :
      t.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x n) =
        (x.1.2.2 : ℤ_[ℓ]) • n :=
    (groupTensor_map_comp_apply _ _ _ _).trans (hd _ p _ n)
  have hq : v ≫ E.q = t := (Category.assoc v (χ.kummerProjection F _ J) _).symm.trans
    ((congrArg (· ≫ (χ.kummerIso J ℓ h).inv) (comp_kummerProjection χ hv hu fun p x ↦
      ht p x _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (t ≫ ·) (χ.kummerIso J ℓ h).hom_inv_id).trans (Category.comp_id t))))
  have hvw := rootDifference_comp_kummerDifferential χ hv hw
  have hwi := rootDifference_constantRootsι χ hw
  have hpj : E.p ≫ E.j = χ.kummerDifferential F _ J := Limits.kernel.lift_ι _ _ _
  change _ ⟶ E.B at v
  change _ ⟶ E.A at w
  have := E.shortExact_right.mono_f
  have h₀ : ((T.map (Functor.whiskerLeft (χ.lineCharts F).op (unitRootsι F ℓ J))).app _ ≫ v) ≫
      E.q = 0 := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hq).trans
      (groupTensor_hom_ext fun p x n ↦ ?_))
    exact (groupTensor_map_comp_apply _ _ _ _).trans
      ((ht p _ n).trans ((congrArg (· • n) Int.cast_zero).trans (zero_smul ℤ_[ℓ] n)))
  have hv₀ := E.shortExact_right.exact.lift_f _ h₀
  refine ⟨_, v, (T.map (Functor.whiskerLeft (χ.lineCharts F).op (rootDifference F ℓ J))).app _ ≫ w,
    hv₀.symm, fun p x n ↦ (congr(($hq).hom.app p _)).trans (ht p x n), (cancel_mono E.j).1 ?_,
    fun p r n ↦ (groupTensor_map_comp_apply _ _ _ _).trans
      (rootDifference_eq_neg χ h (fun p r ↦ (hwi p r).trans (congrArg Neg.neg ?_)) p r n)⟩
  · refine Eq.trans ?_ ((congrArg (_ ≫ ·) hv₀).symm.trans (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (fun z ↦ _ ≫ w ≫ z) hpj))).trans hvw
  · exact (congrArg (r • ·) (congrArg Subtype.val (constantRoots_constantOne χ J p)).symm).trans
      (map_smul (E.i.hom.app p).hom r _).symm

end WebsterWilliamson
