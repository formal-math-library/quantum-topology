import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ConstantTensor
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.LineRoots
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LaurentCohomology

/-!
# Systems of roots as torsion elements on the charts of a line bundle

On a chart of level `m`, a system of successive roots of a homogeneous unit contains a root of order
`ℓ ^ m`. Its boundary in the resolution of the units is a torsion cocycle on the line bundle without
its zero section over the chart. If the unit is one, then the root itself is a torsion element.

## Main definitions

* `WebsterWilliamson.levelRoot`: the root of order `ℓ ^ m`, on the line bundle over the chart.
* `WebsterWilliamson.LineChart.rootDifference`: the quotient of two systems of roots of a constant.

## Main results

* `WebsterWilliamson.exists_lineRoots_hom`: the boundaries of the roots of homogeneous units.
* `WebsterWilliamson.exists_zeroRoots_hom`: the roots of one.
-/

open CategoryTheory LaurentPolynomial StatementNotions.EtaleCohomology
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts LineChart

section

variable {A G M : Type} [CommRing A] [AddCommGroup G] [AddCommGroup M] [Module A G] [Module A M]
  {ℓ : ℕ} {θ : M →ₗ[A] G}

theorem pow_smul_rootSystems (x : rootSystems ℓ θ) {m n : ℕ} (h : m ≤ n) :
    ℓ ^ (n - m) • x.1.1 n = x.1.1 m := by
  induction n, h using Nat.le_induction with
  | base => rw [Nat.sub_self, pow_zero, one_smul]
  | succ n h ih => rw [Nat.succ_sub h, pow_succ, mul_smul, x.2.1, ih]

end

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {S : QuotientStack k} (χ : Character S) {ℓ : ℕ} (J : UnitsResolution.{0, 0} k)

theorem laurentMap_lineCharts {p q : Chart S F} (f : p ⟶ q) :
    laurentMap ((χ.lineCharts F).map f) = χ.laurentMap f :=
  congrArg (fun u ↦ χ.lift ((χ.constants p).comp f.algHom) (u * χ.coordinate p))
    (χ.map_value (χ.constants p) f.translation)

theorem map_locusEquiv {p q : Chart S F} (f : p ⟶ q) (n : ℕ) (y : J.obj n q.ring[T;T⁻¹]) :
    J.map n (Chart.locusAlgHom ∅ (χ.chartHom f)) (J.map n (χ.locusEquiv q).toAlgHom y) =
      J.map n (χ.locusEquiv p).toAlgHom (J.map n (laurentMap ((χ.lineCharts F).map f)) y) := by
  have h : (Chart.locusAlgHom ∅ (χ.chartHom f)).comp (χ.locusEquiv q).toAlgHom =
      (χ.locusEquiv p).toAlgHom.comp (laurentMap ((χ.lineCharts F).map f)) :=
    AlgHom.ext fun a ↦ congrArg (χ.locusEquiv p) congr($((laurentMap_lineCharts χ f).symm) a)
  exact (J.map_comp n _ _ y).symm.trans ((congrArg (J.map n · y) h).trans (J.map_comp n _ _ y))

section Root

variable {M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ} (θ : M ⟶ resolution F J)

/-- The root whose order is given by the level of a chart, on the line bundle over the chart. -/
def levelRoot (p : (Chart S F)ᵒᵖ) : (rootPresheaf ℓ θ).obj ((χ.lineCharts F).op.obj p) →+
    J.obj 0 ((χ.chart p.unop).locusRing ∅) where
  toFun x := J.map 0 (χ.locusEquiv p.unop).toAlgHom (x.1.1 p.unop.level)
  map_zero' := map_zero _
  map_add' _ _ := map_add _ _ _

theorem pow_smul_levelRoot (p : (Chart S F)ᵒᵖ)
    (x : (rootPresheaf ℓ θ).obj ((χ.lineCharts F).op.obj p)) :
    ℓ ^ p.unop.level • levelRoot χ J θ p x =
      J.map 0 (χ.locusEquiv p.unop).toAlgHom (θ.app _ x.1.2) :=
  (map_nsmul (J.map 0 (χ.locusEquiv p.unop).toAlgHom) _ _).symm.trans
    (congrArg _ ((pow_smul_rootSystems x (Nat.zero_le p.unop.level)).trans x.2.2))

theorem map_levelRoot {p q : (Chart S F)ᵒᵖ} (f : p ⟶ q)
    (x : (rootPresheaf ℓ θ).obj ((χ.lineCharts F).op.obj p)) :
    ℓ ^ (p.unop.level - q.unop.level) •
      J.map 0 (Chart.locusAlgHom ∅ (χ.chartHom f.unop)) (levelRoot χ J θ p x) =
        levelRoot χ J θ q ((rootPresheaf ℓ θ).map ((χ.lineCharts F).op.map f) x) := by
  let c := J.map 0 (Chart.locusAlgHom ∅ (χ.chartHom f.unop))
  let e := J.map 0 (χ.locusEquiv p.unop).toAlgHom
  refine (map_nsmul (c.comp e) _ _).symm.trans
    ((congrArg (c.comp e) (pow_smul_rootSystems x f.unop.level_le)).trans ?_)
  exact map_locusEquiv χ J f.unop 0 _

end Root

section Units

variable (p : (Chart S F)ᵒᵖ)

theorem map_augmentation (a : p.unop.ringˣ) (j : ℤ) :
    J.map 0 (χ.locusEquiv p.unop).toAlgHom
        ((augmentation (F := F) J).app ((χ.lineCharts F).op.obj p) (Additive.ofMul a, j)) =
      J.ε _ (.ofMul (Units.map (χ.locusConstants p.unop : p.unop.locusRing ∅ →* _)
        (Units.map (Ideal.Quotient.mk (p.unop.locusIdeal ∅)).toMonoidHom a) *
          χ.locusCoordinate p.unop ^ j)) := by
  refine (map_add (J.map 0 (χ.locusEquiv p.unop).toAlgHom) _ _).trans ?_
  rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul]
  exact congrArg₂ (· + ·) (J.map_ε _ _) ((map_zsmul (J.map 0 (χ.locusEquiv p.unop).toAlgHom) j
    _).trans (congrArg (j • ·) (J.map_ε _ _)))

theorem pow_smul_lineRoot (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)) :
    ℓ ^ p.unop.level • levelRoot χ J (augmentation J) p x = J.ε _ (.ofMul
      (Units.map (χ.locusConstants p.unop : p.unop.locusRing ∅ →* _)
        (Units.map (Ideal.Quotient.mk (p.unop.locusIdeal ∅)).toMonoidHom x.1.2.1.toMul) *
          χ.locusCoordinate p.unop ^ x.1.2.2)) :=
  (pow_smul_levelRoot χ J _ p x).trans (map_augmentation χ J p _ _)

theorem map_constants (c : Fˣ) : J.map 0 (χ.locusEquiv p.unop).toAlgHom
    ((fieldUnitsι ≫ unitsι ≫ augmentation (F := F) J).app ((χ.lineCharts F).op.obj p)
      (Additive.ofMul c)) =
        J.ε _ (.ofMul (Units.map (algebraMap F ((χ.chart p.unop).locusRing ∅)).toMonoidHom c)) := by
  refine (map_augmentation χ J p _ 0).trans (congrArg (fun u ↦ J.ε _ (.ofMul u)) ?_)
  rw [zpow_zero, mul_one]
  rfl

variable (F ℓ) in
/-- The quotient of the two systems of roots of a constant. -/
def LineChart.rootDifference :
    constantRoots F ℓ J ⟶ rootPresheaf ℓ (0 : fieldRoots k F ℓ ⟶ resolution F J) where
  app X :=
    let c := (fieldUnitsι ≫ unitsι ≫ augmentation (F := F) J).app X
    ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
      { toFun x := ⟨(fun n ↦ x.1.1 n - c (x.1.2.1.1 n), x.1.2), fun n ↦ (smul_sub ..).trans
            (congrArg₂ (· - ·) (x.2.1 n) ((map_nsmul c.hom ℓ _).symm.trans
              (congrArg c (x.1.2.2.1 n)))),
          sub_eq_zero.2 (x.2.2.trans (congrArg c x.1.2.2.2.symm))⟩
        map_zero' := Subtype.ext (Prod.ext (funext fun _ ↦
          (congrArg (0 - ·) (map_zero c.hom)).trans (sub_zero _)) rfl)
        map_add' x y := Subtype.ext (Prod.ext (funext fun n ↦
          (congrArg (x.1.1 n + y.1.1 n - ·) (map_add c.hom _ _)).trans
            (add_sub_add_comm ..)) rfl) })
  naturality _ _ f := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext (Prod.ext
    (funext fun n ↦ (congrArg (_ - ·) (ConcreteCategory.congr_hom
      ((fieldUnitsι ≫ unitsι ≫ augmentation (F := F) J).naturality f) (x.1.2.1.1 n))).trans
        (map_sub ((resolution F J).map f).hom _ _).symm) rfl)

theorem levelRoot_rootDifference (x : (constantRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)) :
    levelRoot χ J 0 p ((rootDifference F ℓ J).app _ x) = levelRoot χ J _ p x - J.ε _ (.ofMul
      (Units.map (algebraMap F ((χ.chart p.unop).locusRing ∅)).toMonoidHom
        (x.1.2.1.1 p.unop.level).toMul)) :=
  (map_sub (J.map 0 (χ.locusEquiv p.unop).toAlgHom) _ _).trans
    (congrArg (levelRoot χ J _ p x - ·) (map_constants χ J p _))

end Units

variable [Fact ℓ.Prime]

theorem torsionRestriction_mk {Z : Set (SemiInvariant S)} {J : FlasqueComplex.{0, 0} k} {n : ℕ}
    (u : ℤ_[ℓ]ˣ) {p q : Chart S F} (f : p ⟶ q) {x : J.obj n (q.locusRing Z)}
    {hx : ℓ ^ q.level • x = 0} {y : J.obj n (p.locusRing Z)} (hy : ℓ ^ p.level • y = 0)
    (h : ℓ ^ (q.level - p.level) • J.map n (Chart.locusAlgHom Z f) x = y) :
    torsionRestriction Z J n u f (.mk x hx) = (u ^ f.power).1 • PowerTorsion.mk y hy :=
  congrArg ((u ^ f.power).1 • ·) (PowerTorsion.ext h :
    PowerTorsion.map f.level_le (J.map n (Chart.locusAlgHom Z f)) (.mk x hx) = .mk y hy)

variable [NeZero (ℓ : k)] {b : ℤ} {u : ℤ_[ℓ]ˣ} (hu : twistUnit k ℓ b = u)

variable (F) in
include hu in
/-- The boundaries of the systems of roots of homogeneous units are torsion cocycles. -/
theorem exists_lineRoots_hom :
    ∃ v : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙ lineRoots F ℓ J)).obj
        (constantSheaf F ℓ ∅ b) ⟶ (adjointSections ℤ_[ℓ] χ.adjunction).obj
          (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1),
      ∀ p (x : (lineRoots F ℓ J).obj ((χ.lineCharts F).op.obj p)),
        v.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J) _ x
          (constantOne F ℓ b p)) = kummerCocycle J ℓ p.unop.level _
            ⟨levelRoot χ J _ p x, mem_rootGroup.2 ⟨_, (pow_smul_lineRoot χ J p x).symm⟩⟩ := by
  refine exists_constantTensor_hom (M := (χ.lineCharts F).op ⋙ lineRoots F ℓ J)
    (N := (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionCycles χ.puncture F ∅ u J.toFlasqueComplex 1)) (fun p ↦
    (kummerCocycle J ℓ p.unop.level _).comp (AddMonoidHom.codRestrict (levelRoot χ J _ p) _ fun x ↦
      mem_rootGroup.2 ⟨_, (pow_smul_lineRoot χ J p x).symm⟩))
    (fun _ _ ↦ Subtype.ext (PowerTorsion.pow_smul _)) fun {p q} f x ↦ ?_
  subst hu
  refine Subtype.ext (torsionRestriction_mk (J := J.toFlasqueComplex) _ (χ.chartHom f.unop) _ ?_)
  refine (congrArg (ℓ ^ (p.unop.level - q.unop.level) • ·) (J.d_map 0 _ _).symm).trans ?_
  exact (map_nsmul (J.d 0 _) _ _).symm.trans (congrArg (J.d 0 _) (map_levelRoot χ J _ f x))

variable (M : (LineChart k F)ᵒᵖ ⥤ ModuleCat.{0} ℤ)

include hu in
/-- The systems of roots of one are torsion elements. -/
theorem exists_zeroRoots_hom :
    ∃ w : ((groupTensor (etaleTopology S F) ℓ).obj ((χ.lineCharts F).op ⋙
        rootPresheaf ℓ (0 : M ⟶ resolution F J))).obj (constantSheaf F ℓ ∅ b) ⟶
          (adjointSections ℤ_[ℓ] χ.adjunction).obj
            (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u),
      ∀ p (x : (rootPresheaf ℓ (0 : M ⟶ resolution F J)).obj ((χ.lineCharts F).op.obj p)),
        w.hom.app p (groupSection (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ 0) _ x
          (constantOne F ℓ b p)) = PowerTorsion.mk (levelRoot χ J 0 p x)
            ((pow_smul_levelRoot χ J 0 p x).trans (map_zero _)) := by
  refine exists_constantTensor_hom
    (M := (χ.lineCharts F).op ⋙ rootPresheaf ℓ (0 : M ⟶ resolution F J))
    (N := (adjointSections ℤ_[ℓ] χ.adjunction).obj
      (torsionSheaf χ.puncture F ∅ J.toFlasqueComplex 0 u)) (fun p ↦
    AddMonoidHom.codRestrict (levelRoot χ J 0 p) _ fun x ↦
      (pow_smul_levelRoot χ J 0 p x).trans (map_zero _))
    (fun _ _ ↦ PowerTorsion.pow_smul _) fun f x ↦ ?_
  subst hu
  exact torsionRestriction_mk (J := J.toFlasqueComplex) _ (χ.chartHom f.unop) _
    (map_levelRoot χ J 0 f x)

end WebsterWilliamson
