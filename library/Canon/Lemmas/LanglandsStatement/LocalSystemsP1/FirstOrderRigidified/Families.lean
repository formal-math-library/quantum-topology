/-
Rigidified first-order deformations of the trivial family of torsors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Constant
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Equivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderRigidified

/-!
# Rigidified deformations of the trivial family

For `f : R' → R` a deformation of the trivial family over a class of points is a family over `R'`
with compatible maps over `f` to the constant family over `R`; it is rigidified at a point `p` by
a trivialisation there that lifts the constant one.  A deformation has the form `ω` when its
connection has the form `ω` in exactly one trivialisation on the chart lifting both.  Deformations
with the same form have exactly one map between them.

## Main definitions

* `LanglandsStatement.ProjectiveLine.TorsorFamily.BaseMap`
* `LanglandsStatement.ProjectiveLine.PointedDeformation`, with its category structure
* `LanglandsStatement.ProjectiveLine.PointedDeformation.HasForm`

## Main results

* `LanglandsStatement.ProjectiveLine.PointedDeformation.existsUnique_hom`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra HopfAlgebra.AffineTorsor WithConv
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

namespace TorsorFamily

/-- Compatible maps over `f` from a family over `R'` to one over `R`. -/
@[ext]
structure BaseMap (f : R' →ₐ[k] R) (S : TorsorFamily H R' E) (S₀ : TorsorFamily H R E) where
  /-- The map at a point. -/
  app : ∀ z, AffineTorsor.Hom (chartReduction z.obj.alg f) (S.torsor z) (S₀.torsor z)
  /-- Naturality. -/
  naturality : ∀ {z w : E.FullSubcategory} (g : z ⟶ w),
    (S₀.map g).toAlgHom.comp (app z).toAlgHom = (app w).toAlgHom.comp (S.map g).toAlgHom

namespace BaseMap

variable {f : R' →ₐ[k] R} {S S' : TorsorFamily H R' E} {S₀ : TorsorFamily H R E}

/-- A map of families followed by maps over `f`. -/
def precomp (r : BaseMap f S' S₀) (α : S ⟶ S') : BaseMap f S S₀ where
  app z := (r.app z).comp (α.app z) fun _ ↦ rfl
  naturality {_ w} g := AlgHom.ext fun a ↦
    (DFunLike.congr_fun (r.naturality g) _).trans
      (congrArg (r.app w).toAlgHom (DFunLike.congr_fun (α.naturality g) a))

/-- Maps over `f` are determined on the chart. -/
theorem ext_chart (hτ : IsChartPoint E τ) {r r' : BaseMap f S S₀}
    (h : (r.app (chartPt hτ)).toAlgHom = (r'.app (chartPt hτ)).toAlgHom) : r = r' := by
  refine BaseMap.ext (funext fun z ↦ ?_)
  let g : chartPt hτ ⟶ z := ObjectProperty.homMk (ChartConnection.pointHom hτ z)
  exact (S.map g).extend_unique (((r.naturality g).symm.trans
    (congrArg (S₀.map g).toAlgHom.comp h)).trans (r'.naturality g))

/-- Maps over `f` are horizontal on the chart. -/
theorem map_chartDeriv (hτ : IsChartPoint E τ) (r : BaseMap f S S₀)
    (a : (S.torsor (chartPt hτ)).A) :
    (r.app (chartPt hτ)).toAlgHom (S.chartDeriv hτ a) =
      S₀.chartDeriv hτ ((r.app (chartPt hτ)).toAlgHom a) := by
  refine S₀.eq_deriv_of_shift hτ ?_
  have hs : (S₀.map (shiftHom hτ 2)).toAlgHom ((r.app (chartPt hτ)).toAlgHom a) =
      (r.app _).toAlgHom ((S.map (shiftHom hτ 2)).toAlgHom a) :=
    DFunLike.congr_fun (r.naturality (shiftHom hτ 2)) a
  have hi : ∀ b, (S₀.map (inclHom hτ (chartPt hτ) 2)).toAlgHom
      ((r.app (chartPt hτ)).toAlgHom b) =
      (r.app _).toAlgHom ((S.map (inclHom hτ (chartPt hτ) 2)).toAlgHom b) :=
    DFunLike.congr_fun (r.naturality (inclHom hτ (chartPt hτ) 2))
  have he : chartReduction (τ.thickening 2).alg f (valuesEps R' τ 2) = valuesEps R τ 2 :=
    congrArg (· ⊗ₜ[k] _) (map_one f)
  refine hs.trans ?_
  rw [S.shift_apply hτ a, map_add]
  refine congrArg₂ (· + ·) (hi a).symm ?_
  rw [Algebra.smul_def, map_mul, (r.app _).map_algebraMap, he, Algebra.smul_def]
  exact congrArg _ (hi _).symm

end BaseMap

variable (H R E)

/-- The maps of the constant family keep the trivialisations. -/
theorem constant_map_mapTrivialisation {z w : E.FullSubcategory} (g : z ⟶ w) :
    ((constant H R E).map g).mapTrivialisation (trivialisation k H (R ⊗[k] z.obj.alg)) =
      trivialisation k H (R ⊗[k] w.obj.alg) :=
  (existsUnique_constantMap H (valuesMap R g.hom)).choose_spec.1

/-- The connection of the constant family is trivial in the trivialisation. -/
theorem isConnectionForm_constant (hτ : IsChartPoint E τ) :
    IsConnectionForm (T := (constant H R E).torsor (chartPt hτ))
      ((constant H R E).chartDeriv hτ).toLinearMap (trivialisation k H (R ⊗[k] τ.alg)) 0 := by
  have h : ∀ a, (constant H R E).chartDeriv hτ
      ((trivialisation k H (R ⊗[k] τ.alg)).toAlgHom a) = 0 := fun a ↦ by
    refine ((constant H R E).eq_deriv_of_shift hτ ?_).symm
    rw [map_zero, smul_zero, add_zero]
    exact (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom
      (constant_map_mapTrivialisation H R E (shiftHom hτ 2))) a).trans
      (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom
        (constant_map_mapTrivialisation H R E (inclHom hτ (chartPt hτ) 2))) a).symm
  refine WithConv.ofConv_injective (LinearMap.ext fun a ↦ ?_)
  rw [map_zero, zero_mul, ofConv_zero, LinearMap.zero_apply]
  exact h a

end TorsorFamily

open TorsorFamily

variable (H) in
/-- The map of trivial torsors along a map of bases that keeps the trivialisation. -/
abbrev trivialMap {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (χ : B →ₐ[k] C) : AffineTorsor.Hom χ (trivial k H B) (trivial k H C) :=
  (existsUnique_constantMap H χ).choose

/-- It keeps the trivialisation. -/
theorem trivialMap_mapTrivialisation {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] (χ : B →ₐ[k] C) :
    (trivialMap H χ).mapTrivialisation (trivialisation k H B) = trivialisation k H C :=
  (existsUnique_constantMap H χ).choose_spec.1

variable (H) in
/-- A deformation along `f` of the trivial family, trivialised compatibly at the point `p`. -/
structure PointedDeformation (f : R' →ₐ[k] R) (p : E.FullSubcategory)
    (ε : p.obj.alg →ₐ[k] k) : Type (u + 1) where
  /-- The family. -/
  family : TorsorFamily H R' E
  /-- Its reduction. -/
  reduction : BaseMap f family (constant H R E)
  /-- The trivialisation at the point. -/
  point : AffineTorsor.Hom (valuesAt R' ε) (family.torsor p) (trivial k H R')
  /-- It lifts that of the constant family. -/
  point_comm : (trivialMap H f).toAlgHom.comp point.toAlgHom =
    (trivialMap H (valuesAt R ε)).toAlgHom.comp (reduction.app p).toAlgHom

namespace PointedDeformation

variable {f : R' →ₐ[k] R} {p : E.FullSubcategory} {ε : p.obj.alg →ₐ[k] k}

/-- A map of deformations. -/
@[ext]
structure Hom (X Y : PointedDeformation H f p ε) where
  /-- The map of families. -/
  map : X.family ⟶ Y.family
  /-- It is the identity after reduction. -/
  reduction_comm : ∀ z,
    (Y.reduction.app z).toAlgHom.comp (map.app z).toAlgHom = (X.reduction.app z).toAlgHom
  /-- It keeps the trivialisation at the point. -/
  point_comm : Y.point.toAlgHom.comp (map.app p).toAlgHom = X.point.toAlgHom

instance category : Category (PointedDeformation H f p ε) where
  Hom := Hom
  id X := ⟨𝟙 X.family, fun _ ↦ AlgHom.comp_id _, AlgHom.comp_id _⟩
  comp {_ _ _} α β := ⟨α.map ≫ β.map, fun z ↦ AlgHom.ext fun a ↦
      (DFunLike.congr_fun (β.reduction_comm z) _).trans
        (DFunLike.congr_fun (α.reduction_comm z) a),
    AlgHom.ext fun a ↦ (DFunLike.congr_fun β.point_comm _).trans
      (DFunLike.congr_fun α.point_comm a)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (hτ : IsChartPoint E τ)

/-- The chart among the points goes to the point. -/
abbrev toPoint (p : E.FullSubcategory) : chartPt hτ ⟶ p :=
  ObjectProperty.homMk (ChartConnection.pointHom hτ p)

/-- The point as a point of the chart. -/
abbrev pointEval (p : E.FullSubcategory) (ε : p.obj.alg →ₐ[k] k) : τ.alg →ₐ[k] k :=
  ε.comp (toPoint hτ p).hom.toAlgHom

/-- Evaluation at the point factors through the values there. -/
theorem valuesAt_pointEval (R : Type u) [CommRing R] [Algebra k R] (x : R ⊗[k] τ.alg) :
    valuesAt R (pointEval hτ p ε) x = valuesAt R ε (valuesMap R (toPoint hτ p).hom x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul r a => simp

/-- The trivialisation at the point, seen from the chart. -/
def chartPoint (X : PointedDeformation H f p ε) :
    AffineTorsor.Hom (valuesAt R' (pointEval hτ p ε)) (X.family.torsor (chartPt hτ))
      (trivial k H R') :=
  X.point.comp (X.family.map (toPoint hτ p)) (valuesAt_pointEval hτ R')

/-- The trivialisation of the constant family at the point, seen from the chart. -/
theorem trivialMap_comp_constant_map :
    ((trivialMap H (valuesAt R ε)).comp ((constant H R E).map (toPoint hτ p))
        (valuesAt_pointEval hτ R)).mapTrivialisation (trivialisation k H (R ⊗[k] τ.alg)) =
      trivialisation k H R := by
  refine Eq.trans ?_ (trivialMap_mapTrivialisation (valuesAt R ε))
  exact AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).trans
    (congrArg (trivialMap H (valuesAt R ε)).toAlgHom.comp (congrArg AffineTorsor.Hom.toAlgHom
      (constant_map_mapTrivialisation H R E (toPoint hτ p)))))

/-- The square of the trivialisation at the point and the reduction, seen from the chart. -/
theorem chartPoint_comm (X : PointedDeformation H f p ε) :
    (trivialMap H f).toAlgHom.comp (X.chartPoint hτ).toAlgHom =
      ((trivialMap H (valuesAt R ε)).comp ((constant H R E).map (toPoint hτ p))
        (valuesAt_pointEval hτ R)).toAlgHom.comp (X.reduction.app (chartPt hτ)).toAlgHom :=
  AlgHom.ext fun a ↦ (DFunLike.congr_fun X.point_comm _).trans
    (congrArg (trivialMap H (valuesAt R ε)).toAlgHom
      (DFunLike.congr_fun (X.reduction.naturality (toPoint hτ p)) a).symm)

/-- A trivialisation on the chart in which the connection has the form `ω`, lifting that of the
constant family and the given one at the point. -/
def IsNormal (X : PointedDeformation H f p ε) (ω : WithConv (H →ₗ[k] R' ⊗[k] τ.alg))
    (φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H)
      (X.family.torsor (chartPt hτ))) : Prop :=
  (X.reduction.app (chartPt hτ)).mapTrivialisation φ = trivialisation k H (R ⊗[k] τ.alg) ∧
    IsConnectionForm (X.family.chartDeriv hτ).toLinearMap φ ω ∧
      (X.chartPoint hτ).mapTrivialisation φ = trivialisation k H R'

/-- The deformation has the form `ω`. -/
def HasForm (X : PointedDeformation H f p ε) (ω : WithConv (H →ₗ[k] R' ⊗[k] τ.alg)) : Prop :=
  ∃! φ, X.IsNormal hτ ω φ

/-- A map of deformations carries normal trivialisations to normal trivialisations. -/
theorem IsNormal.map {X Y : PointedDeformation H f p ε} (α : X ⟶ Y)
    {ω : WithConv (H →ₗ[k] R' ⊗[k] τ.alg)}
    {φ : AffineTorsor.Hom (Algebra.ofId k (R' ⊗[k] τ.alg)) (unit k H)
      (X.family.torsor (chartPt hτ))} (h : X.IsNormal hτ ω φ) :
    Y.IsNormal hτ ω ((α.map.app (chartPt hτ)).mapTrivialisation φ) := by
  obtain ⟨D, hD⟩ := hτ.exists_derivation
  refine ⟨?_, (map_deriv_iff_isConnectionForm
    ((X.family.chartConnection hτ).deriv_algebraMap hτ hD)
    ((Y.family.chartConnection hτ).deriv_algebraMap hτ hD) h.2.1 (α.map.app (chartPt hτ))).1
      ((fromFamily hτ).map α.map).map_deriv, ?_⟩
  · refine (AffineTorsor.Hom.ext ?_).trans h.1
    exact AlgHom.ext fun a ↦ DFunLike.congr_fun (α.reduction_comm (chartPt hτ)) _
  · refine (AffineTorsor.Hom.ext ?_).trans h.2.2
    exact AlgHom.ext fun a ↦ (congrArg Y.point.toAlgHom
      (DFunLike.congr_fun (α.map.naturality (toPoint hτ p)) _)).trans
        (DFunLike.congr_fun α.point_comm _)

variable [CharZero k] [Algebra ℚ R']

/-- **Deformations with one form have exactly one map between them.** -/
theorem existsUnique_hom {X Y : PointedDeformation H f p ε}
    {ω : WithConv (H →ₗ[k] R' ⊗[k] τ.alg)} (hX : X.HasForm hτ ω) (hY : Y.HasForm hτ ω) :
    ∃! _α : X ⟶ Y, True := by
  obtain ⟨D, hD⟩ := hτ.exists_derivation
  obtain ⟨φ, hφ, -⟩ := hX
  obtain ⟨ψ, hψ, huniq⟩ := hY
  obtain ⟨m, ⟨hm, hmr, hme⟩, hmuniq⟩ := existsUnique_horizontal_of_pointed
    ((X.family.chartConnection hτ).deriv_algebraMap hτ hD)
    ((Y.family.chartConnection hτ).deriv_algebraMap hτ hD)
    (X.reduction.app (chartPt hτ)) (Y.reduction.app (chartPt hτ)) (pointEval hτ p ε)
    (X.chartPoint hτ) (Y.chartPoint hτ) hφ.1 hφ.2.2 hφ.2.1 hψ.1 hψ.2.2 hψ.2.1
    fun χ h₁ h₂ h₃ ↦ huniq χ ⟨h₁, h₂, h₃⟩
  obtain ⟨α, hα⟩ := (ChartConnection.familyEquivalence hτ).inverse.map_surjective
    (X := X.family) (Y := Y.family) ⟨m, hm⟩
  have hαm : α.app (chartPt hτ) = m := congrArg ChartConnection.Hom.map hα
  have hred : Y.reduction.precomp α = X.reduction :=
    BaseMap.ext_chart hτ (hmr ▸ congrArg (Y.reduction.app (chartPt hτ)).toAlgHom.comp
      (congrArg AffineTorsor.Hom.toAlgHom hαm))
  have hpt : Y.point.toAlgHom.comp (α.app p).toAlgHom = X.point.toAlgHom :=
    congrArg AffineTorsor.Hom.toAlgHom <| (X.family.map (toPoint hτ p)).extend_unique
      (e := Y.point.comp (α.app p) (χ := valuesAt R' ε) fun _ ↦ rfl) (e' := X.point) <|
      AlgHom.ext fun a ↦ (congrArg Y.point.toAlgHom
        (DFunLike.congr_fun (α.naturality (toPoint hτ p)) a).symm).trans
          ((congrArg (fun n ↦ Y.point.toAlgHom ((Y.family.map (toPoint hτ p)).toAlgHom n))
            (DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom hαm) a)).trans
              (DFunLike.congr_fun hme a))
  refine ⟨⟨α, fun z ↦ congrArg AffineTorsor.Hom.toAlgHom (congrFun (congrArg BaseMap.app hred) z),
    hpt⟩, trivial, fun β _ ↦ Hom.ext
      ((ChartConnection.familyEquivalence hτ).inverse.map_injective (hα.symm ▸ ?_))⟩
  refine ChartConnection.Hom.ext (hmuniq _ ⟨((fromFamily hτ).map β.map).map_deriv,
    β.reduction_comm (chartPt hτ), AlgHom.ext fun a ↦ (congrArg Y.point.toAlgHom
      (DFunLike.congr_fun (β.map.naturality (toPoint hτ p)) a)).trans
        (DFunLike.congr_fun β.point_comm _)⟩)

end PointedDeformation

end LanglandsStatement.ProjectiveLine

end
