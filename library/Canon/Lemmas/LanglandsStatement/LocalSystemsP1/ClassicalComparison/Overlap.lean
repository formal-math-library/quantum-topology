/-
Rigidified families of torsors on the two charts of the projective line.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Constant
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Equivalence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Restrict
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete

/-!
# Rigidified families on the projective line

A rigidified family consists of families over the points of the two affine lines, a family over
the points of the overlap that both restrict, along `z` and `1/z`, and a trivialisation at the
point one. By the chain rule their connections form a rigidified glued torsor with connection,
fully faithfully, so between any two rigidified families there is exactly one map.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.overlapIncl`,
  `DerivedGeometry.DeRhamLine.LinePoint.overlapInfty`
* `LanglandsStatement.ProjectiveLine.RigidifiedFamily`, a category, with
  `LanglandsStatement.ProjectiveLine.RigidifiedFamily.toConnection`

## Main results

* `LanglandsStatement.ProjectiveLine.RigidifiedFamily.nonempty_and_existsUnique_hom`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open LaurentPolynomial (T)
open scoped TensorProduct LaurentPolynomial

universe u

namespace DerivedGeometry.DeRhamLine.LinePoint

variable (k : Type u) [Field k]

/-- The inclusion of the points of the overlap among those of the line. -/
def overlapIncl : CoordinateChange (puncturedFinitePoints (k := k)) (finitePoints k) where
  coordinate z := z.obj.pt
  mem z := z.property.1
  isNilpotent f := isNilpotent_pt f.hom

/-- The points of the overlap with the coordinate inverted. -/
def overlapInfty : CoordinateChange (puncturedFinitePoints (k := k)) (finitePoints k) where
  coordinate z := Ring.inverse z.obj.pt
  mem z := z.property.1
  isNilpotent {z w} f := by
    have hz := z.property.2
    have hw := w.property.2
    have h : f.hom.toAlgHom (Ring.inverse z.obj.pt) - Ring.inverse w.obj.pt =
        -(f.hom.toAlgHom (Ring.inverse z.obj.pt) * Ring.inverse w.obj.pt *
          (f.hom.toAlgHom z.obj.pt - w.obj.pt)) := by
      have h1 : f.hom.toAlgHom (Ring.inverse z.obj.pt) * f.hom.toAlgHom z.obj.pt = 1 := by
        rw [← map_mul, Ring.inverse_mul_cancel _ hz, map_one]
      have h2 : Ring.inverse w.obj.pt * w.obj.pt = 1 := Ring.inverse_mul_cancel _ hw
      linear_combination (Ring.inverse w.obj.pt) * h1 -
        (f.hom.toAlgHom (Ring.inverse z.obj.pt)) * h2
    rw [h]
    exact ((Commute.all _ _).isNilpotent_mul_left (isNilpotent_pt f.hom)).neg

/-- The point one of the overlap. -/
def onePoint : (puncturedFinitePoints (k := k)).FullSubcategory :=
  ⟨⟨CommAlgCat.of k k, (1 : k)⟩, inferInstanceAs (Algebra.FiniteType k k), isUnit_one⟩

end DerivedGeometry.DeRhamLine.LinePoint

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra TorsorFamily

variable (k : Type u) [Field k]

/-- The coordinate ring of the overlap among the points of the overlap. -/
abbrev overlapPt : (puncturedFinitePoints (k := k)).FullSubcategory :=
  chartPt isChartPoint_puncturedTaut

/-- The coordinate ring of the line among the points of the line. -/
abbrev linePt : (finitePoints k).FullSubcategory := chartPt isChartPoint_taut

/-- The restriction from the line to the overlap. -/
def zeroHom : linePt k ⟶ (overlapIncl k).functor.obj (overlapPt k) :=
  ObjectProperty.homMk ⟨(tautToPunctured k).toAlgHom, (tautToPunctured k).isNilpotent⟩

/-- It keeps the coordinate. -/
theorem zeroHom_pt :
    (zeroHom k).hom.toAlgHom (taut k).pt = (overlapIncl k).coordinate (overlapPt k) :=
  (ofTaut_X (puncturedTaut k) (coord k (puncturedTaut k).alg)
    (by rw [sub_self]; exact .zero)).trans (coord_alg (puncturedTaut k))

/-- The inverse of the coordinate of the overlap. -/
theorem inverse_puncturedTaut_pt :
    Ring.inverse (puncturedTaut k).pt = ((T (-1) : k[T;T⁻¹]) : (puncturedTaut k).alg) := by
  have h : (T 1 : k[T;T⁻¹]) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  exact Ring.inverse_unit (Units.mkOfMulEqOne (T 1 : k[T;T⁻¹]) (T (-1)) h)

/-- The inversion sends the coordinate of the line to the inverse coordinate. -/
theorem inftyPullback_pt :
    inftyPullback k (taut k).pt = (overlapInfty k).coordinate (overlapPt k) :=
  (Polynomial.aeval_X (R := k) (T (-1) : k[T;T⁻¹])).trans (inverse_puncturedTaut_pt k).symm

/-- The restriction from the line at infinity to the overlap. -/
def inftyHom : linePt k ⟶ (overlapInfty k).functor.obj (overlapPt k) :=
  ObjectProperty.homMk ⟨inftyPullback k, by
    rw [coord_alg (linePt k).obj, coord_alg ((overlapInfty k).functor.obj (overlapPt k)).obj]
    exact (sub_eq_zero.2 (inftyPullback_pt k)).symm ▸ IsNilpotent.zero⟩

/-- The evaluation at one, as a map of points. -/
def oneHom : overlapPt k ⟶ onePoint k :=
  ObjectProperty.homMk ⟨evalAtOne k, by
    rw [coord_alg (overlapPt k).obj, coord_alg (onePoint k).obj]
    have h : evalAtOne k (puncturedTaut k).pt = (1 : k) :=
      (LaurentPolynomial.eval₂_T _ _ 1).trans (by simp)
    exact (sub_eq_zero.2 h).symm ▸ IsNilpotent.zero⟩

variable [CharZero k]

omit [CharZero k] in
/-- The derivative of the inverse coordinate, times `-t²`, is one. -/
theorem neg_mul_mul_coordDeriv_inverse :
    -((puncturedTaut k).pt * ((puncturedTaut k).pt *
      ChartConnection.coordDeriv (isChartPoint_puncturedTaut (k := k))
        ((overlapInfty k).coordinate (overlapPt k)))) = 1 := by
  let t : (puncturedTaut k).alg := (puncturedTaut k).pt
  let s : (puncturedTaut k).alg := (overlapInfty k).coordinate (overlapPt k)
  let D := ChartConnection.coordDeriv (isChartPoint_puncturedTaut (k := k))
  have hst : t * s = 1 :=
    Ring.mul_inverse_cancel _ (LaurentPolynomial.isUnit_T 1 : IsUnit (T 1 : k[T;T⁻¹]))
  have h : D (t * s) = 0 := by rw [hst, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, show D t = 1 from ChartConnection.coordDeriv_pt _, smul_eq_mul,
    smul_eq_mul, mul_one] at h
  linear_combination hst - t * h

variable (H : Type u) [CommRing H] [HopfAlgebra k H] (R : Type u) [CommRing R] [Algebra k R]

/-- Families on the two lines and on the overlap, glued and trivialised at one. -/
structure RigidifiedFamily : Type (u + 1) where
  /-- The family at zero. -/
  zero : TorsorFamily H R (finitePoints k)
  /-- The family at infinity. -/
  infinity : TorsorFamily H R (finitePoints k)
  /-- The family on the overlap. -/
  overlap : TorsorFamily H R (puncturedFinitePoints (k := k))
  /-- It restricts the family at zero. -/
  zeroMap : (restrict (overlapIncl k)).obj zero ⟶ overlap
  /-- It restricts the family at infinity. -/
  inftyMap : (restrict (overlapInfty k)).obj infinity ⟶ overlap
  /-- The trivialisation at one. -/
  point : AffineTorsor.Hom (Algebra.TensorProduct.rid k k R).toAlgHom
    (overlap.torsor (onePoint k)) (AffineTorsor.trivial k H R)

variable {k H R}

namespace RigidifiedFamily

/-- A map of rigidified families. -/
@[ext]
structure Hom (X Y : RigidifiedFamily k H R) where
  /-- The map at zero. -/
  zero : X.zero ⟶ Y.zero
  /-- The map at infinity. -/
  infinity : X.infinity ⟶ Y.infinity
  /-- The map on the overlap. -/
  overlap : X.overlap ⟶ Y.overlap
  /-- It restricts the map at zero. -/
  zero_comm : X.zeroMap ≫ overlap = (restrict (overlapIncl k)).map zero ≫ Y.zeroMap
  /-- It restricts the map at infinity. -/
  infinity_comm : X.inftyMap ≫ overlap = (restrict (overlapInfty k)).map infinity ≫ Y.inftyMap
  /-- It keeps the trivialisation. -/
  point_comm : Y.point.toAlgHom.comp (overlap.app (onePoint k)).toAlgHom = X.point.toAlgHom

instance category : Category (RigidifiedFamily k H R) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, AlgHom.comp_id _⟩
  comp α β := ⟨α.zero ≫ β.zero, α.infinity ≫ β.infinity, α.overlap ≫ β.overlap,
    by rw [← Category.assoc, α.zero_comm, Category.assoc, β.zero_comm, Functor.map_comp,
      Category.assoc],
    by rw [← Category.assoc, α.infinity_comm, Category.assoc, β.infinity_comm, Functor.map_comp,
      Category.assoc],
    AlgHom.ext fun a ↦ (DFunLike.congr_fun β.point_comm _).trans
      (DFunLike.congr_fun α.point_comm a)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

variable [Algebra ℚ R]

/-- The restriction at zero on the coordinate rings. -/
def zeroValue (X : RigidifiedFamily k H R) :
    AffineTorsor.Hom (valuesMap R (tautToPunctured k)) (X.zero.torsor (linePt k))
      (X.overlap.torsor (overlapPt k)) :=
  (X.zeroMap.app (overlapPt k)).comp (X.zero.map (zeroHom k)) fun _ ↦ rfl

/-- The restriction at infinity on the coordinate rings. -/
def inftyValue (X : RigidifiedFamily k H R) :
    AffineTorsor.Hom (inftyValues R) (X.infinity.torsor (linePt k))
      (X.overlap.torsor (overlapPt k)) :=
  (X.inftyMap.app (overlapPt k)).comp (X.infinity.map (inftyHom k)) fun _ ↦ rfl

/-- The restriction at zero is horizontal. -/
theorem zeroValue_deriv (X : RigidifiedFamily k H R) (a : (X.zero.torsor (linePt k)).A) :
    X.zeroValue.toAlgHom (X.zero.chartDeriv isChartPoint_taut a) =
      X.overlap.chartDeriv isChartPoint_puncturedTaut (X.zeroValue.toAlgHom a) := by
  have h := chartDeriv_restrict isChartPoint_taut isChartPoint_puncturedTaut (overlapIncl k)
    X.zero (zeroHom k) (zeroHom_pt k) a
  let w := (overlapIncl k).functor.obj (overlapPt k)
  let z : (X.zero.torsor w).A := (X.zero.map (zeroHom k)).toAlgHom
    (X.zero.chartDeriv isChartPoint_taut a)
  let A : R ⊗[k] w.obj.alg →+* (X.zero.torsor w).A := algebraMap _ _
  have h1 : A (1 ⊗ₜ ChartConnection.coordDeriv (isChartPoint_puncturedTaut (k := k))
      (puncturedTaut k).pt) = 1 :=
    (congrArg (fun e : w.obj.alg ↦ A (1 ⊗ₜ e)) (ChartConnection.coordDeriv_pt _)).trans
      (map_one A)
  exact (congrArg (X.zeroMap.app (overlapPt k)).toAlgHom
    (h.trans ((congrArg (fun y ↦ y * z) h1).trans (one_mul z))).symm).trans
      (((fromFamily isChartPoint_puncturedTaut).map X.zeroMap).map_deriv _)

/-- The restriction at infinity takes the derivative to `-t²` times itself. -/
theorem inftyValue_deriv (X : RigidifiedFamily k H R) (a : (X.infinity.torsor (linePt k)).A) :
    X.inftyValue.toAlgHom (X.infinity.chartDeriv isChartPoint_taut a) =
      -((X.overlap.chartConnection isChartPoint_puncturedTaut).coordinate *
        ((X.overlap.chartConnection isChartPoint_puncturedTaut).coordinate *
          (X.overlap.chartConnection isChartPoint_puncturedTaut).deriv
            (X.inftyValue.toAlgHom a))) := by
  have h := (congrArg (X.inftyMap.app (overlapPt k)).toAlgHom (chartDeriv_restrict
    isChartPoint_taut isChartPoint_puncturedTaut (overlapInfty k) X.infinity (inftyHom k)
    (inftyPullback_pt k) a)).symm.trans
      (((fromFamily isChartPoint_puncturedTaut).map X.inftyMap).map_deriv _)
  refine ((ChartConnection.neg_coordinate_mul_mul
    (X.overlap.chartConnection isChartPoint_puncturedTaut) (neg_mul_mul_coordDeriv_inverse k)
    (X.inftyValue.toAlgHom (X.infinity.chartDeriv isChartPoint_taut a))).symm.trans ?_)
  refine congrArg (fun z : (X.overlap.chartConnection isChartPoint_puncturedTaut).torsor.A ↦
    -((X.overlap.chartConnection isChartPoint_puncturedTaut).coordinate *
      ((X.overlap.chartConnection isChartPoint_puncturedTaut).coordinate * z))) ?_
  refine Eq.trans ?_ h
  refine ((map_mul (X.inftyMap.app (overlapPt k)).toAlgHom _ _).trans ?_).symm
  exact congrArg (· * _) ((X.inftyMap.app (overlapPt k)).map_algebraMap _)

/-- The rigidified glued torsor with connection of a rigidified family. -/
def connection (X : RigidifiedFamily k H R) : RigidifiedConnection k R H where
  zero := X.zero.chartConnection isChartPoint_taut
  infinity := X.infinity.chartConnection isChartPoint_taut
  overlap := X.overlap.chartConnection isChartPoint_puncturedTaut
  zeroMap := X.zeroValue
  zeroMap_deriv := X.zeroValue_deriv
  inftyMap := X.inftyValue
  inftyMap_deriv := X.inftyValue_deriv
  point := X.point.comp (X.overlap.map (oneHom k)) fun _ ↦ rfl

/-- **The connections of rigidified families.** -/
def toConnection : RigidifiedFamily k H R ⥤ RigidifiedConnection k R H where
  obj X := X.connection
  map {X Y} α :=
    { zero := (fromFamily isChartPoint_taut).map α.zero
      infinity := (fromFamily isChartPoint_taut).map α.infinity
      overlap := (fromFamily isChartPoint_puncturedTaut).map α.overlap
      zero_comm := AlgHom.ext fun a ↦
        (DFunLike.congr_fun (congrArg (fun φ : (restrict (overlapIncl k)).obj X.zero ⟶ Y.overlap ↦
          (φ.app (overlapPt k)).toAlgHom) α.zero_comm) _).trans
            (congrArg (Y.zeroMap.app (overlapPt k)).toAlgHom
              (DFunLike.congr_fun (α.zero.naturality (zeroHom k)) a).symm)
      infinity_comm := AlgHom.ext fun a ↦
        (DFunLike.congr_fun (congrArg
          (fun φ : (restrict (overlapInfty k)).obj X.infinity ⟶ Y.overlap ↦
            (φ.app (overlapPt k)).toAlgHom) α.infinity_comm) _).trans
            (congrArg (Y.inftyMap.app (overlapPt k)).toAlgHom
              (DFunLike.congr_fun (α.infinity.naturality (inftyHom k)) a).symm)
      point_comm := AlgHom.ext fun a ↦
        (congrArg Y.point.toAlgHom (DFunLike.congr_fun (α.overlap.naturality (oneHom k)) a)).trans
          (DFunLike.congr_fun α.point_comm _) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Maps of families into a family agree when their values at the chart point do. -/
theorem hom_ext_chartPt {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}
    (hτ : IsChartPoint E τ) {S S' : TorsorFamily H R E} {α β : S ⟶ S'}
    (h : α.app (chartPt hτ) = β.app (chartPt hτ)) : α = β :=
  have : (fromFamily (H := H) (R := R) hτ).Faithful :=
    inferInstanceAs (ChartConnection.familyEquivalence hτ).inverse.Faithful
  (fromFamily hτ).map_injective (ChartConnection.Hom.ext h)

instance faithful_toConnection : (toConnection (k := k) (H := H) (R := R)).Faithful where
  map_injective {X Y} _ _ h := Hom.ext
    (hom_ext_chartPt isChartPoint_taut (congrArg (fun g : X.connection ⟶ Y.connection ↦
      g.zero.map) h))
    (hom_ext_chartPt isChartPoint_taut (congrArg (fun g : X.connection ⟶ Y.connection ↦
      g.infinity.map) h))
    (hom_ext_chartPt isChartPoint_puncturedTaut (congrArg (fun g : X.connection ⟶ Y.connection ↦
      g.overlap.map) h))

instance full_toConnection : (toConnection (k := k) (H := H) (R := R)).Full where
  map_surjective {X Y} g := by
    have h₀ : (fromFamily (H := H) (R := R) (isChartPoint_taut (k := k))).Full :=
      inferInstanceAs (ChartConnection.familyEquivalence isChartPoint_taut).inverse.Full
    have h₁ : (fromFamily (H := H) (R := R) (isChartPoint_puncturedTaut (k := k))).Full :=
      inferInstanceAs (ChartConnection.familyEquivalence isChartPoint_puncturedTaut).inverse.Full
    obtain ⟨α₀, hα₀⟩ := (fromFamily isChartPoint_taut).map_surjective g.zero
    obtain ⟨α₁, hα₁⟩ := (fromFamily isChartPoint_taut).map_surjective g.infinity
    obtain ⟨α, hα⟩ := (fromFamily isChartPoint_puncturedTaut).map_surjective g.overlap
    have e₀ : (α₀.app (linePt k)).toAlgHom = g.zero.map.toAlgHom :=
      congrArg (fun φ : X.connection.zero ⟶ Y.connection.zero ↦ φ.map.toAlgHom) hα₀
    have e₁ : (α₁.app (linePt k)).toAlgHom = g.infinity.map.toAlgHom :=
      congrArg (fun φ : X.connection.infinity ⟶ Y.connection.infinity ↦ φ.map.toAlgHom) hα₁
    have e : (α.app (overlapPt k)).toAlgHom = g.overlap.map.toAlgHom :=
      congrArg (fun φ : X.connection.overlap ⟶ Y.connection.overlap ↦ φ.map.toAlgHom) hα
    refine ⟨⟨α₀, α₁, α, ?_, ?_, ?_⟩, RigidifiedConnection.Hom.ext hα₀ hα₁ hα⟩
    · refine hom_ext_chartPt isChartPoint_puncturedTaut ?_
      refine (X.zero.map (zeroHom k)).extend_unique (AlgHom.ext fun a ↦ ?_)
      refine (DFunLike.congr_fun e _).trans ((DFunLike.congr_fun g.zero_comm a).trans ?_)
      refine congrArg (Y.zeroMap.app (overlapPt k)).toAlgHom ?_
      exact (congrArg (Y.zero.map (zeroHom k)).toAlgHom (DFunLike.congr_fun e₀ a).symm).trans
        (DFunLike.congr_fun (α₀.naturality (zeroHom k)) a)
    · refine hom_ext_chartPt isChartPoint_puncturedTaut ?_
      refine (X.infinity.map (inftyHom k)).extend_unique (AlgHom.ext fun a ↦ ?_)
      refine (DFunLike.congr_fun e _).trans ((DFunLike.congr_fun g.infinity_comm a).trans ?_)
      refine congrArg (Y.inftyMap.app (overlapPt k)).toAlgHom ?_
      exact (congrArg (Y.infinity.map (inftyHom k)).toAlgHom (DFunLike.congr_fun e₁ a).symm).trans
        (DFunLike.congr_fun (α₁.naturality (inftyHom k)) a)
    · refine congrArg AffineTorsor.Hom.toAlgHom ((X.overlap.map (oneHom k)).extend_unique
        (e := Y.point.comp (α.app (onePoint k)) fun _ ↦ rfl) (e' := X.point)
        (AlgHom.ext fun a ↦ ?_))
      exact (congrArg Y.point.toAlgHom
        ((DFunLike.congr_fun (α.naturality (oneHom k)) a).symm.trans
          (congrArg (Y.overlap.map (oneHom k)).toAlgHom (DFunLike.congr_fun e a)))).trans
        (DFunLike.congr_fun g.point_comm a)

omit [CharZero k] [Algebra ℚ R] in
/-- The trivial rigidified family. -/
theorem nonempty : Nonempty (RigidifiedFamily k H R) :=
  ⟨{ zero := TorsorFamily.constant H R _
     infinity := TorsorFamily.constant H R _
     overlap := TorsorFamily.constant H R _
     zeroMap := ⟨fun _ ↦ .id _, fun _ ↦ (AlgHom.comp_id _).trans (AlgHom.id_comp _).symm⟩
     inftyMap := ⟨fun _ ↦ .id _, fun _ ↦ (AlgHom.comp_id _).trans (AlgHom.id_comp _).symm⟩
     point := (existsUnique_constantMap H (Algebra.TensorProduct.rid k k R).toAlgHom).choose }⟩

/-- **Rigidified families are trivial**: one exists and there is exactly one map between any
two. -/
theorem nonempty_and_existsUnique_hom :
    Nonempty (RigidifiedFamily k H R) ∧
      ∀ X Y : RigidifiedFamily k H R, ∃! _α : X ⟶ Y, True := by
  refine ⟨nonempty, fun X Y ↦ ?_⟩
  obtain ⟨g, -, hg⟩ := X.connection.existsUnique_hom Y.connection
  obtain ⟨α, -⟩ := toConnection.map_surjective (X := X) (Y := Y) g
  exact ⟨α, trivial, fun β _ ↦ toConnection.map_injective
    ((hg (toConnection.map β) trivial).trans (hg (toConnection.map α) trivial).symm)⟩

end RigidifiedFamily

end LanglandsStatement.ProjectiveLine

end
