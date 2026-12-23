/-
Torsors with connection on the projective line, glued from its two charts.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.PuncturedPointTower

/-!
# Glued torsors with connection and their rigidifications

A glued torsor with connection consists of one on each of the two affine lines and one on the
overlap, with maps of torsors from the first two to the third.  As such a map exhibits its target
as the base change, the third is the restriction of each.  With `t` the coordinate at zero, the
coordinate at infinity is `1/t`, so its derivation is `-t²` times the derivation in `t`.  A
rigidification is a trivialisation of the fibre at `t = 1`.

## Main definitions

* `LanglandsStatement.ProjectiveLine.GluedConnection`, a category
* `LanglandsStatement.ProjectiveLine.RigidifiedConnection`, a category
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open scoped TensorProduct LaurentPolynomial Polynomial

universe u

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra

variable {k : Type u} [Field k]

variable (k) in
/-- The coordinate at infinity on the overlap is the inverse of the coordinate at zero. -/
def inftyPullback : (taut k).alg →ₐ[k] (puncturedTaut k).alg :=
  (Polynomial.aeval (LaurentPolynomial.T (-1)) : k[X] →ₐ[k] k[T;T⁻¹])

variable (k) in
/-- The evaluation at `t = 1`. -/
def evalAtOne : (puncturedTaut k).alg →ₐ[k] k :=
  ({ LaurentPolynomial.eval₂ (RingHom.id k) 1 with
      commutes' := fun r ↦ LaurentPolynomial.eval₂_C (RingHom.id k) 1 r } : k[T;T⁻¹] →ₐ[k] k)

variable (R : Type u) [CommRing R] [Algebra k R]

/-- The base of the overlap receives that of the chart at infinity. -/
abbrev inftyValues : R ⊗[k] (taut k).alg →ₐ[k] R ⊗[k] (puncturedTaut k).alg :=
  Algebra.TensorProduct.map (AlgHom.id k R) (inftyPullback k)

/-- The base of the overlap maps to `R` by evaluation at one. -/
def valuesAtOne : R ⊗[k] (puncturedTaut k).alg →ₐ[k] R :=
  (Algebra.TensorProduct.rid k k R).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k R) (evalAtOne k))

/-- The evaluation at one fixes `R`. -/
theorem valuesAtOne_includeLeft (r : R) : valuesAtOne R (r ⊗ₜ[k] (1 : (puncturedTaut k).alg)) = r := by
  simp [valuesAtOne]

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

variable {R H} in
/-- The coordinate among the functions on a torsor with connection. -/
def ChartConnection.coordinate {τ : LinePoint k} (P : ChartConnection H R τ) : P.torsor.A :=
  algebraMap (R ⊗[k] τ.alg) P.torsor.A (1 ⊗ₜ τ.pt)

variable (k) in
/-- A torsor with connection on each chart of the projective line and on their overlap, the
latter restricting the former. -/
structure GluedConnection : Type (u + 1) where
  /-- The one at zero. -/
  zero : ChartConnection H R (taut k)
  /-- The one at infinity. -/
  infinity : ChartConnection H R (taut k)
  /-- The one on the overlap. -/
  overlap : ChartConnection H R (puncturedTaut k)
  /-- The restriction of the one at zero. -/
  zeroMap : AffineTorsor.Hom (valuesMap R (tautToPunctured k)) zero.torsor overlap.torsor
  /-- It is horizontal. -/
  zeroMap_deriv : ∀ a, zeroMap.toAlgHom (zero.deriv a) = overlap.deriv (zeroMap.toAlgHom a)
  /-- The restriction of the one at infinity. -/
  inftyMap : AffineTorsor.Hom (inftyValues R) infinity.torsor overlap.torsor
  /-- It takes the derivation in `1/t` to `-t²` times that in `t`. -/
  inftyMap_deriv : ∀ a, inftyMap.toAlgHom (infinity.deriv a) =
    -(overlap.coordinate * (overlap.coordinate * overlap.deriv (inftyMap.toAlgHom a)))

variable (k) in
/-- A glued torsor with connection, trivialised at one. -/
structure RigidifiedConnection : Type (u + 1) extends GluedConnection k R H where
  /-- The trivialisation. -/
  point : AffineTorsor.Hom (valuesAtOne R) overlap.torsor (AffineTorsor.trivial k H R)

variable {R H}

namespace GluedConnection

/-- A map of glued torsors with connection. -/
@[ext]
structure Hom (X Y : GluedConnection k R H) where
  /-- The map at zero. -/
  zero : X.zero ⟶ Y.zero
  /-- The map at infinity. -/
  infinity : X.infinity ⟶ Y.infinity
  /-- The map on the overlap. -/
  overlap : X.overlap ⟶ Y.overlap
  /-- It restricts the map at zero. -/
  zero_comm : overlap.map.toAlgHom.comp X.zeroMap.toAlgHom =
    Y.zeroMap.toAlgHom.comp zero.map.toAlgHom
  /-- It restricts the map at infinity. -/
  infinity_comm : overlap.map.toAlgHom.comp X.inftyMap.toAlgHom =
    Y.inftyMap.toAlgHom.comp infinity.map.toAlgHom

instance category : Category (GluedConnection k R H) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, 𝟙 _, (AlgHom.id_comp _).trans (AlgHom.comp_id _).symm,
    (AlgHom.id_comp _).trans (AlgHom.comp_id _).symm⟩
  comp α β := ⟨α.zero ≫ β.zero, α.infinity ≫ β.infinity, α.overlap ≫ β.overlap,
    AlgHom.ext fun a ↦ (congrArg β.overlap.map.toAlgHom (DFunLike.congr_fun α.zero_comm a)).trans
      (DFunLike.congr_fun β.zero_comm _),
    AlgHom.ext fun a ↦
      (congrArg β.overlap.map.toAlgHom (DFunLike.congr_fun α.infinity_comm a)).trans
        (DFunLike.congr_fun β.infinity_comm _)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

end GluedConnection

namespace RigidifiedConnection

/-- A map of rigidified glued torsors with connection. -/
@[ext]
structure Hom (X Y : RigidifiedConnection k R H)
    extends GluedConnection.Hom X.toGluedConnection Y.toGluedConnection where
  /-- It keeps the trivialisation. -/
  point_comm : Y.point.toAlgHom.comp overlap.map.toAlgHom = X.point.toAlgHom

instance category : Category (RigidifiedConnection k R H) where
  Hom := Hom
  id X := ⟨𝟙 X.toGluedConnection, AlgHom.comp_id _⟩
  comp {X Y Z} α β :=
    ⟨CategoryStruct.comp (X := X.toGluedConnection) (Y := Y.toGluedConnection)
      (Z := Z.toGluedConnection) α.toHom β.toHom,
      AlgHom.ext fun a ↦ (DFunLike.congr_fun β.point_comm (α.overlap.map.toAlgHom a)).trans
        (DFunLike.congr_fun α.point_comm a)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

end RigidifiedConnection

end LanglandsStatement.ProjectiveLine

end
