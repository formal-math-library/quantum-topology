/-
Families of torsors over the classical points and torsors with connection on a chart.
-/
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Transport
import Mathlib.Algebra.DualNumber

/-!
# Families of torsors and torsors with connection

For an algebra `R` and a class of points of the de Rham prestack of the line, a family gives a
locally trivial torsor over `R ⊗ z.alg` for each point `z`, functorially: the sections of the
classifying stack over the points, valued in `R`-algebras. For a chart point `τ`, a torsor with
connection on the chart is one over `R ⊗ τ.alg` with an equivariant derivation that kills `R` and
takes the coordinate to one.

## Main definitions

* `LanglandsStatement.ProjectiveLine.TorsorFamily`, with its category structure and
  `LanglandsStatement.ProjectiveLine.TorsorFamily.toSection`
* `LanglandsStatement.ProjectiveLine.ChartConnection`, with its category structure

## Main results

* `LanglandsStatement.ProjectiveLine.ChartConnection.deriv_algebraMap`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra

/-- A derivation of `A` as a derivation of `R ⊗ A` killing `R`. -/
def baseDerivation {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R] {A : Type u}
    [CommRing A] [Algebra k A] (D : Derivation k A A) : Derivation k (R ⊗[k] A) (R ⊗[k] A) :=
  Derivation.mk' ((D : A →ₗ[k] A).lTensor R) fun x y ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, smul_eq_mul, mul_add] at hx hx' ⊢; rw [hx, hx']; ring
    | tmul r a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, smul_eq_mul, add_mul] at hy hy' ⊢; rw [hy, hy']; ring
      | tmul r' a' =>
        simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add]
        rw [mul_comm r' r]

/-- The value on a pure tensor. -/
@[simp]
theorem baseDerivation_tmul {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
    {A : Type u} [CommRing A] [Algebra k A] (D : Derivation k A A) (r : R) (a : A) :
    baseDerivation R D (r ⊗ₜ a) = r ⊗ₜ D a :=
  rfl

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- A family of locally trivial torsors over the values in `R` of the points in `E`. -/
structure TorsorFamily (E : ObjectProperty (LinePoint k)) : Type (u + 1) where
  /-- The torsor at a point. -/
  torsor : ∀ z : E.FullSubcategory, AffineTorsor k H (R ⊗[k] z.obj.alg)
  /-- It is locally trivial. -/
  isLocallyTrivial : ∀ z, (torsor z).IsLocallyTrivial
  /-- The map along a map of points. -/
  map : ∀ {z w : E.FullSubcategory} (f : z ⟶ w),
    AffineTorsor.Hom (valuesMap R f.hom) (torsor z) (torsor w)
  /-- Identities. -/
  map_id : ∀ z, (map (𝟙 z)).toAlgHom = AlgHom.id k (torsor z).A
  /-- Composites. -/
  map_comp : ∀ {z w v : E.FullSubcategory} (f : z ⟶ w) (g : w ⟶ v),
    (map (f ≫ g)).toAlgHom = (map g).toAlgHom.comp (map f).toAlgHom

/-- A torsor with connection on the chart of a chart point. -/
structure ChartConnection (τ : LinePoint k) : Type (u + 1) where
  /-- The torsor. -/
  torsor : AffineTorsor k H (R ⊗[k] τ.alg)
  /-- It is locally trivial. -/
  isLocallyTrivial : torsor.IsLocallyTrivial
  /-- The connection. -/
  deriv : Derivation k torsor.A torsor.A
  /-- It is equivariant. -/
  equivariant : torsor.coaction.IsEquivariant torsor.coaction deriv.toLinearMap
  /-- It kills the base. -/
  deriv_scalar : ∀ r : R, deriv (algebraMap (R ⊗[k] τ.alg) torsor.A (r ⊗ₜ 1)) = 0
  /-- It takes the coordinate to one. -/
  deriv_coord : deriv (algebraMap (R ⊗[k] τ.alg) torsor.A (1 ⊗ₜ τ.pt)) = 1

variable {H R}

namespace TorsorFamily

variable {E : ObjectProperty (LinePoint k)}

/-- A map of families. -/
@[ext]
structure Hom (S S' : TorsorFamily H R E) where
  /-- The map at a point. -/
  app : ∀ z, AffineTorsor.Hom (AlgHom.id k (R ⊗[k] z.obj.alg)) (S.torsor z) (S'.torsor z)
  /-- Naturality. -/
  naturality : ∀ {z w : E.FullSubcategory} (f : z ⟶ w),
    (S'.map f).toAlgHom.comp (app z).toAlgHom = (app w).toAlgHom.comp (S.map f).toAlgHom

instance category : Category (TorsorFamily H R E) where
  Hom := Hom
  id S := ⟨fun z ↦ .id (S.torsor z), fun _ ↦ (AlgHom.comp_id _).trans (AlgHom.id_comp _).symm⟩
  comp α β := ⟨fun z ↦ (β.app z).comp (α.app z) fun _ ↦ rfl, fun {z w} f ↦
    AlgHom.ext fun a ↦ (DFunLike.congr_fun (β.naturality f) ((α.app z).toAlgHom a)).trans
      (congrArg (β.app w).toAlgHom (DFunLike.congr_fun (α.naturality f) a))⟩
  id_comp _ := Hom.ext (funext fun _ ↦ AffineTorsor.Hom.ext (AlgHom.comp_id _))
  comp_id _ := Hom.ext (funext fun _ ↦ AffineTorsor.Hom.ext (AlgHom.id_comp _))
  assoc _ _ _ := Hom.ext (funext fun _ ↦ AffineTorsor.Hom.ext (AlgHom.comp_assoc _ _ _).symm)

/-- Maps of families are equal when their maps of algebras are. -/
theorem hom_ext {S S' : TorsorFamily H R E} {α β : S ⟶ S'}
    (h : ∀ z, (α.app z).toAlgHom = (β.app z).toAlgHom) : α = β :=
  Hom.ext (funext fun z ↦ AffineTorsor.Hom.ext (h z))

/-- The functor of a family to the torsors, over the functor of values. -/
def toSectionObj (S : TorsorFamily H R E) : E.FullSubcategory ⥤ LocallyTrivialTorsor k H where
  obj z := ⟨(values R).obj z.obj, S.torsor z, S.isLocallyTrivial z⟩
  map f := ⟨(values R).map f.hom, S.map f⟩
  map_id z := LocallyTrivialTorsor.Hom.ext ((values R).map_id z.obj) (S.map_id z)
  map_comp f g := LocallyTrivialTorsor.Hom.ext ((values R).map_comp f.hom g.hom) (S.map_comp f g)

/-- The families as functors to the torsors. -/
def toSection : TorsorFamily H R E ⥤ E.FullSubcategory ⥤ LocallyTrivialTorsor k H where
  obj S := S.toSectionObj
  map α :=
    { app := fun z ↦ ⟨𝟙 ((values R).obj z.obj), α.app z⟩
      naturality := fun _ _ f ↦ LocallyTrivialTorsor.Hom.ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) (α.naturality f).symm }
  map_id _ := rfl
  map_comp _ _ := NatTrans.ext (funext fun _ ↦
    LocallyTrivialTorsor.Hom.ext (Category.id_comp _).symm rfl)

end TorsorFamily

namespace ChartConnection

variable {τ : LinePoint k}

/-- A map of torsors with connection. -/
@[ext]
structure Hom (P Q : ChartConnection H R τ) where
  /-- The map of torsors. -/
  map : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] τ.alg)) P.torsor Q.torsor
  /-- It is horizontal. -/
  map_deriv : ∀ a, map.toAlgHom (P.deriv a) = Q.deriv (map.toAlgHom a)

instance category : Category (ChartConnection H R τ) where
  Hom := Hom
  id P := ⟨.id P.torsor, fun _ ↦ rfl⟩
  comp α β := ⟨β.map.comp α.map fun _ ↦ rfl, fun a ↦
    (congrArg β.map.toAlgHom (α.map_deriv a)).trans (β.map_deriv _)⟩
  id_comp _ := Hom.ext (AffineTorsor.Hom.ext (AlgHom.comp_id _))
  comp_id _ := Hom.ext (AffineTorsor.Hom.ext (AlgHom.id_comp _))
  assoc _ _ _ := Hom.ext (AffineTorsor.Hom.ext (AlgHom.comp_assoc _ _ _).symm)

/-- On the base the connection is the derivative in the coordinate. -/
theorem deriv_algebraMap {E : ObjectProperty (LinePoint k)} (hτ : IsChartPoint E τ)
    {D : Derivation k τ.alg τ.alg} (hD : D τ.pt = 1) (P : ChartConnection H R τ)
    (x : R ⊗[k] τ.alg) :
    P.deriv (algebraMap _ P.torsor.A x) = algebraMap _ P.torsor.A (baseDerivation R D x) := by
  let ι : τ.alg →ₐ[k] P.torsor.A :=
    (IsScalarTower.toAlgHom k (R ⊗[k] τ.alg) P.torsor.A).comp Algebra.TensorProduct.includeRight
  -- the difference, as two maps to the dual numbers
  let d : τ.alg → P.torsor.A := fun b ↦ P.deriv (ι b) - ι (D b)
  have hmul : ∀ a b, d (a * b) = ι a * d b + ι b * d a := fun a b ↦ by
    simp only [d, map_mul, Derivation.leibniz, smul_eq_mul, map_add]
    ring
  let q : τ.alg →ₐ[k] DualNumber P.torsor.A :=
    AlgHom.ofLinearMap
      { toFun := fun b ↦ TrivSqZeroExt.inl (ι b) + TrivSqZeroExt.inr (d b)
        map_add' := fun a b ↦ by ext <;> simp [d]; abel
        map_smul' := fun c a ↦ by ext <;> simp [d, smul_sub] }
      (by ext <;> simp [d])
      fun a b ↦ by ext <;> simp [hmul, mul_comm]
  let q₀ : τ.alg →ₐ[k] DualNumber P.torsor.A :=
    AlgHom.ofLinearMap
      { toFun := fun b ↦ TrivSqZeroExt.inl (ι b)
        map_add' := fun a b ↦ by ext <;> simp
        map_smul' := fun c a ↦ by ext <;> simp }
      (by ext <;> simp) fun a b ↦ by ext <;> simp
  let w : LinePoint k := ⟨CommAlgCat.of k (DualNumber P.torsor.A), q₀ τ.pt⟩
  have hd : d τ.pt = 0 := by
    show P.deriv (algebraMap _ _ (1 ⊗ₜ τ.pt)) - ι (D τ.pt) = 0
    rw [P.deriv_coord, hD, map_one, sub_self]
  have hq : q τ.pt = q₀ τ.pt := by
    show TrivSqZeroExt.inl (ι τ.pt) + TrivSqZeroExt.inr (d τ.pt) = TrivSqZeroExt.inl (ι τ.pt)
    rw [hd, TrivSqZeroExt.inr_zero, add_zero]
  let f₀ : τ ⟶ w := ⟨q₀, by rw [coord_alg, coord_alg, sub_self]; exact .zero⟩
  let f : τ ⟶ w := ⟨q, by rw [coord_alg, coord_alg, hq, sub_self]; exact .zero⟩
  have hff : q = q₀ := congrArg LinePoint.Hom.toAlgHom (hτ.hom_ext (f := f) (g := f₀) hq)
  have hd0 : ∀ b, d b = 0 := fun b ↦ by
    have := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hff b)
    simpa [q, q₀] using this
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r b =>
    have hb : P.deriv (algebraMap (R ⊗[k] τ.alg) P.torsor.A (1 ⊗ₜ b)) =
        algebraMap (R ⊗[k] τ.alg) P.torsor.A (1 ⊗ₜ D b) :=
      sub_eq_zero.1 (hd0 b)
    rw [baseDerivation_tmul, show r ⊗ₜ[k] b = (r ⊗ₜ[k] (1 : τ.alg)) * (1 ⊗ₜ b) by simp,
      show r ⊗ₜ[k] D b = (r ⊗ₜ[k] (1 : τ.alg)) * (1 ⊗ₜ D b) by simp]
    refine (congrArg P.deriv (map_mul (algebraMap (R ⊗[k] τ.alg) P.torsor.A) _ _)).trans ?_
    refine (P.deriv.leibniz _ _).trans ?_
    rw [map_mul, P.deriv_scalar r, hb, smul_zero, add_zero, smul_eq_mul]

end ChartConnection

end LanglandsStatement.ProjectiveLine

end
