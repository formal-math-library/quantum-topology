/-
Families over the classical points are torsors with connection on the chart.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.FromFamily

/-!
# Families of torsors are torsors with connection

The family of a torsor with connection has it as its connection, and a family is the family of
its connection: sections of the classifying stack over the classical points of a chart, valued
in `R`-algebras, are the torsors on the chart over `R` with connection.

## Main definitions

* `LanglandsStatement.ProjectiveLine.ChartConnection.familyEquivalence`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra RightComodule
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

namespace ChartConnection

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}

/-- A horizontal map of torsors over the identity is an isomorphism. -/
def isoOfHom {P Q : ChartConnection H R τ} (φ : P ⟶ Q) : P ≅ Q where
  hom := φ
  inv := ⟨φ.map.inv fun _ ↦ rfl, fun a ↦ (φ.map.bijective fun _ ↦ rfl).1 <|
    (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) φ.map (Q.deriv a)).trans
      ((congrArg Q.deriv (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) φ.map a)).symm.trans
        (φ.map_deriv _).symm)⟩
  hom_inv_id := Hom.ext <| AffineTorsor.Hom.ext <|
    AlgHom.ext (AffineTorsor.Hom.inv_apply_apply (fun _ ↦ rfl) φ.map)
  inv_hom_id := Hom.ext <| AffineTorsor.Hom.ext <|
    AlgHom.ext (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) φ.map)

end ChartConnection

namespace TorsorFamily

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {E : ObjectProperty (LinePoint k)}

/-- A map of families is an isomorphism. -/
def isoOfHom {S S' : TorsorFamily H R E} (α : S ⟶ S') : S ≅ S' where
  hom := α
  inv := ⟨fun z ↦ (α.app z).inv fun _ ↦ rfl, fun {z w} f ↦ AlgHom.ext fun a ↦ by
    refine ((α.app w).bijective fun _ ↦ rfl).1 ?_
    exact (DFunLike.congr_fun (α.naturality f) _).symm.trans
      ((congrArg (S'.map f).toAlgHom (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) (α.app z) a)).trans
        (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) (α.app w) _).symm)⟩
  hom_inv_id := hom_ext fun z ↦ AlgHom.ext (AffineTorsor.Hom.inv_apply_apply (fun _ ↦ rfl) (α.app z))
  inv_hom_id := hom_ext fun z ↦ AlgHom.ext (AffineTorsor.Hom.apply_inv_apply (fun _ ↦ rfl) (α.app z))

end TorsorFamily

namespace ChartConnection

open TorsorFamily

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra ℚ R]
  {E : ObjectProperty (LinePoint k)} {τ : LinePoint k} (hτ : IsChartPoint E τ)

/-- The map from a torsor to the value of its family at the chart point. -/
def toChartValue (P : ChartConnection H R τ) :
    AffineTorsor.Hom (AlgHom.id k (R ⊗[k] τ.alg)) P.torsor
      ((P.familyObj hτ).torsor (chartPt hτ)) where
  toAlgHom := (P.torsor.baseChangeHom (valuesMap R (pointHom hτ (chartPt hτ)))).toAlgHom
  isEquivariant := (P.torsor.baseChangeHom (valuesMap R (pointHom hτ (chartPt hτ)))).isEquivariant
  map_algebraMap x := by
    have h : pointHom hτ (chartPt hτ) = 𝟙 τ := hτ.hom_ext (pointHom_pt hτ (chartPt hτ))
    refine ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ (chartPt hτ)))).map_algebraMap
      x).trans ?_
    exact congrArg (algebraMap _ ((P.familyObj hτ).torsor (chartPt hτ)).A)
      ((congrArg (valuesMap R · x) h).trans (valuesMap_id τ x))

/-- It is horizontal for the connection of the family. -/
theorem toChartValue_deriv (P : ChartConnection H R τ) (a : P.torsor.A) :
    (P.toChartValue hτ).toAlgHom (P.deriv a) =
      (P.familyObj hτ).chartDeriv hτ ((P.toChartValue hτ).toAlgHom a) := by
  refine (P.familyObj hτ).eq_deriv_of_shift hτ ?_
  let w := thickPt hτ (chartPt hτ) 2
  let bw := P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))
  let d := (P.deriv : P.torsor.A →ₗ[k] P.torsor.A)
  let ε' : R ⊗[k] w.obj.alg := valuesEps R τ 2
  have hε : ε' ^ 2 = 0 := (sq ε').trans valuesEps_sq
  have h0 : displacement R (shiftHom hτ 2).hom = 0 := by
    show (1 : R) ⊗ₜ[k] ((pointHom hτ w).toAlgHom τ.pt - w.obj.pt) = 0
    rw [pointHom_pt, sub_self, TensorProduct.tmul_zero]
  have h1 : displacement R (inclHom hτ (chartPt hτ) 2).hom = -ε' := by
    show (1 : R) ⊗ₜ[k] ((toThickening τ 2).toAlgHom τ.pt - (τ.thickening 2).pt) = _
    have h : ((toThickening τ 2).toAlgHom τ.pt - (τ.thickening 2).pt : (τ.thickening 2).alg) =
        -(show (τ.thickening 2).alg from Thickening.eps k τ.alg 2) :=
      (congrArg (_ - ·) (pt_thickening τ 2)).trans (sub_add_cancel_left _ _)
    exact (congrArg ((1 : R) ⊗ₜ[k] ·) h).trans (TensorProduct.tmul_neg (R := k) (1 : R) _)
  let G : P.torsor.A →ₗ[k] (P.torsor.baseChange (valuesMap R (pointHom hτ w))).A :=
    ((P.familyObj hτ).map (inclHom hτ (chartPt hτ) 2)).toAlgHom.toLinearMap ∘ₗ
      (P.toChartValue hτ).toAlgHom.toLinearMap
  have hG : G = taylor d (-ε') bw.toAlgHom.toLinearMap := LinearMap.ext fun b ↦ by
    rw [← h1]
    exact P.familyObj_map_apply hτ (inclHom hτ (chartPt hτ) 2) b
  have hs : ((P.familyObj hτ).map (shiftHom hτ 2)).toAlgHom ((P.toChartValue hτ).toAlgHom a) =
      bw.toAlgHom a := by
    refine (P.familyObj_map_apply hτ (shiftHom hτ 2) a).trans ?_
    rw [h0, taylor_zero]
    rfl
  have hnil : IsNilpotent ε' := ⟨2, hε⟩
  have hb : bw.toAlgHom.toLinearMap = taylor d ε' G := by
    refine Eq.symm ((congrArg (taylor d ε') hG).trans
      ((taylor_taylor d hnil.neg hnil bw.toAlgHom.toLinearMap).trans ?_))
    rw [neg_add_cancel, taylor_zero]
  refine hs.trans ((LinearMap.congr_fun hb a).trans ?_)
  refine (taylor_apply d hε G a).trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [dividedPow, pow_zero, pow_one, Nat.factorial, Nat.cast_one, inv_one, map_one, one_mul,
    mul_one, one_smul, Module.End.one_apply]
  rfl

/-- The torsor with connection is that of its family. -/
def unitApp (P : ChartConnection H R τ) : P ≅ (fromFamily hτ).obj ((toFamily hτ).obj P) :=
  isoOfHom ⟨P.toChartValue hτ, P.toChartValue_deriv hτ⟩

/-- The map from the family of the connection of a family to it. -/
def counitHom (S : TorsorFamily H R E) :
    (toFamily hτ).obj ((fromFamily hτ).obj S) ⟶ S where
  app z := ((((fromFamily hτ).obj S).torsor.baseChangeHom
      (valuesMap R (pointHom hτ z))).existsUnique_extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (S.map (ObjectProperty.homMk (pointHom hτ z) : chartPt hτ ⟶ z))).choose
  naturality {z w} f := by
    let P := (fromFamily hτ).obj S
    have happ : ∀ (v : E.FullSubcategory) (a : (S.torsor (chartPt hτ)).A),
        ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ v))).existsUnique_extend
            (χ := AlgHom.id k _) (fun _ ↦ rfl)
            (S.map (ObjectProperty.homMk (pointHom hτ v) : chartPt hτ ⟶ v))).choose.toAlgHom
          ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ v))).toAlgHom a) =
        (S.map (ObjectProperty.homMk (pointHom hτ v) : chartPt hτ ⟶ v)).toAlgHom a := fun v a ↦
      DFunLike.congr_fun ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ v))).existsUnique_extend
        (χ := AlgHom.id k _) (fun _ ↦ rfl)
        (S.map (ObjectProperty.homMk (pointHom hτ v) : chartPt hτ ⟶ v))).choose_spec.1 a
    refine congrArg AffineTorsor.Hom.toAlgHom
      ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).extend_unique
        (e := (S.map f).comp
          ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ z))).existsUnique_extend
            (χ := AlgHom.id k _) (fun _ ↦ rfl)
            (S.map (ObjectProperty.homMk (pointHom hτ z) : chartPt hτ ⟶ z))).choose
          (χ := valuesMap R f.hom) fun _ ↦ rfl)
        (e' := ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).existsUnique_extend
            (χ := AlgHom.id k _) (fun _ ↦ rfl)
            (S.map (ObjectProperty.homMk (pointHom hτ w) : chartPt hτ ⟶ w))).choose.comp
          ((P.familyObj hτ).map f) (χ := valuesMap R f.hom) fun _ ↦ rfl) (AlgHom.ext fun a ↦ ?_))
    refine (congrArg (S.map f).toAlgHom (happ z a)).trans (Eq.trans ?_
      (congrArg _ (P.familyObj_map_apply hτ f a)).symm)
    refine Eq.trans ?_ (LinearMap.congr_fun (AffineTorsor.Hom.map_taylor_toLinearMap
      ((P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).existsUnique_extend
        (χ := AlgHom.id k _) (fun _ ↦ rfl)
        (S.map (ObjectProperty.homMk (pointHom hτ w) : chartPt hτ ⟶ w))).choose
      (P.deriv : P.torsor.A →ₗ[k] P.torsor.A)
      (P.torsor.baseChangeHom (valuesMap R (pointHom hτ w))).toAlgHom.toLinearMap
      (isNilpotent_displacement f.hom)) a).symm
    refine (S.map_comp_apply _ _ _).trans ((S.map_eq_taylor hτ
      (ObjectProperty.homMk (pointHom hτ w)) (ObjectProperty.homMk (pointHom hτ z) ≫ f) a).trans ?_)
    rw [AlgHom.id_apply]
    have he : (1 : R) ⊗ₜ[k] ((ObjectProperty.homMk (pointHom hτ z) ≫ f :
          chartPt hτ ⟶ w).hom.toAlgHom τ.pt -
        (ObjectProperty.homMk (pointHom hτ w) : chartPt hτ ⟶ w).hom.toAlgHom τ.pt) =
          displacement R f.hom := by
      show (1 : R) ⊗ₜ[k] (f.hom.toAlgHom ((pointHom hτ z).toAlgHom τ.pt) -
        (pointHom hτ w).toAlgHom τ.pt) = _
      rw [pointHom_pt, pointHom_pt]
      rfl
    rw [he]
    exact congrArg (fun L : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor w).A ↦
      taylor (S.chartDeriv hτ : (S.torsor (chartPt hτ)).A →ₗ[k] (S.torsor (chartPt hτ)).A)
        (displacement R f.hom) L a) (LinearMap.ext (happ w)).symm

/-- Its value on the image of the chart. -/
theorem counitHom_app_apply (S : TorsorFamily H R E) (z : E.FullSubcategory)
    (a : (S.torsor (chartPt hτ)).A) :
    ((counitHom hτ S).app z).toAlgHom
        ((((fromFamily hτ).obj S).torsor.baseChangeHom
          (valuesMap R (pointHom hτ z))).toAlgHom a) =
      (S.map (ObjectProperty.homMk (pointHom hτ z) : chartPt hτ ⟶ z)).toAlgHom a :=
  DFunLike.congr_fun ((((fromFamily hτ).obj S).torsor.baseChangeHom
      (valuesMap R (pointHom hτ z))).existsUnique_extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (S.map (ObjectProperty.homMk (pointHom hτ z) : chartPt hτ ⟶ z))).choose_spec.1 a

/-- **Families over the points are torsors with connection on the chart.** -/
def familyEquivalence : ChartConnection H R τ ≌ TorsorFamily H R E :=
  CategoryTheory.Equivalence.mk (toFamily hτ) (fromFamily hτ)
    (NatIso.ofComponents (fun P ↦ P.unitApp hτ) fun {P Q} φ ↦ Hom.ext <| AffineTorsor.Hom.ext <|
      AlgHom.ext fun a ↦ by exact (familyMapApp_apply hτ φ (chartPt hτ) a).symm)
    (NatIso.ofComponents (fun S ↦ TorsorFamily.isoOfHom (counitHom hτ S)) fun {S S'} α ↦
      TorsorFamily.hom_ext fun z ↦ by
        exact congrArg AffineTorsor.Hom.toAlgHom
          ((((fromFamily hτ).obj S).torsor.baseChangeHom
            (valuesMap R (pointHom hτ z))).extend_unique
            (e := ((counitHom hτ S').app z).comp (familyMapApp hτ ((fromFamily hτ).map α) z)
              fun _ ↦ rfl)
            (e' := (α.app z).comp ((counitHom hτ S).app z) fun _ ↦ rfl) (AlgHom.ext fun a ↦
              (congrArg ((counitHom hτ S').app z).toAlgHom
                (familyMapApp_apply hτ ((fromFamily hτ).map α) z a)).trans
              ((counitHom_app_apply hτ S' z _).trans
                ((DFunLike.congr_fun (α.naturality _) a).trans
                  (congrArg (α.app z).toAlgHom (counitHom_app_apply hτ S z a).symm))))))

end ChartConnection

end LanglandsStatement.ProjectiveLine

end
