/-
Restriction of families of torsors along changes of coordinate.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.FromFamily

/-!
# Changes of coordinate

A change of coordinate gives each point of one class the coordinate of a point of another, moved
only by nilpotents along maps: the inclusion of the overlap in a chart, or `t ↦ 1/t`. Families
restrict along it, and their connections obey the chain rule.

## Main definitions

* `DerivedGeometry.DeRhamLine.LinePoint.CoordinateChange`, with its functor
* `LanglandsStatement.ProjectiveLine.TorsorFamily.restrict`

## Main results

* `LanglandsStatement.ProjectiveLine.TorsorFamily.chartDeriv_restrict`: the chain rule.
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra RightComodule
open scoped TensorProduct

universe u

namespace DerivedGeometry.DeRhamLine.LinePoint

variable {k : Type u} [CommRing k]

/-- A new coordinate for each point of `E'`, giving points of `E`. -/
structure CoordinateChange (E' E : ObjectProperty (LinePoint k)) : Type (u + 1) where
  /-- The coordinate. -/
  coordinate : ∀ z : E'.FullSubcategory, z.obj.alg
  /-- It gives points of `E`. -/
  mem : ∀ z, E ⟨z.obj.alg, coordinate z⟩
  /-- Maps move it by nilpotents. -/
  isNilpotent : ∀ {z w : E'.FullSubcategory} (f : z ⟶ w),
    IsNilpotent (f.hom.toAlgHom (coordinate z) - coordinate w)

namespace CoordinateChange

variable {E' E : ObjectProperty (LinePoint k)} (φ : CoordinateChange E' E)

/-- The functor of a change of coordinate. -/
def functor : E'.FullSubcategory ⥤ E.FullSubcategory where
  obj z := ⟨⟨z.obj.alg, φ.coordinate z⟩, φ.mem z⟩
  map {z w} f := ObjectProperty.homMk ⟨f.hom.toAlgHom, by
    rw [coord_alg ⟨z.obj.alg, φ.coordinate z⟩, coord_alg ⟨w.obj.alg, φ.coordinate w⟩]
    exact φ.isNilpotent f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end CoordinateChange

end DerivedGeometry.DeRhamLine.LinePoint

namespace LanglandsStatement.ProjectiveLine.TorsorFamily

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {E' E : ObjectProperty (LinePoint k)}

/-- **Restriction of families along a change of coordinate.** -/
def restrict (φ : CoordinateChange E' E) : TorsorFamily H R E ⥤ TorsorFamily H R E' where
  obj S :=
    { torsor := fun z ↦ S.torsor (φ.functor.obj z)
      isLocallyTrivial := fun z ↦ S.isLocallyTrivial (φ.functor.obj z)
      map := fun f ↦ S.map (φ.functor.map f)
      map_id := fun z ↦ S.map_id (φ.functor.obj z)
      map_comp := fun f g ↦ S.map_comp (φ.functor.map f) (φ.functor.map g) }
  map α := ⟨fun z ↦ α.app (φ.functor.obj z), fun f ↦ α.naturality (φ.functor.map f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable [CharZero k] [Algebra ℚ R] {τ τ' : LinePoint k} (hτ : IsChartPoint E τ)
  (hτ' : IsChartPoint E' τ') (φ : CoordinateChange E' E) (S : TorsorFamily H R E)

/-- **The chain rule.** Along a map to the restriction the connection of a family becomes the
connection of the restriction, times the derivative of the new coordinate. -/
theorem chartDeriv_restrict (f : chartPt hτ ⟶ φ.functor.obj (chartPt hτ'))
    (hf : f.hom.toAlgHom τ.pt = φ.coordinate (chartPt hτ')) (a : (S.torsor (chartPt hτ)).A) :
    ((restrict φ).obj S).chartDeriv hτ' ((S.map f).toAlgHom a) =
      algebraMap (R ⊗[k] (φ.functor.obj (chartPt hτ')).obj.alg)
          (S.torsor (φ.functor.obj (chartPt hτ'))).A
          (1 ⊗ₜ ChartConnection.coordDeriv hτ' (φ.coordinate (chartPt hτ'))) *
        (S.map f).toAlgHom (S.chartDeriv hτ a) := by
  refine (((restrict φ).obj S).eq_deriv_of_shift hτ' ?_).symm
  let w := thickPt hτ' (chartPt hτ') 2
  let p : τ' ⟶ w.obj := toThickening τ' 2
  let p' : τ' ⟶ w.obj := ChartConnection.pointHom hτ' w
  let ε : w.obj.alg := Thickening.eps k τ'.alg 2
  have hε : ε ^ 2 = 0 := Thickening.eps_pow
  have hp : p'.toAlgHom τ'.pt - p.toAlgHom τ'.pt = ε := by
    rw [ChartConnection.pointHom_pt]
    exact (congrArg (· - _) (pt_thickening τ' 2)).trans (add_sub_cancel_left _ _)
  let c := φ.coordinate (chartPt hτ')
  let i := φ.functor.map (inclHom hτ' (chartPt hτ') 2)
  let s := φ.functor.map (shiftHom hτ' 2)
  have hshift : p'.toAlgHom c - p.toAlgHom c =
      ε * p.toAlgHom (ChartConnection.coordDeriv hτ' c) := by
    rw [hτ'.eq_taylor (ChartConnection.coordDeriv_pt hτ') p p' c, hp, taylor_apply _ hε,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [dividedPow]
  have he : ((f ≫ s).hom.toAlgHom τ.pt - (f ≫ i).hom.toAlgHom τ.pt) ^ 2 = 0 := by
    show (p'.toAlgHom (f.hom.toAlgHom τ.pt) - p.toAlgHom (f.hom.toAlgHom τ.pt) : w.obj.alg) ^ 2 = 0
    rw [hf, hshift]
    exact (mul_pow ε _ 2).trans ((congrArg (· * _) hε).trans (zero_mul _))
  let e : R ⊗[k] (φ.functor.obj w).obj.alg :=
    1 ⊗ₜ ((f ≫ s).hom.toAlgHom τ.pt - (f ≫ i).hom.toAlgHom τ.pt)
  have hek : e = valuesEps R τ' 2 * valuesMap R p (1 ⊗ₜ ChartConnection.coordDeriv hτ' c) := by
    show (1 : R) ⊗ₜ[k] (p'.toAlgHom (f.hom.toAlgHom τ.pt) -
      p.toAlgHom (f.hom.toAlgHom τ.pt) : w.obj.alg) = (1 : R) ⊗ₜ[k] ε * _
    rw [hf, hshift, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have he2 : e ^ 2 = 0 :=
    ((Algebra.TensorProduct.tmul_pow (R := k) (1 : R) _ 2).trans
      (congrArg (((1 : R) ^ 2) ⊗ₜ[k] ·) he)).trans (TensorProduct.tmul_zero _ _)
  refine ((S.map_comp_apply f s a).trans (S.map_eq_taylor hτ (f ≫ i) (f ≫ s) a)).trans ?_
  refine (taylor_apply _ he2 _ a).trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [dividedPow, pow_zero, pow_one, Nat.factorial, Nat.cast_one, inv_one, map_one,
    one_mul, mul_one, one_smul, Module.End.one_apply]
  refine congrArg₂ (· + ·) (S.map_comp_apply f i a).symm ?_
  show e • (S.map (f ≫ i)).toAlgHom (S.chartDeriv hτ a) = _
  let A : R ⊗[k] (φ.functor.obj w).obj.alg →+* (S.torsor (φ.functor.obj w)).A := algebraMap _ _
  refine ((Algebra.smul_def e _).trans
    (congrArg (fun x : R ⊗[k] (φ.functor.obj w).obj.alg ↦
      A x * (S.map (f ≫ i)).toAlgHom (S.chartDeriv hτ a)) hek)).trans ?_
  refine ((congrArg (· * _) (map_mul A _ _)).trans (mul_assoc _ _ _)).trans ?_
  refine Eq.trans (congrArg (A (valuesEps R τ' 2) * ·) ?_) (Algebra.smul_def _ _).symm
  refine (Eq.trans ?_ (map_mul (S.map i).toAlgHom _ _).symm)
  exact (congrArg₂ (· * ·) ((S.map i).map_algebraMap _) (S.map_comp_apply f i _)).symm

end LanglandsStatement.ProjectiveLine.TorsorFamily

end
