import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bundles
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Coproducts of points of the gerbe over the stack of bundles

For a group of finite type and a smooth projective curve, any two points of the gerbe of square
roots of a line on the stack of bundles have a coproduct; its algebra is of finite type when
theirs are.  This is the affineness of the diagonal of the gerbe, with the finiteness that fibre
products of smooth charts need.

## Main results

* `LanglandsStatement.exists_coproduct_squareRootGerbe_bunStack`: the coproduct.
* `LanglandsStatement.exists_smooth_coproduct_squareRootGerbe_bunStack`: smooth fibre products
  with charts that lift along square-zero thickenings.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- **Coproducts of points of the gerbe over the stack of bundles**, of finite type when the two
points are. -/
theorem exists_coproduct_squareRootGerbe_bunStack
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    (a b : (squareRootGerbe L).obj) :
    ∃ (c : (squareRootGerbe L).obj) (m : a ⟶ c) (n : b ⟶ c),
      (∀ {y : (squareRootGerbe L).obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y,
        m ≫ t = f ∧ n ≫ t = g) ∧
      (Algebra.FiniteType k ((squareRootGerbe L).p.obj a) →
        Algebra.FiniteType k ((squareRootGerbe L).p.obj b) →
        Algebra.FiniteType k ((squareRootGerbe L).p.obj c)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨c₀, m₀, n₀, huniv, hft⟩ := BunPoint.exists_coproduct a.point b.point
  obtain ⟨c, m, n, hc, π, hπ, -, -⟩ :=
    SquareRootPoint.exists_coproduct a b m₀ n₀ fun f g => huniv f g
  refine ⟨c, m, n, hc, fun ha hb => ?_⟩
  have : Algebra.FiniteType k a.point.algebra := ha
  have : Algebra.FiniteType k b.point.algebra := hb
  let X := bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
  have h₀ : Algebra.FiniteType k (X.p.obj c₀) := BunPoint.finiteType_of_productMap hft
  have key := (RingHom.Finite.finiteType hπ).comp (RingHom.finiteType_algebraMap.2 h₀)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at key
  exact RingHom.finiteType_algebraMap.1 key

/-- **Fibre products with charts.** A point with smooth algebra that lifts along square-zero
thickenings has with every point with smooth algebra a coproduct with smooth algebra, smooth over
that of the other point. -/
theorem exists_smooth_coproduct_squareRootGerbe_bunStack
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))
    {a : (squareRootGerbe L).obj} (ha : (squareRootGerbe L).HasInfinitesimalLifting a)
    (b : (squareRootGerbe L).obj) [Algebra.Smooth k ((squareRootGerbe L).p.obj a)]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj b)] :
    ∃ (c : (squareRootGerbe L).obj) (m : a ⟶ c) (n : b ⟶ c),
      (∀ {y : (squareRootGerbe L).obj} (f : a ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y,
        m ≫ t = f ∧ n ≫ t = g) ∧
      ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj c) := by
  obtain ⟨c, m, n, huniv, hft⟩ := exists_coproduct_squareRootGerbe_bunStack L a b
  have hc : Algebra.FiniteType k ((squareRootGerbe L).p.obj c) := hft inferInstance inferInstance
  let Rb := (squareRootGerbe L).p.obj b
  let Rc := (squareRootGerbe L).p.obj c
  let _ : Algebra Rb Rc := ((squareRootGerbe L).p.map n).hom.toRingHom.toAlgebra
  have : IsScalarTower k Rb Rc :=
    IsScalarTower.of_algebraMap_eq fun r => (((squareRootGerbe L).p.map n).hom.commutes r).symm
  have : Algebra.FormallySmooth Rb Rc :=
    ClassicalPrestack.formallySmooth_of_coproduct ha m n fun _ f g => huniv f g
  have : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing k Rb
  have : Algebra.FiniteType Rb Rc := Algebra.FiniteType.of_restrictScalars_finiteType k Rb Rc
  have : Algebra.FinitePresentation Rb Rc := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have : Algebra.Smooth Rb Rc := ⟨inferInstance, inferInstance⟩
  exact ⟨c, m, n, huniv, RingHom.smooth_algebraMap.2 this, Algebra.Smooth.comp k Rb Rc⟩

end LanglandsStatement

end
