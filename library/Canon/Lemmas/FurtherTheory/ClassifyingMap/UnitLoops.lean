import Canon.DerivedGeometry.ClassifyingStack
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Automorphisms of the trivial torsor of the multiplicative group

A point of an affine group over the ground ring gives an automorphism of the trivial torsor, a
loop in the classifying prestack.  For the multiplicative group the points are the invertible
numbers, and different numbers give different loops.

## Main definitions and results

* `FurtherTheory.torsorLoop p`: the loop of a point of the group.
* `FurtherTheory.scalarPoint a`: the point of the multiplicative group of an invertible number.
* `FurtherTheory.squareMap k`: the squaring of the multiplicative group, on functions.
* `FurtherTheory.torsorLoop_unitPoint_injective`
-/

universe u

open CategoryTheory Simplicial Opposite WithConv DerivedGeometry

noncomputable section

namespace FurtherTheory

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The trivial torsor over `k`, as a point of the quotient of the point. -/
abbrev torsorObject : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) :=
  ⟨CommAlgCat.of k k, PUnit.unit⟩

/-- The automorphism of the trivial torsor given by a point of the group, as a loop. -/
def torsorLoop (p : HopfAlgebra.Points k H k) : (classifyingPoints k H).left _⦋1⦌ :=
  ComposableArrows.mk₁ (⟨𝟙 _, p, rfl⟩ : torsorObject k H ⟶ torsorObject k H)

/-- Different points give different loops. -/
theorem torsorLoop_injective : Function.Injective (torsorLoop (k := k) (H := H)) := fun _ _ h =>
  eq_of_heq (congr_arg_heq (fun x : ComposableArrows
    (ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H))) 1 => x.hom.elem) h)

/-- The point of the multiplicative group given by an invertible number. -/
def scalarPoint (a : kˣ) : HopfAlgebra.Points k (AddMonoidAlgebra k ℤ) k :=
  HopfAlgebra.Points.ofAlgHom k _ (AddMonoidAlgebra.lift k k ℤ
    ((Units.coeHom k).comp (zpowersHom kˣ a)))

theorem unitPoint_injective : Function.Injective (scalarPoint (k := k)) := fun a b h => by
  have h' := congrArg (fun q : HopfAlgebra.Points k (AddMonoidAlgebra k ℤ) k =>
    (q : WithConv (AddMonoidAlgebra k ℤ →ₐ[k] k)).ofConv (AddMonoidAlgebra.single 1 1)) h
  change AddMonoidAlgebra.lift k k ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) =
    AddMonoidAlgebra.lift k k ℤ _ (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) at h'
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single] at h'
  exact Units.ext (by simpa using h')

/-- Different numbers give different automorphisms of the trivial torsor. -/
theorem torsorLoop_unitPoint_injective :
    Function.Injective fun a : kˣ => torsorLoop (scalarPoint a) :=
  torsorLoop_injective.comp unitPoint_injective

variable (k) in
/-- The squaring of the multiplicative group, on functions. -/
def squareMap : AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft (2 : ℤ))

/-- The function of a number followed by squaring is that of its square. -/
theorem lift_comp_squareMap (a : kˣ) :
    (AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ a))).comp
        (squareMap k : AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k ℤ) =
      AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp (zpowersHom kˣ (a ^ 2))) :=
  AddMonoidAlgebra.algHom_ext (fun n => by
    show AddMonoidAlgebra.lift k k ℤ _ (AddMonoidAlgebra.mapDomainBialgHom k _
      (AddMonoidAlgebra.single n 1)) = _
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, AddMonoidAlgebra.lift_single,
      AddMonoidAlgebra.lift_single]
    simp [zpow_mul]) (Subsingleton.elim _ _)

end FurtherTheory

end
