import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameTorsors
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The points of the multiplicative group as matrices with one entry

The points of `Spec k[ℤ]` over an algebra `R` are the units of `R` by the value of the generator,
so they act by invertible matrices with one entry, bijectively and naturally in `R`.

Original citation: Milne, Algebraic Groups, 2.3.
See more: Stacks Project, Tag 022U and Tag 022W (with n = 1); Wikipedia, Unit (ring theory).

## Main definitions and results

* `LanglandsSpectral.LineBundleMaps.unitsAction`, `bijective_unitsAction`,
  `isNaturalAction_unitsAction`.
-/

universe u

open CategoryTheory WithConv DerivedGeometry

noncomputable section

namespace LanglandsSpectral.LineBundleMaps

variable (k : Type u) [CommRing k]

/-- The generator of the functions on the multiplicative group. -/
abbrev generator : AddMonoidAlgebra k ℤ :=
  AddMonoidAlgebra.single 1 1

/-- The value at the generator, multiplicatively. -/
def generatorValue (R : CommAlgCat.{u} k) :
    WithConv (AddMonoidAlgebra k ℤ →ₐ[k] R) →* R where
  toFun f := f.ofConv (generator k)
  map_one' := by simp
  map_mul' f g := by simp [AlgHom.convMul_apply]

/-- The points of the multiplicative group, as invertible matrices with one entry. -/
def unitsAction (R : CommAlgCat.{u} k) :
    (affineGroupFunctor k (AddMonoidAlgebra k ℤ)).obj R →*
      (Matrix PUnit.{u + 1} PUnit.{u + 1} R)ˣ :=
  Units.map ((Matrix.scalar PUnit.{u + 1}).toMonoidHom.comp (generatorValue k R))

/-- The entry of the matrix of a point. -/
theorem unitsAction_apply (R : CommAlgCat.{u} k)
    (g : HopfAlgebra.Points k (AddMonoidAlgebra k ℤ) R) :
    ((unitsAction k R g : (Matrix PUnit.{u + 1} PUnit.{u + 1} R)ˣ) :
      Matrix PUnit.{u + 1} PUnit.{u + 1} R) =
        Matrix.scalar PUnit.{u + 1} (generatorValue k R g.val) :=
  rfl

/-- The matrices of the points are natural. -/
theorem isNaturalAction_unitsAction : Frame.IsNaturalAction (unitsAction k) := by
  intro R S f g
  refine (unitsAction_apply k S _).trans ?_
  exact (Matrix.diagonal_map (map_zero f.hom)).symm

/-- A point is its value at the generator. -/
theorem generatorValue_injective (R : CommAlgCat.{u} k) :
    Function.Injective (generatorValue k R) := fun f g h => by
  refine WithConv.ofConv_injective ((AddMonoidAlgebra.lift k R ℤ).symm.injective ?_)
  exact MonoidHom.ext_mint (by simpa [generatorValue] using h)

/-- Every unit is the value of one point. -/
theorem exists_generatorValue_eq (R : CommAlgCat.{u} k) (u : Rˣ) :
    ∃ g : HopfAlgebra.Points k (AddMonoidAlgebra k ℤ) R, generatorValue k R g.val = (u : R) := by
  let pt : Rˣ → WithConv (AddMonoidAlgebra k ℤ →ₐ[k] R) := fun v =>
    toConv (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ v)))
  have hpt : ∀ v, generatorValue k R (pt v) = (v : R) := fun v =>
    (AddMonoidAlgebra.lift_single _ 1 (1 : k)).trans
      ((one_smul k _).trans (congrArg Units.val (zpow_one v)))
  refine ⟨⟨pt u, pt u⁻¹, generatorValue_injective k R ?_, generatorValue_injective k R ?_⟩,
    hpt u⟩
  · rw [map_mul, map_one, hpt, hpt, Units.mul_inv]
  · rw [map_mul, map_one, hpt, hpt, Units.inv_mul]

/-- The points are the invertible matrices with one entry. -/
theorem bijective_unitsAction (R : CommAlgCat.{u} k) :
    Function.Bijective (unitsAction k R) := by
  refine ⟨fun f g h => Units.ext (generatorValue_injective k R ?_), fun M => ?_⟩
  · have h' := congrArg (fun N => N PUnit.unit PUnit.unit) (congrArg Units.val h)
    have key : ∀ (a b : R), Matrix.scalar PUnit.{u + 1} a PUnit.unit PUnit.unit =
        Matrix.scalar PUnit.{u + 1} b PUnit.unit PUnit.unit → a = b := fun a b e => by
      simpa using e
    exact key _ _ h'
  · obtain ⟨g, hg⟩ := exists_generatorValue_eq k R
      (Units.mapEquiv (Matrix.uniqueRingEquiv (m := PUnit.{u + 1}) (A := R)).toMulEquiv M)
    refine ⟨g, Units.ext (Matrix.ext fun i j => ?_)⟩
    obtain rfl : i = PUnit.unit := Subsingleton.elim _ _
    obtain rfl : j = PUnit.unit := Subsingleton.elim _ _
    rw [unitsAction_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, hg]
    rfl

end LanglandsSpectral.LineBundleMaps

end
