import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.KernelPoint
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The coordinates of the Lie algebra of an affine group scheme

For `G = Spec H` let `V = m/m²`, for `m` the kernel of the counit. The Lie algebra functor is
corepresented by `Sym V`: the class of `a - ε(a)` is the universal tangent vector at the unit.

## Main definitions

* `LanglandsStatement.ProjectiveLine.cotangentClass`: the class of `a - ε(a)` in `V`.
* `LanglandsStatement.ProjectiveLine.lieCoordinateRing`: the algebra `Sym V`.
* `LanglandsStatement.ProjectiveLine.tautologicalPoint`: the universal point.
* `LanglandsStatement.ProjectiveLine.isInitialTautologicalPoint`: it is the initial point.
-/

noncomputable section

open CategoryTheory Coalgebra WithConv

universe u

namespace LanglandsStatement.ProjectiveLine

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The kernel of the counit. -/
abbrev counitKernel : Ideal H := RingHom.ker (Bialgebra.counitAlgHom k H)

/-- The class of a function minus its value at the unit. -/
def cotangentClass : H →ₗ[k] (counitKernel k H).Cotangent :=
  (counitKernel k H).toCotangent.restrictScalars k ∘ₗ
    ((LinearMap.id - Algebra.linearMap k H ∘ₗ counit).codRestrict
      ((counitKernel k H).restrictScalars k) fun a => by simp [RingHom.mem_ker])

variable {k H}

/-- A function minus its value at the unit lies in the kernel of the counit. -/
theorem sub_counit_mem_counitKernel (a : H) : a - algebraMap k H (counit a) ∈ counitKernel k H := by
  simp [RingHom.mem_ker]

/-- The class, spelt out. -/
theorem cotangentClass_apply (a : H) : cotangentClass k H a =
    (counitKernel k H).toCotangent ⟨_, sub_counit_mem_counitKernel a⟩ :=
  rfl

/-- On the kernel of the counit the class is the class modulo its square. -/
theorem cotangentClass_coe (x : counitKernel k H) :
    cotangentClass k H x = (counitKernel k H).toCotangent x :=
  (cotangentClass_apply _).trans (congrArg (counitKernel k H).toCotangent (Subtype.ext (by
    have hx : counit (R := k) (x : H) = 0 := x.2
    simp [hx])))

/-- Every class is the class of a function. -/
theorem cotangentClass_surjective : Function.Surjective (cotangentClass k H) := fun v => by
  obtain ⟨x, rfl⟩ := (counitKernel k H).toCotangent_surjective v
  exact ⟨x, cotangentClass_coe x⟩

/-- The class is a derivation at the unit. -/
theorem cotangentClass_mul (a b : H) :
    cotangentClass k H (a * b) =
      counit (R := k) a • cotangentClass k H b + counit (R := k) b • cotangentClass k H a := by
  rw [← map_smul, ← map_smul, ← map_add, cotangentClass_apply, cotangentClass_apply]
  refine (counitKernel k H).toCotangent_eq.2 ?_
  refine (congrArg (· ∈ counitKernel k H ^ 2) ?_).mpr
    (pow_two (counitKernel k H) ▸ Ideal.mul_mem_mul (sub_counit_mem_counitKernel a) (sub_counit_mem_counitKernel b))
  simp [Algebra.smul_def]
  ring

variable (k H)

/-- The symmetric algebra of `m/m²`. -/
abbrev lieCoordinateRing : CommAlgCat.{u} k :=
  CommAlgCat.of k (SymmetricAlgebra k (counitKernel k H).Cotangent)

/-- The universal tangent vector. -/
def tautologicalVector : TangentVector k H (lieCoordinateRing k H) where
  form := toConv (SymmetricAlgebra.ι k _ ∘ₗ cotangentClass k H)
  leibniz a b := by
    simp [cotangentClass_mul, Algebra.smul_def]
    ring

/-- The universal point of the Lie algebra. -/
def tautologicalPoint : (lieAlgebraFunctor k H).obj (lieCoordinateRing k H) :=
  (Equiv.ofBijective _ bijective_tangentVector).symm (tautologicalVector k H)

/-- The vector of the universal point. -/
theorem tangentVector_tautologicalPoint :
    tangentVector (R := lieCoordinateRing k H) (tautologicalPoint k H) = tautologicalVector k H :=
  (Equiv.ofBijective _ bijective_tangentVector).apply_symm_apply _

variable {k H}

/-- Tangent vectors with the same form are equal. -/
theorem tangentVector_ext {R : Type u} [CommRing R] [Algebra k R] {D D' : TangentVector k H R}
    (h : D.form = D'.form) : D = D' := by
  cases D
  cases D'
  cases h
  rfl

/-- A tangent vector vanishes where the class does. -/
theorem form_eq_zero_of_cotangentClass_eq_zero {R : Type u} [CommRing R] [Algebra k R]
    (D : TangentVector k H R) {a : H} (ha : cotangentClass k H a = 0) : D.form.ofConv a = 0 := by
  rw [cotangentClass_apply, Ideal.toCotangent_eq_zero, pow_two] at ha
  have h : D.form.ofConv (a - algebraMap k H (counit a)) = 0 := by
    refine Submodule.mul_induction_on (C := fun y => D.form.ofConv y = 0) ha (fun r hr y hy => ?_)
      fun y y' hy hy' => by simp [hy, hy']
    have hr' : counit (R := k) r = 0 := hr
    have hy' : counit (R := k) y = 0 := hy
    simp [D.leibniz, hr', hy']
  simpa [Algebra.algebraMap_eq_smul_one, Bialgebra.tangent_apply_one D.leibniz] using h

/-- The linear form on `m/m²` of a tangent vector. -/
def cotangentForm {R : Type u} [CommRing R] [Algebra k R] (D : TangentVector k H R) :
    (counitKernel k H).Cotangent →ₗ[k] R :=
  Submodule.liftQ (LinearMap.ker (cotangentClass k H)) D.form.ofConv
      (fun _ ha => form_eq_zero_of_cotangentClass_eq_zero D ha) ∘ₗ
    ((cotangentClass k H).quotKerEquivOfSurjective cotangentClass_surjective).symm.toLinearMap

/-- A vector is the form applied to classes. -/
theorem cotangentForm_cotangentClass {R : Type u} [CommRing R] [Algebra k R]
    (D : TangentVector k H R) (a : H) :
    cotangentForm D (cotangentClass k H a) = D.form.ofConv a := by
  have h : ((cotangentClass k H).quotKerEquivOfSurjective cotangentClass_surjective).symm
      (cotangentClass k H a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  exact (congrArg _ h).trans rfl

/-- The map out of the coordinates at a point of the Lie algebra. -/
def coordinateHom {R : CommAlgCat.{u} k} (x : (pointReduction k H R).ker) :
    lieCoordinateRing k H ⟶ R :=
  CommAlgCat.ofHom (SymmetricAlgebra.lift (cotangentForm (tangentVector x)))

/-- The universal point goes to the point. -/
theorem map_coordinateHom {R : CommAlgCat.{u} k} (x : (pointReduction k H R).ker) :
    (lieAlgebraFunctor k H).map (coordinateHom x) (tautologicalPoint k H) = x := by
  apply bijective_tangentVector.1
  suffices h : (tangentVector (R := R) ((lieAlgebraFunctor k H).map (coordinateHom x)
      (tautologicalPoint k H))).form = (tangentVector x).form from
    tangentVector_ext h
  refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
  refine (form_tangentVector_map _ _ _).trans ?_
  rw [tangentVector_tautologicalPoint]
  simp [coordinateHom, tautologicalVector, cotangentForm_cotangentClass]

/-- A map out of the coordinates is determined by the image of the universal point. -/
theorem coordinateHom_unique {R : CommAlgCat.{u} k} (x : (pointReduction k H R).ker)
    (f : lieCoordinateRing k H ⟶ R)
    (hf : (lieAlgebraFunctor k H).map f (tautologicalPoint k H) = x) : f = coordinateHom x := by
  refine CommAlgCat.hom_ext (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_))
  obtain ⟨a, rfl⟩ := cotangentClass_surjective v
  subst hf
  refine Eq.trans ?_ (show cotangentForm (tangentVector (R := R) _) (cotangentClass k H a) = _
    from cotangentForm_cotangentClass _ a).symm |>.trans (SymmetricAlgebra.lift_ι_apply _ _).symm
  refine Eq.trans ?_ (form_tangentVector_map f (tautologicalPoint k H) a).symm
  rw [tangentVector_tautologicalPoint]
  rfl

variable (k H)

/-- **The Lie algebra is corepresented by the symmetric algebra of `m/m²`.** -/
def isInitialTautologicalPoint :
    Limits.IsInitial ((lieAlgebraFunctor k H).elementsMk _ (tautologicalPoint k H)) :=
  Limits.IsInitial.ofUniqueHom
    (fun y => CategoryOfElements.homMk _ y (coordinateHom (R := y.1) y.2) (map_coordinateHom _))
    fun y f => CategoryOfElements.ext _ _ _ (coordinateHom_unique (R := y.1) y.2 f.val f.2)

end LanglandsStatement.ProjectiveLine
