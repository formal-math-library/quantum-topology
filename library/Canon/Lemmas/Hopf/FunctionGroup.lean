/-
The Hopf algebra of functions on a finite group.
-/
import Canon.Lemmas.Hadic.FunctionMonoid
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The Hopf algebra of functions on a finite group

For a commutative ring `R` and a finite group `G`, the bialgebra `G → R` of functions on `G`
(`Hadic.FunctionMonoid.bialgebra`), with the coproduct `Δ f = ∑ f (x y) δ_x ⊗ δ_y`, is a Hopf
algebra: the antipode of `f` is the function `x ↦ f x⁻¹`.  It is the coordinate ring of the
constant group scheme of `G` over `R`.

* `Hadic.FunctionMonoid.antipode R G`: the antipode.
* `Hadic.FunctionMonoid.hopfAlgebra R G`: the Hopf algebra.
-/

open scoped TensorProduct

namespace Hadic.FunctionMonoid

variable (R : Type*) [CommRing R] (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The antipode of the algebra of functions on a finite group: `f ↦ (x ↦ f x⁻¹)`. -/
noncomputable def antipode : (G → R) →ₐ[R] (G → R) :=
  AlgHom.pi fun x => Pi.evalAlgHom R (fun _ : G => R) x⁻¹

variable {R G}

omit [Fintype G] [DecidableEq G] in
/-- The antipode of a function `f` is the function `x ↦ f x⁻¹`. -/
theorem antipode_apply (f : G → R) (x : G) : antipode R G f x = f x⁻¹ :=
  rfl

/-- Multiplying the antipode of the first factor of the coproduct of `f` with the second
factor gives the constant function with value `f 1`. -/
theorem lift_antipode_id_comul (f : G → R) :
    Algebra.TensorProduct.lift (antipode R G) (AlgHom.id R (G → R)) (fun _ _ => Commute.all _ _)
      (comul R G f) = algebraMap R (G → R) (f 1) := by
  rw [comul_apply]
  funext g
  simp only [map_sum, map_smul, Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq,
    Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, antipode_apply, Pi.single_apply, smul_eq_mul,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_eq_single g⁻¹, Finset.sum_eq_single g]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [if_neg (fun h => hx h.symm)]
    simp
  · simp

/-- Multiplying the first factor of the coproduct of `f` with the antipode of the second
factor gives the constant function with value `f 1`. -/
theorem lift_id_antipode_comul (f : G → R) :
    Algebra.TensorProduct.lift (AlgHom.id R (G → R)) (antipode R G) (fun _ _ => Commute.all _ _)
      (comul R G f) = algebraMap R (G → R) (f 1) := by
  rw [comul_apply]
  funext g
  simp only [map_sum, map_smul, Algebra.TensorProduct.lift_tmul, AlgHom.coe_id, id_eq,
    Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, antipode_apply, Pi.single_apply, smul_eq_mul,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_eq_single g, Finset.sum_eq_single g⁻¹]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Ne.symm hx]
  · simp

variable (R G)

/-- The algebra of functions on a finite group is a Hopf algebra, with the coproduct
`Δ f = ∑ f (x y) δ_x ⊗ δ_y`, the value at the unit as counit and the antipode
`f ↦ (x ↦ f x⁻¹)`. -/
@[instance_reducible]
noncomputable def hopfAlgebra : HopfAlgebra R (G → R) :=
  letI := bialgebra R G
  HopfAlgebra.ofAlgHom (antipode R G)
    (AlgHom.ext fun f => lift_antipode_id_comul f)
    (AlgHom.ext fun f => lift_id_antipode_comul f)

end Hadic.FunctionMonoid
