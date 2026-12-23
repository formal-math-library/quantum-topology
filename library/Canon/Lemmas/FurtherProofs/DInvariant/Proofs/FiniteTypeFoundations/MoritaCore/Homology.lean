import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BilinearExtension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupTheory.SurfaceWordAutomorphisms
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# The crossed homomorphism of the stabiliser of the surface word

An automorphism `α` of the free group on `a i`, `b i` that fixes the product of the commutators
acts on `ℤ^(2g)` preserving `ω` (`ω(a i, b i) = 1`).  With `f` the function on the free group whose
coboundary is `ω`, the function `x ↦ f x - f (α⁻¹ x)` is additive, so it is `ω(k α, [x])` for a
unique vector `k α`, and `k` is a crossed homomorphism.

## Main results

* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.classMatrix_mem_symplecticGroup`: the
  action is symplectic.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.omega_crossed`: the property of `k`.
* `FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore.crossed_mul`: `k (α β) = k α + α • k
  β`. -/

open Matrix

open scoped commutatorElement

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open _root_.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

variable (g) in
/-- The free abelian group on the generators, as vectors. -/
@[reducible] def Vec : Type := Fin g ⊕ Fin g → ℤ

variable (g) in
/-- The automorphisms of the free group on the generators. -/
@[reducible] def Aut : Type := MulAut (FreeGroup (Fin g ⊕ Fin g))

/-- The class of a word. -/
def cl (x : FreeGroup (Fin g ⊕ Fin g)) : Vec g := freeClass (fun a => Pi.single a 1) x

/-- The class of a generator. -/
@[simp] theorem cl_of (a : Fin g ⊕ Fin g) : cl (FreeGroup.of a) = Pi.single a 1 := freeClass_of _ a

/-- The class is additive. -/
@[simp] theorem cl_mul (x y : FreeGroup (Fin g ⊕ Fin g)) : cl (x * y) = cl x + cl y :=
  freeClass_mul _ x y

/-- The class of an inverse. -/
@[simp] theorem cl_inv (x : FreeGroup (Fin g ⊕ Fin g)) : cl x⁻¹ = -cl x := freeClass_inv _ x

/-- The class of the unit. -/
@[simp] theorem cl_one : cl (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := freeClass_one _

/-- The class of a commutator. -/
@[simp] theorem cl_commutator (x y : FreeGroup (Fin g ⊕ Fin g)) : cl ⁅x, y⁆ = 0 :=
  freeClass_commutator _ x y

/-- An additive function on the free group is read on the classes. -/
theorem eq_sum_of_additive {N : Type*} [AddCommGroup N] (ψ : FreeGroup (Fin g ⊕ Fin g) → N)
    (hψ : ∀ x y, ψ (x * y) = ψ x + ψ y) (x : FreeGroup (Fin g ⊕ Fin g)) :
    ψ x = ∑ a, cl x a • ψ (FreeGroup.of a) := by
  have h1 : ψ 1 = 0 := by simpa using hψ 1 1
  have hinv : ∀ y, ψ y⁻¹ = -ψ y := fun y =>
    eq_neg_of_add_eq_zero_left (by rw [← hψ, inv_mul_cancel, h1])
  induction x using FreeGroup.induction_on with
  | C1 => simp [h1]
  | of a => simp [Pi.single_apply]
  | inv_of a h => rw [hinv, h, cl_inv, ← Finset.sum_neg_distrib]; simp
  | mul y z hy hz => rw [hψ, hy, hz, cl_mul, ← Finset.sum_add_distrib]; simp [add_smul]

/-- The surface word has class zero. -/
theorem cl_surfaceRelator : cl (Surface.surfaceRelator g) = 0 := by
  have hc : ∀ a b : Multiplicative (Vec g), ⁅a, b⁆ = 1 := fun a b =>
    commutatorElement_eq_one_iff_commute.2 (Commute.all a b)
  simp [Surface.surfaceRelator, ← commutatorElement_def, cl, freeClass, List.map_ofFn,
    Function.comp_def, map_list_prod, map_commutatorElement, hc]

/-- The matrix of the action on the classes. -/
def classMatrix (α : Aut g) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fun p a => cl (α (FreeGroup.of a)) p

/-- The class of an image. -/
theorem cl_apply (α : Aut g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    cl (α x) = classMatrix α *ᵥ cl x := by
  rw [eq_sum_of_additive (fun y => cl (α y)) (fun y z => by simp) x]
  ext p
  simp [Matrix.mulVec, dotProduct, classMatrix, mul_comm]

/-- The matrix of a product. -/
theorem classMatrix_mul (α β : Aut g) : classMatrix (α * β) = classMatrix α * classMatrix β := by
  ext p a
  exact congrFun (cl_apply α (β (FreeGroup.of a))) p

/-- The matrix of the unit. -/
@[simp] theorem classMatrix_one : classMatrix (1 : Aut g) = 1 := by
  ext p a
  simp [classMatrix, Matrix.one_apply, Pi.single_apply]

/-- The action as a monoid homomorphism. -/
def classHom : Aut g →* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ where
  toFun := classMatrix
  map_one' := classMatrix_one
  map_mul' := classMatrix_mul

/-- The matrix of the form `ω`, with `ω(a i, b i) = 1`. -/
def omegaMatrix (g : ℕ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := -Matrix.J (Fin g) ℤ

/-- The form `ω`. -/
def omega : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] ℤ := Matrix.toLinearMap₂' ℤ (omegaMatrix g)

/-- The form is a dot product. -/
theorem omega_eq_dotProduct (u v : Vec g) : omega u v = u ⬝ᵥ omegaMatrix g *ᵥ v :=
  Matrix.toLinearMap₂'_apply' _ _ _

/-- The form in coordinates. -/
theorem omega_apply (u v : Vec g) :
    omega u v = ∑ i : Fin g, (u (.inl i) * v (.inr i) - u (.inr i) * v (.inl i)) := by
  rw [omega_eq_dotProduct]
  simp [omegaMatrix, Matrix.J, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply,
    apply_ite Neg.neg, ite_mul]
  exact eq_sub_iff_add_eq.2 (neg_add_cancel_right _ _)

/-- The form against a first generator. -/
@[simp] theorem omega_single_inl (u : Vec g) (i : Fin g) :
    omega u (Pi.single (.inl i) 1) = -u (.inr i) := by
  simp [omega_apply, Pi.single_apply]

/-- The form against a second generator. -/
@[simp] theorem omega_single_inr (u : Vec g) (i : Fin g) :
    omega u (Pi.single (.inr i) 1) = u (.inl i) := by
  simp [omega_apply, Pi.single_apply]

/-- A vector is zero when it pairs to zero with all generators. -/
theorem eq_of_omega_eq {u v : Vec g}
    (h : ∀ a, omega u (Pi.single a 1) = omega v (Pi.single a 1)) : u = v := by
  funext a
  rcases a with i | i
  · simpa using h (.inr i)
  · simpa using h (.inl i)

/-- The form is alternating. -/
theorem omega_swap (u v : Vec g) : omega v u = -omega u v := by
  simp only [omega_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form vanishes on the diagonal. -/
@[simp] theorem omega_self (u : Vec g) : omega u u = 0 := by
  simp [omega_apply, mul_comm]

/-- The antisymmetrised tensor of two vectors. -/
def wedgeTensor : Vec g →ₗ[ℤ] Vec g →ₗ[ℤ] Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  LinearMap.mk₂ ℤ (fun u v => Matrix.vecMulVec u v - Matrix.vecMulVec v u)
    (fun u u' v => by ext; simp [Matrix.vecMulVec_apply]; ring)
    (fun c u v => by ext; simp [Matrix.vecMulVec_apply]; ring)
    (fun u v v' => by ext; simp [Matrix.vecMulVec_apply]; ring)
    (fun c u v => by ext; simp [Matrix.vecMulVec_apply]; ring)

/-- The antisymmetrised tensor in coordinates. -/
@[simp] theorem wedgeTensor_apply (u v : Vec g) (p q : Fin g ⊕ Fin g) :
    wedgeTensor u v p q = u p * v q - v p * u q := by
  simp [wedgeTensor, Matrix.vecMulVec_apply]

/-- The tensor of transformed vectors. -/
theorem wedgeTensor_mulVec {n : ℕ} (M : Matrix (Fin n ⊕ Fin n) (Fin g ⊕ Fin g) ℤ) (u v : Vec g) :
    wedgeTensor (M *ᵥ u) (M *ᵥ v) = M * wedgeTensor u v * Mᵀ := by
  simp [wedgeTensor, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose]

/-- The second order function on the free group with coboundary `wedgeTensor`. -/
def secondFun (x : FreeGroup (Fin g ⊕ Fin g)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  quadraticLift (fun a => Pi.single a 1) wedgeTensor x

/-- The coboundary of the second order function. -/
theorem secondFun_mul (x y : FreeGroup (Fin g ⊕ Fin g)) :
    secondFun (x * y) = secondFun x + secondFun y + wedgeTensor (cl x) (cl y) :=
  quadraticLift_mul _ _ x y

/-- The second order function on an image of the surface word. -/
theorem secondFun_surfaceRelator (α : Aut g) : secondFun (α (Surface.surfaceRelator g)) =
    (-2 : ℤ) • (classMatrix α * Matrix.J (Fin g) ℤ * (classMatrix α)ᵀ) := by
  simp only [Surface.surfaceRelator, ← commutatorElement_def, map_list_prod, List.map_ofFn,
    Function.comp_def, map_commutatorElement, secondFun, quadraticLift_prod_commutator]
  ext p q
  simp [classMatrix, cl, Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type, Matrix.sum_apply,
    Matrix.one_apply, apply_ite Neg.neg, mul_ite, Finset.sum_sub_distrib]
  ring

/-- **The action is symplectic.** -/
theorem classMatrix_mem_symplecticGroup (α : wordStabilizer g) :
    classMatrix (α : Aut g) ∈ Matrix.symplecticGroup (Fin g) ℤ := by
  have h := secondFun_surfaceRelator (α : Aut g)
  have h1 := secondFun_surfaceRelator (1 : Aut g)
  have hfix : (α : Aut g) (Surface.surfaceRelator g) = Surface.surfaceRelator g := α.2
  rw [hfix] at h
  rw [MulAut.one_apply, h, classMatrix_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one] at h1
  rw [SymplecticGroup.mem_iff]
  exact smul_right_injective _ (by norm_num : (-2 : ℤ) ≠ 0) h1

/-- The action preserves the form. -/
theorem omega_mulVec (α : wordStabilizer g) (u v : Vec g) :
    omega (classMatrix (α : Aut g) *ᵥ u) (classMatrix (α : Aut g) *ᵥ v) = omega u v := by
  have h := SymplecticGroup.mem_iff'.1 (classMatrix_mem_symplecticGroup α)
  simp only [omega_eq_dotProduct, omegaMatrix, Matrix.mulVec_mulVec, neg_mulVec, dotProduct_neg,
    Matrix.neg_mul, neg_inj]
  rw [dotProduct_mulVec, Matrix.vecMul_mulVec, ← dotProduct_mulVec, ← Matrix.mul_assoc, h]

/-- The function on the free group with coboundary `ω`. -/
def formFun (x : FreeGroup (Fin g ⊕ Fin g)) : ℤ :=
  quadraticLift (fun a => Pi.single a 1) omega x

/-- The coboundary of that function. -/
theorem formFun_mul (x y : FreeGroup (Fin g ⊕ Fin g)) :
    formFun (x * y) = formFun x + formFun y + omega (cl x) (cl y) :=
  quadraticLift_mul _ _ x y

/-- The vector with given values of `ω(·, a)` at the generators `a`. -/
def dualVec (ψ : Fin g ⊕ Fin g → ℤ) : Vec g :=
  Sum.elim (fun i => ψ (.inr i)) fun i => -ψ (.inl i)

/-- The defining property of the dual vector. -/
@[simp] theorem omega_dualVec (ψ : Fin g ⊕ Fin g → ℤ) (a : Fin g ⊕ Fin g) :
    omega (dualVec ψ) (Pi.single a 1) = ψ a := by
  rcases a with i | i <;> simp [dualVec]

/-- The crossed homomorphism `k`. -/
def crossed (α : Aut g) : Vec g :=
  dualVec fun a => formFun (FreeGroup.of a) - formFun (α⁻¹ (FreeGroup.of a))

/-- The function `x ↦ f x - f (α⁻¹ x)` is additive. -/
theorem formFun_sub_additive (α : wordStabilizer g) (x y : FreeGroup (Fin g ⊕ Fin g)) :
    formFun (x * y) - formFun ((α : Aut g)⁻¹ (x * y)) =
      (formFun x - formFun ((α : Aut g)⁻¹ x)) + (formFun y - formFun ((α : Aut g)⁻¹ y)) := by
  have h := omega_mulVec α⁻¹ (cl x) (cl y)
  rw [Subgroup.coe_inv, ← cl_apply, ← cl_apply] at h
  rw [map_mul, formFun_mul, formFun_mul, h]
  ring

/-- **The property of `k`.** -/
theorem omega_crossed (α : wordStabilizer g) (x : FreeGroup (Fin g ⊕ Fin g)) :
    omega (crossed (α : Aut g)) (cl x) = formFun x - formFun ((α : Aut g)⁻¹ x) := by
  rw [eq_sum_of_additive (fun y => formFun y - formFun ((α : Aut g)⁻¹ y))
      (formFun_sub_additive α) x,
    eq_sum_of_additive (fun y => omega (crossed (α : Aut g)) (cl y)) (fun y z => by simp) x]
  exact Finset.sum_congr rfl fun a _ => by simp [crossed]

/-- **`k` is a crossed homomorphism.** -/
theorem crossed_mul (α β : wordStabilizer g) : crossed ((α * β : wordStabilizer g) : Aut g) =
    crossed (α : Aut g) + classMatrix (α : Aut g) *ᵥ crossed (β : Aut g) := by
  refine eq_of_omega_eq fun a => ?_
  have h := omega_mulVec α (crossed (β : Aut g)) (cl ((α : Aut g)⁻¹ (FreeGroup.of a)))
  rw [← cl_apply, MulAut.apply_inv_self, omega_crossed β] at h
  rw [map_add, LinearMap.add_apply, ← cl_of, omega_crossed, omega_crossed, h, Subgroup.coe_mul,
    _root_.mul_inv_rev, MulAut.mul_apply]
  ring

/-- The value of `k` at the unit. -/
@[simp] theorem crossed_one : crossed (1 : Aut g) = 0 := by
  funext a; rcases a with i | i <;> simp [crossed, dualVec]

end FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
