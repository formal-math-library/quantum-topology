import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic

/-!
# Merging tensor factors is a homomorphism of algebras

`ArcAlgebra.mergeAlong` multiplies the tensor factors in each fibre of a map of index sets. It is a
homomorphism of algebras, the identity for the identity map, and it is functorial.
-/

open scoped TensorProduct

noncomputable section

namespace ArcAlgebra

variable (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
variable {ι κ μ : Type*} [Fintype ι] [DecidableEq κ]

/-- The value of a merge map on a pure tensor. -/
theorem mergeAlong_apply_tprod (f : ι → κ) (x : ι → A) :
    mergeAlong R A f (PiTensorProduct.tprod R x) =
      ∏ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) (x i) := by
  simp [mergeAlong]

/-- Merging tensor factors preserves the unit. -/
theorem mergeAlong_map_one (f : ι → κ) : mergeAlong R A f 1 = 1 := by
  rw [PiTensorProduct.one_def, mergeAlong_apply_tprod]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [PiTensorProduct.one_def]

/-- Merging tensor factors preserves products. -/
theorem mergeAlong_map_mul (f : ι → κ) (x y : ⨂[R] _ : ι, A) :
    mergeAlong R A f (x * y) = mergeAlong R A f x * mergeAlong R A f y := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod s b =>
      simp only [smul_mul_smul_comm, PiTensorProduct.tprod_mul_tprod, map_smul,
        mergeAlong_apply_tprod, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

/-- Merging along a map of index sets, as a homomorphism of algebras. -/
def mergeHom (f : ι → κ) : (⨂[R] _ : ι, A) →ₐ[R] ⨂[R] _ : κ, A :=
  AlgHom.ofLinearMap (mergeAlong R A f) (mergeAlong_map_one R A f) (mergeAlong_map_mul R A f)

/-- The homomorphism of merging is the merging map. -/
@[simp]
theorem mergeHom_apply (f : ι → κ) (x : ⨂[R] _ : ι, A) : mergeHom R A f x = mergeAlong R A f x :=
  rfl

/-- Merging along the identity does nothing. -/
theorem mergeAlong_eq_self [DecidableEq ι] {f : ι → ι} (hf : ∀ i, f i = i) (x : ⨂[R] _ : ι, A) :
    mergeAlong R A f x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    rw [map_smul, mergeAlong_apply_tprod]
    congr 1
    simp only [hf]
    have h : ∀ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : ι => A) i (a i) =
        PiTensorProduct.tprod R (Pi.mulSingle i (a i)) := fun i => rfl
    simp only [h]
    rw [← PiTensorProduct.tprod_prod, Finset.univ_prod_mulSingle]
  | add x₁ x₂ h₁ h₂ => rw [map_add, h₁, h₂]

/-- Merging twice is merging along the composite. -/
theorem mergeAlong_mergeAlong [Fintype κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ)
    (x : ⨂[R] _ : ι, A) :
    mergeAlong R A g (mergeAlong R A f x) = mergeAlong R A (g ∘ f) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r a =>
    simp only [map_smul, mergeAlong_apply_tprod, Function.comp_apply]
    rw [← mergeHom_apply, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mergeHom_apply]
    have h : ∀ a : A, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => A) (f i) a =
        PiTensorProduct.tprod R (Pi.mulSingle (f i) a) := fun _ => rfl
    rw [h, mergeAlong_apply_tprod, Finset.prod_eq_single (f i)]
    · simp
    · intro j _ hj
      simp [Pi.mulSingle_eq_of_ne hj, PiTensorProduct.one_def]
    · simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

end ArcAlgebra
