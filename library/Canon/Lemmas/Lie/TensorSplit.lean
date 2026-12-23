import Canon.Lemmas.Lie.TensorPower
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The tensor cube of `U(g)` as an iterated tensor product

The tensor cube of the universal enveloping algebra `U(g)` is the tensor product of `U(g)` and
of its tensor square: the algebra map `a ⊗ b ↦ a₁ b₂₃` is bijective.  The inverse is built from
the three inclusions of `U(g)` into the iterated tensor product.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- An element in the first factor of the tensor cube commutes with the elements coming from the
last two factors. -/
theorem commute_single_zero_legs_succ (a : UniversalEnvelopingAlgebra k g)
    (b : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    Commute (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0 a)
      (legs k g (Fin.succEmb 2) b) := by
  have h := PiTensorProduct.algHom_mem_of_forall_single (legs k g (Fin.succEmb 2))
    (Subalgebra.centralizer k {PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0 a})
    (fun i c => by
      rw [legs_singleAlgHom, Subalgebra.mem_centralizer_iff]
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact (single_commute k g 3 (Fin.succ_ne_zero i).symm a c).eq) b
  rw [Subalgebra.mem_centralizer_iff] at h
  exact (h _ rfl)

/-- The three inclusions of `U(g)` into the tensor product of `U(g)` and of its tensor square:
the first factor, then the two factors of the square. -/
noncomputable def splitFirst : Fin 3 → (UniversalEnvelopingAlgebra k g →ₐ[k]
    UniversalEnvelopingAlgebra k g ⊗[k] (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) :=
  Fin.cons Algebra.TensorProduct.includeLeft (fun i =>
    Algebra.TensorProduct.includeRight.comp (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i))

theorem pairwise_commute_splitFirst :
    Pairwise fun i j : Fin 3 => ∀ x y : UniversalEnvelopingAlgebra k g,
      Commute (splitFirst k g i x) (splitFirst k g j y) := by
  have h : ∀ (x : UniversalEnvelopingAlgebra k g)
      (y : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Commute (x ⊗ₜ[k] (1 : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
        ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] y) := fun x y => by
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  have h2 : ∀ y y' : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g, Commute y y' →
      Commute ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] y)
        ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] y') := fun y y' hc => by
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, hc.eq]
  intro i j hij x y
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact h x _
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (h y _).symm
    | succ j =>
      have hc := single_commute k g 2 (fun e => hij (congrArg Fin.succ e)) x y
      exact h2 _ _ hc

/-- The tensor cube of `U(g)` is the tensor product of `U(g)` and of its tensor square: the
algebra map that places `a ⊗ b` as `a` in the first factor times `b` in the last two factors is
bijective. -/
theorem bijective_lift_single_zero_legs_succ :
    Function.Bijective (Algebra.TensorProduct.lift
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0)
      (legs k g (Fin.succEmb 2)) (commute_single_zero_legs_succ k g)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨PiTensorProduct.liftCommute (ι := Fin 3) (A := fun _ => UniversalEnvelopingAlgebra k g)
      (splitFirst k g) (pairwise_commute_splitFirst k g), ?_, ?_⟩
  · intro x
    have e : (PiTensorProduct.liftCommute (ι := Fin 3)
        (A := fun _ => UniversalEnvelopingAlgebra k g)
        (splitFirst k g) (pairwise_commute_splitFirst k g)).comp
        (Algebra.TensorProduct.lift
          (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0)
          (legs k g (Fin.succEmb 2)) (commute_single_zero_legs_succ k g)) = AlgHom.id k _ := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_)
        (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun c => ?_)
      · rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one,
          PiTensorProduct.liftCommute_single]
        rfl
      · change PiTensorProduct.liftCommute (ι := Fin 3)
            (A := fun _ => UniversalEnvelopingAlgebra k g) (splitFirst k g)
            (pairwise_commute_splitFirst k g) (Algebra.TensorProduct.lift _ _
              (commute_single_zero_legs_succ k g) ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k]
                PiTensorProduct.singleAlgHom (R := k)
                  (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i c)) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, legs_singleAlgHom,
          PiTensorProduct.liftCommute_single]
        rfl
    exact AlgHom.congr_fun e x
  · intro y
    have e : (Algebra.TensorProduct.lift
          (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0)
          (legs k g (Fin.succEmb 2)) (commute_single_zero_legs_succ k g)).comp
        (PiTensorProduct.liftCommute (ι := Fin 3)
          (A := fun _ => UniversalEnvelopingAlgebra k g)
          (splitFirst k g) (pairwise_commute_splitFirst k g)) = AlgHom.id k _ :=
      PiTensorProduct.algHom_ext fun i => AlgHom.ext fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, PiTensorProduct.liftCommute_single,
          AlgHom.comp_apply, AlgHom.id_apply]
        induction i using Fin.cases with
        | zero =>
          change Algebra.TensorProduct.lift _ _ (commute_single_zero_legs_succ k g)
            (a ⊗ₜ[k] (1 : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = _
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        | succ i =>
          change Algebra.TensorProduct.lift _ _ (commute_single_zero_legs_succ k g)
            ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i a) = _
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, legs_singleAlgHom]
          rfl
    exact AlgHom.congr_fun e y

end UniversalEnvelopingAlgebra
