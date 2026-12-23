import Canon.Lemmas.LieSuper.Ladder.GlModel

/-!
# The Casimir tensor of the matrices of supertrace zero in coordinates

Let `S` be the space of the matrices of supertrace zero on a super vector space with degrees
`p` and superdimension `δ`, and let `θ` be a matrix of supertrace one. The projections
`h a b = E a b - str (E a b) θ` of the matrix units to `S` along `θ` give the tensor
`Ω = ∑ a b, (-1)^|b| h a b ⊗ h b a` in `S ⊗ S`, and with `ζ = 1 - δ θ`, the projection of the
identity matrix, the tensor `δ Ω - ζ ⊗ ζ` has the coordinates of `δ Ω_gl - 1 ⊗ 1`, where
`Ω_gl` is the Casimir tensor of the general linear Lie superalgebra. This is the tensor on the
right of the cubic relation `LieSuper.GlTensor.rungS_cubic`.

## Main results

* `LieSuper.GlTensor.sum_sum_pureTen_single`: the Casimir tensor of the general linear Lie
  superalgebra is the sum of the tensors `(-1)^|b| E a b ⊗ E b a`.
* `LieSuper.GlTensor.pureS_casimirS`: the coordinates of `δ Ω - ζ ⊗ ζ`.
-/

noncomputable section

open LieSuper Matrix TensorProduct LieSuperalgebraB

namespace LieSuper.GlTensor

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → ZMod 2)

/-- The Casimir tensor of the general linear Lie superalgebra, the identity matrix placed
across the factors, is the sum of the tensors `(-1)^|b| E a b ⊗ E b a` of the matrix units. -/
theorem sum_sum_pureTen_single :
    ∑ a, ∑ b, sign K (p b) • pureTen (single a b (1 : K)) (single b a (1 : K)) =
      crossR p (1 : Matrix I I K) := by
  funext i j k l
  simp only [Finset.sum_apply, Pi.smul_apply, pureTen_apply, crossR_apply, smul_eq_mul,
    Matrix.single_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases hjk : j = k <;> by_cases hil : i = l <;> simp [hjk, hil]
  · intro b _ hb
    simp [hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

omit [Fintype I] in
/-- The tensor `1 ⊗ 1` of two identity matrices. -/
theorem pureTen_one_one : pureTen (1 : Matrix I I K) (1 : Matrix I I K) = leftTen 1 := by
  funext i j k l
  simp only [pureTen_apply, leftTen_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **The Casimir tensor of the matrices of supertrace zero in coordinates.** For a matrix `θ`
of supertrace one, the projections `h a b` of the matrix units and `ζ` of the identity matrix
to the matrices of supertrace zero along `θ`, and the superdimension `δ`, the tensor
`δ ∑ a b, (-1)^|b| h a b ⊗ h b a - ζ ⊗ ζ` has the coordinates of `δ Ω - 1 ⊗ 1`, where `Ω` is
the Casimir tensor of the general linear Lie superalgebra. -/
theorem pureS_casimirS (θ : Matrix I I K) (hθ : Matrix.supertrace p θ = 1) :
    pureS p (Matrix.supertrace p (1 : Matrix I I K) •
        ∑ a, ∑ b, sign K (p b) •
          (toKer p θ hθ (single a b 1) ⊗ₜ[K] toKer p θ hθ (single b a 1)) -
        toKer p θ hθ 1 ⊗ₜ[K] toKer p θ hθ 1) =
      Matrix.supertrace p (1 : Matrix I I K) • crossR p 1 - leftTen 1 := by
  let P : Matrix I I K →ₗ[K] Matrix I I K →ₗ[K] Ten I K :=
    LinearMap.mk₂ K pureTen
      (fun x x' y => by
        funext i j k l
        simp only [pureTen_apply, Matrix.add_apply, Pi.add_apply, add_mul])
      (fun c x y => by
        funext i j k l
        simp only [pureTen_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun x y y' => by
        funext i j k l
        simp only [pureTen_apply, Matrix.add_apply, Pi.add_apply, mul_add])
      (fun c x y => by
        funext i j k l
        simp only [pureTen_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring)
  have hP : ∀ x y : Matrix I I K, pureTen x y = P x y := fun x y => rfl
  have h := sum_sum_single_sub p θ (fun _ : ZMod 2 => P)
  have h1 : ∑ a, ∑ b, sign K (p b) • P (single a b 1) (single b a 1) =
      crossR p (1 : Matrix I I K) := sum_sum_pureTen_single p
  have h2 : P 1 1 = leftTen (1 : Matrix I I K) := pureTen_one_one
  have e1 : pureS p (∑ a, ∑ b, sign K (p b) •
        (toKer p θ hθ (single a b 1) ⊗ₜ[K] toKer p θ hθ (single b a 1))) =
      ∑ a, ∑ b, sign K (p b) • P (single a b 1 - Matrix.supertrace p (single a b (1 : K)) • θ)
        (single b a 1 - Matrix.supertrace p (single b a (1 : K)) • θ) := by
    simp only [map_sum, map_smul, pureS_tmul]
    rfl
  have e2 : pureS p (toKer p θ hθ 1 ⊗ₜ[K] toKer p θ hθ 1) =
      P (1 - Matrix.supertrace p (1 : Matrix I I K) • θ)
        (1 - Matrix.supertrace p (1 : Matrix I I K) • θ) := rfl
  rw [map_sub, map_smul, e1, e2, h, h1, ← h2]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  module

end LieSuper.GlTensor
