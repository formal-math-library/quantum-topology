import Canon.Lemmas.LieSuper.RotationTripod

/-!
# Products against the order of the legs in the enveloping algebra of the rotation algebra

The universal enveloping algebra of the rotation algebra has an anti-automorphism that sends
every element `x` of the Lie algebra to `-x`. It turns the image of the tensor of a diagram,
in which the factors are multiplied in the order of the legs, into the sum in which they are
multiplied in the opposite order, up to the sign `(-1) ^ m` for `m` legs. For the tripod, whose
image is minus the Casimir element `e₀² + e₁² + e₂²`, the products in the opposite order give the
Casimir element itself.

## Main statements

* `LieSuperalgebraB.Witness.sum_tensorCoeff_smul_reverse_prod_rotation`: the sum with the
  products in the opposite order, through the anti-automorphism.
* `LieSuperalgebraB.Witness.sum_tensorCoeff_smul_reverse_prod_rotation_tripod`: for the tripod
  it is the Casimir element.
* `LieSuperalgebraB.Witness.sum_tensorCoeff_smul_reverse_prod_rotation_strut`: for the diagram
  with one chord it is the Casimir element.
-/

namespace LieSuperalgebraB

namespace Witness

open Jacobi Matrix LieSuper

/-- The anti-automorphism of the universal enveloping algebra of the rotation algebra that sends
the image of `x` to the image of `-x`, as a homomorphism to the opposite algebra. -/
noncomputable def rotationAntipode :
    UniversalEnveloping rotation →ₐ[ℚ] (UniversalEnveloping rotation)ᵐᵒᵖ :=
  UniversalEnveloping.lift (g := rotation)
    ((MulOpposite.opLinearEquiv ℚ).toLinearMap ∘ₗ (-UniversalEnveloping.ι rotation)) (by
    intro i j x y hx hy
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · have h := UniversalEnveloping.ι_mul_ι (g := rotation) hy hx
        rw [ZMod.val_zero, zero_mul, pow_zero, one_smul] at h ⊢
        have h2 : rotation.bracket x y = -rotation.bracket y x := by
          rw [rotation_bracket, rotation_bracket, cross_anticomm]
        simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_coe,
          MulOpposite.coe_opLinearEquiv, ← MulOpposite.op_mul, ← MulOpposite.op_add, neg_mul_neg]
        rw [h, h2, map_neg, neg_neg]
      · rw [eq_zero_of_mem_evenPart_one hy]
        simp
    · rw [eq_zero_of_mem_evenPart_one hx]
      simp)

/-- The anti-automorphism sends the image of `x` to minus the image of `x`. -/
theorem rotationAntipode_ι (x : Fin 3 → ℚ) :
    rotationAntipode (UniversalEnveloping.ι rotation x) =
      MulOpposite.op (-UniversalEnveloping.ι rotation x) := by
  rw [rotationAntipode, UniversalEnveloping.lift_ι]
  rfl

/-- A product of images of elements of the rotation algebra taken in the opposite order: the
anti-automorphism of the product in the given order, up to the sign `(-1) ^ m` for `m` factors. -/
theorem reverse_prod_ofFn_ι_rotation {m : ℕ} (x : Fin m → Fin 3 → ℚ) :
    (List.ofFn fun i => UniversalEnveloping.ι rotation (x i)).reverse.prod =
      (-1 : ℚ) ^ m • MulOpposite.unop (rotationAntipode
        (List.ofFn fun i => UniversalEnveloping.ι rotation (x i)).prod) := by
  have h1 : (List.ofFn ((rotationAntipode : UniversalEnveloping rotation →
      (UniversalEnveloping rotation)ᵐᵒᵖ) ∘ fun i => UniversalEnveloping.ι rotation (x i))).map
      MulOpposite.unop = (List.ofFn fun i => UniversalEnveloping.ι rotation (x i)).map Neg.neg := by
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext i
    simp only [Function.comp_apply, rotationAntipode_ι, MulOpposite.unop_op]
  rw [map_list_prod, MulOpposite.unop_list_prod, List.map_ofFn, h1, ← List.map_reverse,
    List.prod_map_neg, List.length_reverse, List.length_ofFn]
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow, hm.neg_one_pow, one_smul, one_mul]
  · rw [hm.neg_one_pow, hm.neg_one_pow, neg_one_mul, neg_smul, one_smul, neg_neg]

/-- The sum, over the labellings of the legs of a numbered diagram by the vectors of a
homogeneous basis of the rotation algebra, of the coefficients of the tensor of the diagram
times the products of the images of the vectors **against** the order of the legs: the
anti-automorphism of the image of the tensor, up to the sign `(-1) ^ m` for `m` legs. -/
theorem sum_tensorCoeff_smul_reverse_prod_rotation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℚ (Fin 3 → ℚ)) (b : rotation.HomogeneousBasis ι) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) :
    ∑ a : Fin m → ι, rotation.tensorCoeff B b D a •
        (List.ofFn fun i => UniversalEnveloping.ι rotation (b.basis (a i))).reverse.prod =
      (-1 : ℚ) ^ m • MulOpposite.unop (rotationAntipode (rotation.envelopingValue B b D)) := by
  have hT : ∀ u : UniversalEnveloping rotation, MulOpposite.unop (rotationAntipode u) =
      ((MulOpposite.opLinearEquiv ℚ).symm.toLinearMap ∘ₗ rotationAntipode.toLinearMap) u :=
    fun _ => rfl
  unfold envelopingValue
  rw [hT, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [reverse_prod_ofFn_ι_rotation, hT, map_smul, smul_comm]

/-- The anti-automorphism fixes the Casimir element `e₀² + e₁² + e₂²` of the rotation
algebra. -/
theorem rotationAntipode_casimir :
    MulOpposite.unop (rotationAntipode
      (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1])) =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  simp only [map_add, map_mul, rotationAntipode_ι, MulOpposite.unop_add, MulOpposite.unop_mul,
    MulOpposite.unop_op, neg_mul_neg]

/-- With the products taken against the order of the legs, the sum for the tripod, for any
homogeneous basis of the rotation algebra with the dot product and any numbering of the vertex,
is the Casimir element `e₀² + e₁² + e₂²`, and not its negative. -/
theorem sum_tensorCoeff_smul_reverse_prod_rotation_tripod {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : rotation.HomogeneousBasis ι) {n : ℕ}
    (e : SmallDiagram.tripod.V ≃ Fin n) :
    ∑ a : Fin (SmallDiagram.tripod.legs ()).length → ι,
        rotation.tensorCoeff dotForm b (SmallDiagram.tripod.graph.map (Equiv.sumCongr
          (Equiv.prodCongr e (Equiv.refl (Fin 3))) SmallDiagram.tripod.legIndex)) a •
        (List.ofFn fun i => UniversalEnveloping.ι rotation (b.basis (a i))).reverse.prod =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  have hm : (-1 : ℚ) ^ (SmallDiagram.tripod.legs ()).length = -1 := by
    change (-1 : ℚ) ^ 3 = -1
    norm_num
  rw [sum_tensorCoeff_smul_reverse_prod_rotation, envelopingValue_eq_of_basis rotationBasis,
    envelopingValue_rotation_tripod_map, map_neg, MulOpposite.unop_neg, rotationAntipode_casimir,
    hm, neg_smul, one_smul, neg_neg]

/-- With the products taken against the order of the legs, the sum for a diagram without
trivalent vertices on two legs, for any homogeneous basis of the rotation algebra with the dot
product, is still the Casimir element `e₀² + e₁² + e₂²`. -/
theorem sum_tensorCoeff_smul_reverse_prod_rotation_strut {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : rotation.HomogeneousBasis ι) {n m : ℕ} (hn : n = 0) (hm : m = 2)
    (D : Diagram (Fin n) (Fin m)) :
    ∑ a : Fin m → ι, rotation.tensorCoeff dotForm b D a •
        (List.ofFn fun i => UniversalEnveloping.ι rotation (b.basis (a i))).reverse.prod =
      UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] := by
  subst hn hm
  have h2 : (-1 : ℚ) ^ 2 = 1 := by norm_num
  rw [sum_tensorCoeff_smul_reverse_prod_rotation, envelopingValue_eq_of_basis rotationBasis,
    envelopingValue_eq_sum_casimirMatrix dotForm rotationBasis rfl rfl,
    sum_smul_ι_mul_ι_rotationBasis _ 1 casimirMatrix_dotForm_rotationBasis, one_smul,
    rotationAntipode_casimir, h2, one_smul]

end Witness

end LieSuperalgebraB
