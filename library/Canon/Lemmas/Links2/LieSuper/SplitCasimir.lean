/-
The split Casimir operator: formulas in a homogeneous basis, and invariance.
-/
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.Links2.LieSuper.GeneralLinear
import Canon.LieSuper.ExteriorCurrent
import Canon.Published2.LieSuper.SplitCasimir

/-!
# The split Casimir operator

An element `X` of degree `d` of a Lie superalgebra acts on the tensor product of two representations
by `v ⊗ w ↦ X v ⊗ w + (-1)^(d |v|) v ⊗ X w`.

## Main results

* `Published2.LieSuper.splitCasimir_eq_sum`: the operator in any homogeneous basis.
* `Published2.LieSuper.splitCasimir_tmul`: its value at a homogeneous vector.
* `Published2.LieSuper.splitCasimir_matrixForm`: the operator of the general linear Lie
  superalgebra, by matrix units.
* `Published2.LieSuper.splitCasimir_mul_tensorAction`: the operator commutes with the action of the
  Lie superalgebra.
-/

namespace Published2.LieSuper

open scoped TensorProduct
open _root_.LieSuper _root_.LieSuper.universalWeightSystem

variable {K L V W I : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I] {part : ZMod 2 → Submodule K V}
  (h : IsCompl (part 0) (part 1)) (ρ : L →ₗ[K] Module.End K V) (σ : L →ₗ[K] Module.End K W)

/-- The operator `ρ x P ^ d ⊗ σ y` as a bilinear map of `x` and `y`, where `P` is the parity. -/
private noncomputable def twisted (d : ZMod 2) : L →ₗ[K] L →ₗ[K] Module.End K (V ⊗[K] W) :=
  (TensorProduct.mapBilinear (RingHom.id K) V W V W).compl₁₂
    (LinearMap.mulRight K (parityOperator part h ^ d.val) ∘ₗ ρ) σ

private theorem sum_eq_twisted (p : I → ZMod 2) (x y : I → L) :
    ∑ i, TensorProduct.map (ρ (x i) * parityOperator part h ^ (p i).val) (σ (y i)) =
      ∑ d, ∑ i, (if p i = d then (1 : K) else 0) • twisted h ρ σ d (x i) (y i) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [twisted]

variable [FiniteDimensional K L] [DecidableEq I] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} (hB : g.IsMetrized B)

/-- **The split Casimir operator in any homogeneous basis** and its left dual basis. -/
theorem splitCasimir_eq_sum (b : g.HomogeneousBasis I) : splitCasimir hB h ρ σ =
    ∑ i, TensorProduct.map (ρ (b.basis i) * parityOperator part h ^ (b.degree i).val)
      (σ (B.dualBasis hB.nondegenerate b.basis i)) := by
  rw [splitCasimir, sum_eq_twisted h ρ σ Sigma.fst, sum_eq_twisted]
  exact Finset.sum_congr rfl fun d _ => casimir_basis_indep hB b.basis b.mem_part
    (homogeneousBasis g) (fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i)
    (twisted h ρ σ d) fun p => if p = d then 1 else 0

/-- **The value at a homogeneous vector**: `v ⊗ w` goes to the sum of the tensors
`(-1)^(|b_i| |v|) ρ(b_i) v ⊗ σ(b_i^*) w`. -/
theorem splitCasimir_tmul (b : g.HomogeneousBasis I) {d : ZMod 2} {v : V} (hv : v ∈ part d)
    (w : W) : splitCasimir hB h ρ σ (v ⊗ₜ w) =
      ∑ i, (-1 : K) ^ ((b.degree i).val * d.val) •
        (ρ (b.basis i) v ⊗ₜ[K] σ (B.dualBasis hB.nondegenerate b.basis i) w) := by
  rw [splitCasimir_eq_sum h ρ σ hB b, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (parityOperator part h ^ (b.degree i).val) v =
      (-1 : K) ^ ((b.degree i).val * d.val) • v := by
    rcases ZMod.two_eq_zero_or_one (b.degree i) with e | e
    · simp [e]
    · simp [e, ZMod.val_one, parityOperator_apply_of_mem part h hv]
  rw [TensorProduct.map_tmul, Module.End.mul_apply, hp, map_smul, TensorProduct.smul_tmul']

/-- **The split Casimir operator of the general linear Lie superalgebra**: the signed sum over all
`a` and `b` of the action of `E_ab` on the first and of `E_ba` on the second factor. -/
theorem splitCasimir_matrixForm {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
    (ρ : Matrix ι ι K →ₗ[K] Module.End K V) (σ : Matrix ι ι K →ₗ[K] Module.End K W) :
    splitCasimir (isMetrized_matrixForm ε) h ρ σ = ∑ a, ∑ b, (-1 : K) ^ (ε b).val •
      TensorProduct.map (ρ (Matrix.single a b 1) * parityOperator part h ^ (ε a + ε b).val)
        (σ (Matrix.single b a 1)) := by
  rw [splitCasimir_eq_sum h ρ σ _ (matrixUnits K ε), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dualBasis_matrixUnits, map_smul, TensorProduct.map_smul_right]
  simp [matrixUnits, Matrix.stdBasis_eq_single]

/-- The parity operator to the power of a sum of degrees. -/
theorem parityOperator_pow_add (p d : ZMod 2) : parityOperator part h ^ (p + d).val =
    parityOperator part h ^ p.val * parityOperator part h ^ d.val := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have key : parityOperator part h * parityOperator part h = 1 :=
    linearMap_ext_of_parts part h fun a v hv => by
      rw [Module.End.mul_apply, parityOperator_apply_of_mem part h hv, map_smul,
        parityOperator_apply_of_mem part h hv, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
        one_smul, Module.End.one_apply]
  rcases ZMod.two_eq_zero_or_one p with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one d with rfl | rfl <;> simp [ZMod.val_one, h11, key]

/-- An operator of degree `d` commutes with a power of the parity up to a sign. -/
theorem parityOperator_pow_mul {f : Module.End K V} {d : ZMod 2}
    (hf : ∀ a, ∀ v ∈ part a, f v ∈ part (a + d)) (p : ZMod 2) :
    parityOperator part h ^ p.val * f =
      (-1 : K) ^ (d.val * p.val) • (f * parityOperator part h ^ p.val) := by
  rcases ZMod.two_eq_zero_or_one p with rfl | rfl
  · simp
  · simpa [ZMod.val_one] using parityOperator_mul_of_degree part h hf

variable {ρ σ} {part' : ZMod 2 → Submodule K W}

/-- **Invariance.** The split Casimir operator commutes with the action of the elements of the Lie
superalgebra on the tensor product. -/
theorem splitCasimir_mul_tensorAction (hρ : g.IsModuleRepresentation part ρ)
    (hσ : g.IsModuleRepresentation part' σ) {d : ZMod 2} {X : L} (hX : X ∈ g.part d) :
    splitCasimir hB hρ.1 ρ σ * (TensorProduct.map (ρ X) 1 +
        TensorProduct.map (parityOperator part hρ.1 ^ d.val) (σ X)) =
      (TensorProduct.map (ρ X) 1 + TensorProduct.map (parityOperator part hρ.1 ^ d.val) (σ X)) *
        splitCasimir hB hρ.1 ρ σ := by
  set P := parityOperator part hρ.1
  let e := homogeneousBasis g
  let e' := B.dualBasis hB.nondegenerate e
  have he : ∀ i, e i ∈ g.part i.1 := fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i
  have he' : ∀ i, e' i ∈ g.part i.1 := dualBasis_mem_part hB.nondegenerate e hB.even he
  have key : ∀ i, (TensorProduct.map (ρ X) 1 + TensorProduct.map (P ^ d.val) (σ X)) *
        TensorProduct.map (ρ (e i) * P ^ i.1.val) (σ (e' i)) -
      TensorProduct.map (ρ (e i) * P ^ i.1.val) (σ (e' i)) *
        (TensorProduct.map (ρ X) 1 + TensorProduct.map (P ^ d.val) (σ X)) =
      TensorProduct.map (ρ (g.bracket X (e i)) * P ^ i.1.val) (σ (e' i)) +
        (-1 : K) ^ (d.val * i.1.val) •
          TensorProduct.map (ρ (e i) * P ^ (i.1 + d).val) (σ (g.bracket X (e' i))) := by
    intro i
    have hs : ((-1 : K) ^ (d.val * i.1.val)) * (-1) ^ (d.val * i.1.val) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have h1 : P ^ d.val * ρ (e i) = (-1 : K) ^ (d.val * i.1.val) • (ρ (e i) * P ^ d.val) := by
      rw [parityOperator_pow_mul hρ.1 (fun a v hv => hρ.2.1 i.1 a _ (he i) v hv) d,
        mul_comm i.1.val]
    have h2 : P ^ i.1.val * ρ X = (-1 : K) ^ (d.val * i.1.val) • (ρ X * P ^ i.1.val) :=
      parityOperator_pow_mul hρ.1 (fun a v hv => hρ.2.1 d a _ hX v hv) i.1
    have h4 : P ^ (i.1 + d).val = P ^ i.1.val * P ^ d.val := parityOperator_pow_add hρ.1 i.1 d
    have h3 : P ^ d.val * P ^ i.1.val = P ^ i.1.val * P ^ d.val := by
      rw [← pow_add, ← pow_add, add_comm]
    rw [hρ.2.2 d i.1 X _ hX (he i), hσ.2.2 d i.1 X _ hX (he' i), h4]
    simp only [add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one, mul_assoc, h2]
    rw [← mul_assoc (P ^ d.val), h1, smul_mul_assoc, mul_assoc (ρ (e i)), h3]
    have hM : ∀ (f : Module.End K V) (f' : Module.End K W), TensorProduct.map f f' =
        TensorProduct.mapBilinear (RingHom.id K) V W V W f f' := fun _ _ => rfl
    simp only [hM, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_mul,
      smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_smul, hs, one_smul]
    abel
  refine (sub_eq_zero.1 ?_).symm
  rw [splitCasimir, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ => key i).trans ?_
  refine Eq.trans ?_ (Finset.sum_eq_zero fun q (_ : q ∈ Finset.univ) =>
    casimir_invariant hB e he hX (twisted hρ.1 ρ σ q) (fun p => if p = q then 1 else 0)
      (fun p => sign K (d * p) * if p + d = q then 1 else 0) fun p => rfl)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [twisted, P, e', Finset.sum_add_distrib, sign_mul]

end Published2.LieSuper
