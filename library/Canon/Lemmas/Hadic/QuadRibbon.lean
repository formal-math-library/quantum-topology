/-
The algebra of functions on ℤ/2 × ℤ/2 over a power series ring as a quasitriangular Hopf algebra:
its antipode and its universal R-matrix.
-/
import Canon.Hadic.Antipode
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.QuadBialgebra
import Canon.Lemmas.Hadic.QuadSub

/-!
# The functions on `ℤ/2 × ℤ/2` as a quasitriangular Hopf algebra

For the algebra `Hadic.QuadFun k` of functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`,
with the coproduct `Hadic.QuadFun.comul` of the group:

* the identity is an antipode, for the evaluation at `0` as counit (`Hadic.QuadFun.isAntipode`):
  every element of the group is its own inverse;
* the two-tensor `Hadic.QuadFun.rMatrix k = ∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b` is a universal R-matrix
  (`Hadic.QuadFun.isUniversalRMatrix`).

The R-matrix is `1 - 2 e ⊗̂ e'` for the indicator functions `e`, `e'` of the elements with first
coordinate `1` and with second coordinate `1`; these are idempotents with
`Δ e = e ⊗̂ 1 + 1 ⊗̂ e - 2 e ⊗̂ e`, from which the two hexagon identities follow.
-/

open PowerSeries TensorProduct

namespace Hadic.QuadFun

open Quad

variable (k : Type*) [CommRing k]

/-- The value of the form `ev_c ⊗̂ ev_d` on a combination of the tensors `δ_a ⊗̂ δ_b` is the
coefficient of `δ_c ⊗̂ δ_d`. -/
theorem completedTensorForm_proj_sum_smul_tmul (u : Quad → Quad → k⟦X⟧) (c d : Quad) :
    completedTensorForm k (LinearMap.proj c) (LinearMap.proj d)
      (∑ a, ∑ b, u a b • tmul k (dirac k a) (dirac k b)) = u c d := by
  rw [map_sum, Finset.sum_eq_single c]
  · rw [map_sum, Finset.sum_eq_single d]
    · rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
        dirac_apply, dirac_apply, if_pos rfl, if_pos rfl, mul_one, smul_eq_mul, mul_one]
    · intro b _ hb
      rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
        dirac_apply k b d, if_neg (Ne.symm hb), mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ d) h
  · intro a _ ha
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, completedTensorForm_tmul, LinearMap.proj_apply, LinearMap.proj_apply,
      dirac_apply k a c, if_neg (Ne.symm ha), zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The indicator function of the elements of `ℤ/2 × ℤ/2` with first coordinate `1`. -/
noncomputable def fstOne : QuadFun k := fun a => ((a.1.val : ℤ) : k⟦X⟧)

/-- The indicator function of the elements of `ℤ/2 × ℤ/2` with second coordinate `1`. -/
noncomputable def sndOne : QuadFun k := fun a => ((a.2.val : ℤ) : k⟦X⟧)

/-- The indicator function of the elements with first coordinate `1` is an idempotent. -/
theorem fstOne_mul_fstOne : fstOne k * fstOne k = fstOne k := by
  funext a
  have h : ∀ a : Quad, (a.1.val : ℤ) * (a.1.val : ℤ) = (a.1.val : ℤ) := by decide
  change ((a.1.val : ℤ) : k⟦X⟧) * ((a.1.val : ℤ) : k⟦X⟧) = ((a.1.val : ℤ) : k⟦X⟧)
  rw [← Int.cast_mul, h]

/-- The indicator function of the elements with second coordinate `1` is an idempotent. -/
theorem sndOne_mul_sndOne : sndOne k * sndOne k = sndOne k := by
  funext a
  have h : ∀ a : Quad, (a.2.val : ℤ) * (a.2.val : ℤ) = (a.2.val : ℤ) := by decide
  change ((a.2.val : ℤ) : k⟦X⟧) * ((a.2.val : ℤ) : k⟦X⟧) = ((a.2.val : ℤ) : k⟦X⟧)
  rw [← Int.cast_mul, h]

/-- The universal R-matrix is `1 - 2 e ⊗̂ e'`, where `e` and `e'` are the indicator functions of
the elements with first coordinate `1` and with second coordinate `1`. -/
theorem rMatrix_eq :
    rMatrix k = 1 + (-2 : k⟦X⟧) • tmul k (fstOne k) (sndOne k) := by
  refine completedTensor_ext k fun c d => ?_
  rw [rMatrix, completedTensorForm_proj_sum_smul_tmul, map_add, map_smul, ← tmul_one_one,
    completedTensorForm_tmul, completedTensorForm_tmul, smul_eq_mul]
  have h : ∀ c d : Quad, sgn c d = 1 * 1 + (-2) * ((c.1.val : ℤ) * (d.2.val : ℤ)) := by decide
  change (sgn c d : k⟦X⟧) = (1 : k⟦X⟧) * 1 + (-2 : k⟦X⟧) *
    (((c.1.val : ℤ) : k⟦X⟧) * ((d.2.val : ℤ) : k⟦X⟧))
  rw [h c d]
  push_cast
  ring

/-- The coproduct of the indicator function `e` of the elements with first coordinate `1` is
`e ⊗̂ 1 + 1 ⊗̂ e - 2 e ⊗̂ e`. -/
theorem comul_fstOne :
    comul k (fstOne k) = tmul k (fstOne k) 1 + tmul k 1 (fstOne k) +
      (-2 : k⟦X⟧) • tmul k (fstOne k) (fstOne k) := by
  refine completedTensor_ext k fun c d => ?_
  rw [completedTensorForm_proj_comul, map_add, map_add, map_smul, completedTensorForm_tmul,
    completedTensorForm_tmul, completedTensorForm_tmul]
  have h : ∀ c d : Quad, ((c + d).1.val : ℤ) = (c.1.val : ℤ) * 1 + 1 * (d.1.val : ℤ) +
      (-2) * ((c.1.val : ℤ) * (d.1.val : ℤ)) := by decide
  change (((c + d).1.val : ℤ) : k⟦X⟧) = ((c.1.val : ℤ) : k⟦X⟧) * 1 + 1 * ((d.1.val : ℤ) : k⟦X⟧) +
    (-2 : k⟦X⟧) • (((c.1.val : ℤ) : k⟦X⟧) * ((d.1.val : ℤ) : k⟦X⟧))
  rw [h c d]
  push_cast
  ring

/-- The coproduct of the indicator function `e'` of the elements with second coordinate `1` is
`e' ⊗̂ 1 + 1 ⊗̂ e' - 2 e' ⊗̂ e'`. -/
theorem comul_sndOne :
    comul k (sndOne k) = tmul k (sndOne k) 1 + tmul k 1 (sndOne k) +
      (-2 : k⟦X⟧) • tmul k (sndOne k) (sndOne k) := by
  refine completedTensor_ext k fun c d => ?_
  rw [completedTensorForm_proj_comul, map_add, map_add, map_smul, completedTensorForm_tmul,
    completedTensorForm_tmul, completedTensorForm_tmul]
  have h : ∀ c d : Quad, ((c + d).2.val : ℤ) = (c.2.val : ℤ) * 1 + 1 * (d.2.val : ℤ) +
      (-2) * ((c.2.val : ℤ) * (d.2.val : ℤ)) := by decide
  change (((c + d).2.val : ℤ) : k⟦X⟧) = ((c.2.val : ℤ) : k⟦X⟧) * 1 + 1 * ((d.2.val : ℤ) : k⟦X⟧) +
    (-2 : k⟦X⟧) • (((c.2.val : ℤ) : k⟦X⟧) * ((d.2.val : ℤ) : k⟦X⟧))
  rw [h c d]
  push_cast
  ring

/-- In an algebra, `(1 - 2 p) (1 - 2 q) = 1 - 2 (p + q - 2 w)` when `p q = w`. -/
theorem one_sub_two_smul_mul {T : Type*} [Ring T] [Algebra k⟦X⟧ T] {p q w : T} (h : p * q = w) :
    (1 + (-2 : k⟦X⟧) • p) * (1 + (-2 : k⟦X⟧) • q) =
      1 + (-2 : k⟦X⟧) • (p + q + (-2 : k⟦X⟧) • w) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, h]
  rw [smul_add, smul_add]
  abel


/-- The universal R-matrix is its own inverse. -/
theorem rMatrix_mul_rMatrix : rMatrix k * rMatrix k = 1 := by
  have h : tmul k (fstOne k) (sndOne k) * tmul k (fstOne k) (sndOne k) =
      tmul k (fstOne k) (sndOne k) := by
    rw [tmul_mul_tmul, fstOne_mul_fstOne, sndOne_mul_sndOne]
  rw [rMatrix_eq, one_sub_two_smul_mul k h, ← two_smul k⟦X⟧ (tmul k (fstOne k) (sndOne k)),
    ← add_smul, smul_smul]
  norm_num

/-- The flip of the coproduct of a function is its coproduct: the group is commutative. -/
theorem completedTensorComm_comul (x : QuadFun k) :
    completedTensorComm k (QuadFun k) (QuadFun k) (comul k x) = comul k x := by
  rw [comul_apply, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, completedTensorComm_tmul, add_comm]

/-- The universal R-matrix commutes with the coproduct of a function. -/
theorem rMatrix_mul_comul (x : QuadFun k) : rMatrix k * comul k x = comul k x * rMatrix k := by
  rw [comul_apply, rMatrix, sum_smul_tmul_mul, sum_smul_tmul_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]

/-- The image of the universal R-matrix under a map `f ⊗̂ g` is `1 - 2 f(e) ⊗̂ g(e')`. -/
theorem completedTensorMap_rMatrix {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B']
    [Algebra k⟦X⟧ B'] (f : QuadFun k →ₐ[k⟦X⟧] A') (g : QuadFun k →ₐ[k⟦X⟧] B') :
    completedTensorMap k f g (rMatrix k) =
      1 + (-2 : k⟦X⟧) • tmul k (f (fstOne k)) (g (sndOne k)) := by
  rw [rMatrix_eq, map_add, map_one, map_smul, completedTensorMap_tmul]

/-- `(1 - 2 p ⊗̂ b) (1 - 2 q ⊗̂ b) = 1 - 2 (p + q - 2 p q) ⊗̂ b` for an idempotent `b`. -/
theorem one_sub_two_smul_tmul_mul {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B']
    [Algebra k⟦X⟧ B'] (p q : A') {b : B'} (hb : b * b = b) :
    (1 + (-2 : k⟦X⟧) • tmul k p b) * (1 + (-2 : k⟦X⟧) • tmul k q b) =
      1 + (-2 : k⟦X⟧) • tmul k (p + q + (-2 : k⟦X⟧) • (p * q)) b := by
  have h : tmul k p b * tmul k q b = tmul k (p * q) b := by rw [tmul_mul_tmul, hb]
  rw [one_sub_two_smul_mul k h, add_tmul, add_tmul, smul_tmul]

/-- `(1 - 2 a ⊗̂ p) (1 - 2 a ⊗̂ q) = 1 - 2 a ⊗̂ (p + q - 2 p q)` for an idempotent `a`. -/
theorem one_sub_two_smul_tmul_mul' {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B']
    [Algebra k⟦X⟧ B'] {a : A'} (ha : a * a = a) (p q : B') :
    (1 + (-2 : k⟦X⟧) • tmul k a p) * (1 + (-2 : k⟦X⟧) • tmul k a q) =
      1 + (-2 : k⟦X⟧) • tmul k a (p + q + (-2 : k⟦X⟧) • (p * q)) := by
  have h : tmul k a p * tmul k a q = tmul k a (p * q) := by rw [tmul_mul_tmul, ha]
  rw [one_sub_two_smul_mul k h, tmul_add, tmul_add, tmul_smul]


/-- The two-tensor `∑ (-1)^(a₁ b₂) • δ_a ⊗̂ δ_b` is a universal R-matrix for the coproduct of the
group `ℤ/2 × ℤ/2`. -/
theorem isUniversalRMatrix : IsUniversalRMatrix k (comul k) (rMatrix k) where
  isUnit := ⟨⟨rMatrix k, rMatrix k, rMatrix_mul_rMatrix k, rMatrix_mul_rMatrix k⟩, rfl⟩
  mul_comul := fun x => by rw [completedTensorComm_comul, rMatrix_mul_comul]
  comul_fst := by
    have h : comul k (fstOne k) = inl k (QuadFun k) (QuadFun k) (fstOne k) +
        inr k (QuadFun k) (QuadFun k) (fstOne k) + (-2 : k⟦X⟧) •
          (inl k (QuadFun k) (QuadFun k) (fstOne k) *
            inr k (QuadFun k) (QuadFun k) (fstOne k)) := by
      rw [inl_mul_inr, inl_apply, inr_apply, comul_fstOne]
    have hA := completedTensorMap_rMatrix k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
    have hB := completedTensorMap_rMatrix k (inl k (QuadFun k) (QuadFun k))
      (AlgHom.id k⟦X⟧ (QuadFun k))
    have hC := completedTensorMap_rMatrix k (inr k (QuadFun k) (QuadFun k))
      (AlgHom.id k⟦X⟧ (QuadFun k))
    have hM := one_sub_two_smul_tmul_mul k (inl k (QuadFun k) (QuadFun k) (fstOne k))
      (inr k (QuadFun k) (QuadFun k) (fstOne k)) (sndOne_mul_sndOne k)
    exact hA.trans ((congrArg (fun z => 1 + (-2 : k⟦X⟧) • tmul k z (sndOne k)) h).trans
      (hM.symm.trans (congrArg₂ (· * ·) hB.symm hC.symm)))
  comul_snd := by
    have h : comul k (sndOne k) = inr k (QuadFun k) (QuadFun k) (sndOne k) +
        inl k (QuadFun k) (QuadFun k) (sndOne k) + (-2 : k⟦X⟧) •
          (inr k (QuadFun k) (QuadFun k) (sndOne k) *
            inl k (QuadFun k) (QuadFun k) (sndOne k)) := by
      rw [inr_mul_inl, inl_apply, inr_apply, comul_sndOne, add_comm (tmul k (sndOne k) 1)]
    have hA := completedTensorMap_rMatrix k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)
    have hB := completedTensorMap_rMatrix k (AlgHom.id k⟦X⟧ (QuadFun k))
      (inr k (QuadFun k) (QuadFun k))
    have hC := completedTensorMap_rMatrix k (AlgHom.id k⟦X⟧ (QuadFun k))
      (inl k (QuadFun k) (QuadFun k))
    have hM := one_sub_two_smul_tmul_mul' k (fstOne_mul_fstOne k)
      (inr k (QuadFun k) (QuadFun k) (sndOne k)) (inl k (QuadFun k) (QuadFun k) (sndOne k))
    exact hA.trans ((congrArg (fun z => 1 + (-2 : k⟦X⟧) • tmul k (fstOne k) z) h).trans
      (hM.symm.trans (congrArg₂ (· * ·) hB.symm hC.symm)))

attribute [local instance] isAdicComplete

/-- The product of the two legs of the coproduct of a function is its value at `0` times the
unit: every element of the group is its own inverse. -/
theorem mulMap_comul (x : QuadFun k) :
    mulMap k LinearMap.id LinearMap.id (comul k x) = algebraMap k⟦X⟧ (QuadFun k) (x 0) := by
  have h : ∀ a b : Quad, mulMap k LinearMap.id LinearMap.id (tmul k (dirac k a) (dirac k b)) =
      if a = b then dirac k a else 0 := fun a b => by
    rw [mulMap, tmul, completionLinearLift_toCompletion]
    change dirac k a * dirac k b = _
    rw [dirac_mul_dirac]
  rw [comul_apply]
  simp only [map_sum, map_smul, h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  have h2 : ∀ a : Quad, a + a = 0 := by decide
  simp only [h2]
  rw [← Finset.smul_sum, sum_dirac, Algebra.algebraMap_eq_smul_one]

/-- The identity is an antipode for the coproduct of the group `ℤ/2 × ℤ/2` and the evaluation
at `0` as counit, which satisfy the bialgebra axioms. -/
theorem isAntipode :
    IsAntipode k (comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id :=
  ⟨isBialgebra k, fun x => ⟨mulMap_comul k x, mulMap_comul k x⟩, Function.bijective_id⟩

end Hadic.QuadFun
