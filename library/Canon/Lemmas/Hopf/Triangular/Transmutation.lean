/-
The transmuted comultiplication of a triangular Hopf algebra: its laws.
-/
import Canon.Hopf.LMinus
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.RMatrix

/-!
# The braided comultiplication of a triangular Hopf algebra

Let `R = ∑ a ⊗ b` be a universal R-matrix of a Hopf algebra `A`. The map
`∇ = Hopf.dualBraidedComul R` is a coassociative comultiplication that commutes with the adjoint
action. If `R` is triangular it is invariant under the symmetry of adjoint modules.

* `Hopf.Triangular.dualBraidedComul_eq_sum`: `∇x = ∑ x₁ S(b) ⊗ (a ▷ x₂)`.
* `Hopf.Triangular.counit_dualBraidedComul`: the counit laws.
* `Hopf.Triangular.dualBraidedComul_adjoint`: equivariance.
* `Hopf.Triangular.coassoc_dualBraidedComul`: coassociativity.
* `Hopf.Triangular.comm_adjointPair_dualBraidedComul`: cocommutativity.
-/

open Coalgebra TensorProduct HopfAlgebra
open LinearMap (mulLeft mulRight)

namespace Hopf.Triangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {s : Finset (A × A)}

/-- The hexagon `(Δ ⊗ id) R = R₁₃ R₂₃` on a sum of pure tensors. -/
theorem sum_comul_fst_eq (hR : IsUniversalRMatrix k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, comul (R := k) i.1 ⊗ₜ[k] i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (i.1 ⊗ₜ[k] j.1) ⊗ₜ[k] (i.2 * j.2) := by
  have h := hR.comul_fst
  conv_lhs at h => rw [hs]
  conv_rhs at h => rw [hs]
  simp only [map_sum, LinearMap.rTensor_tmul, leg13_tmul, leg23_tmul, Finset.sum_mul,
    Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  rw [h, Finset.sum_comm]

/-- The hexagon `(id ⊗ Δ) R = R₁₃ R₁₂` on a sum of pure tensors. -/
theorem sum_comul_snd_eq (hR : IsUniversalRMatrix k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, i.1 ⊗ₜ[k] comul (R := k) i.2 =
      ∑ i ∈ s, ∑ j ∈ s, (j.1 * i.1) ⊗ₜ[k] (i.2 ⊗ₜ[k] j.2) := by
  have h := congrArg (TensorProduct.assoc k A A A) hR.comul_snd
  rw [LinearEquiv.apply_symm_apply] at h
  conv_lhs at h => rw [hs]
  conv_rhs at h => rw [hs]
  simp only [map_sum, LinearMap.lTensor_tmul, leg13_tmul, leg12_tmul, Finset.sum_mul,
    Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.assoc_tmul] at h
  rw [h, Finset.sum_comm]

/-- `R₂₁ R = 1` on a sum of pure tensors. -/
theorem sum_flip_mul_eq (hR : IsTriangular k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, ∑ j ∈ s, (i.2 * j.1) ⊗ₜ[k] (i.1 * j.2) = (1 : A) ⊗ₜ[k] (1 : A) := by
  have h := hR.flip_mul
  rw [hs] at h
  simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def] at h
  rw [← h, Finset.sum_comm]

/-- `(S ⊗ S) R = R` on a sum of pure tensors. -/
theorem sum_antipode_tmul_antipode_eq (hR : IsUniversalRMatrix k R)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, antipode k i.1 ⊗ₜ[k] antipode k i.2 = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2 := by
  have h := hR.map_antipode
  rw [hs] at h
  simpa [map_sum] using h

/-- `(ε ⊗ id) R = 1` on a sum of pure tensors. -/
theorem sum_counit_fst_smul (hR : IsUniversalRMatrix k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, counit (R := k) i.1 • i.2 = (1 : A) := by
  have h := hR.lid_counit_rTensor
  rw [hs] at h
  simpa [map_sum] using h

/-- `(id ⊗ ε) R = 1` on a sum of pure tensors. -/
theorem sum_counit_snd_smul (hR : IsUniversalRMatrix k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∑ i ∈ s, counit (R := k) i.2 • i.1 = (1 : A) := by
  have h := hR.rid_counit_lTensor
  rw [hs] at h
  simpa [map_sum] using h

/-- The counit of `x ▷ y` is `ε(x) ε(y)`. -/
theorem counit_adjoint_apply (x y : A) :
    counit (R := k) (adjoint k x y) = counit (R := k) x * counit (R := k) y := by
  have h : counit (R := k) (∑ i ∈ (ℛ k x).index,
      (ℛ k x).left i * antipode k ((ℛ k x).right i)) = counit (R := k) x := by
    rw [sum_mul_antipode_eq_smul (ℛ k x)]
    simp
  rw [adjoint_eq_sum]
  simp only [map_sum, Bialgebra.counit_mul, counit_antipode] at h ⊢
  rw [← h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑ S(h₁) (h₂ ▷ z) = z S(h)`. -/
theorem sum_antipode_mul_adjoint (h z : A) :
    LinearMap.mul' k A (TensorProduct.map (antipode k) ((adjoint k).flip z) (comul h)) =
      z * antipode k h := by
  let G : A ⊗[k] (A ⊗[k] A) →ₗ[k] A :=
    LinearMap.mul' k A ∘ₗ TensorProduct.map (antipode k) (adjointAux k z)
  have h' := congrArg G
    (sum_tmul_tmul_eq (ℛ k h) (fun i => ℛ k ((ℛ k h).left i)) (fun i => ℛ k ((ℛ k h).right i)))
  conv_lhs => rw [← (ℛ k h).eq]
  simp only [G, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    adjointAux_tmul, LinearMap.flip_apply, adjoint_eq_sum, Finset.mul_sum] at h' ⊢
  rw [← h']
  simp only [← mul_assoc, ← Finset.sum_mul, sum_antipode_mul_eq_smul]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc, smul_mul_assoc, one_mul, ← mul_smul_comm, ← map_smul], ← Finset.mul_sum,
    ← map_sum, sum_counit_smul]

/-- For `R = ∑ a ⊗ b`, `∇x = ∑ (b ▷ x₂) ⊗ a x₁`. -/
theorem dualBraidedComul_eq_sum_adjoint_tmul (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (x : A) :
    dualBraidedComul R x = ∑ i ∈ s,
      TensorProduct.map (adjoint k i.2) (mulLeft k i.1) (TensorProduct.comm k A A (comul x)) := by
  conv_lhs => rw [hs]
  simp only [dualBraidedComul, LinearMap.comp_apply, map_sum, LinearMap.sum_apply,
    TensorProduct.mk_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul l r => simp
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]

/-- For `R = ∑ a ⊗ b`, `∇x = ∑ x₁ S(b) ⊗ (a ▷ x₂)`. -/
theorem dualBraidedComul_eq_sum (hR : IsUniversalRMatrix k R)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (x : A) :
    dualBraidedComul R x = ∑ i ∈ s,
      TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) (comul x) := by
  have hL : ∀ X : A ⊗[k] A,
      ∑ i ∈ s, TensorProduct.map (adjoint k i.2) (mulLeft k i.1) (TensorProduct.comm k A A X) =
        ∑ j ∈ s, ((1 : A) ⊗ₜ[k] j.1) *
          (TensorProduct.comm k A A R * TensorProduct.comm k A A X) *
          (antipode k j.2 ⊗ₜ[k] (1 : A)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul w y =>
      let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
        TensorProduct.map (adjointAux k y) (mulRight k w) ∘ₗ
          (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap
      have h := congrArg F (sum_comul_snd_eq hR hs)
      simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, adjointAux_tmul, LinearMap.mulRight_apply] at h
      conv_rhs => rw [hs]
      simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.mulLeft_apply, Finset.sum_mul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, adjoint_apply]
      rw [h, Finset.sum_comm]
      simp only [mul_assoc]
    | add u v hu hv =>
      simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hu, hv]
  have hflip : TensorProduct.comm k A A R =
      ∑ j ∈ s, antipode k j.2 ⊗ₜ[k] antipode k j.1 := by
    conv_lhs => rw [← hR.map_antipode, hs]
    simp [map_sum]
  have hR' : ∀ X : A ⊗[k] A,
      ∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) X =
        ∑ j ∈ s, ((1 : A) ⊗ₜ[k] j.1) * (X * TensorProduct.comm k A A R) *
          (antipode k j.2 ⊗ₜ[k] (1 : A)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul w y =>
      let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
        TensorProduct.map (mulLeft k w ∘ₗ antipode k) (adjointAux k y) ∘ₗ
          (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
      have h := congrArg F (sum_comul_fst_eq hR hs)
      simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, adjointAux_tmul, LinearMap.mulLeft_apply,
        antipode_mul_antidistrib] at h
      rw [hflip]
      simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, adjoint_apply, Finset.sum_mul,
        Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [h]
      simp only [mul_assoc]
    | add u v hu hv =>
      simp only [map_add, mul_add, add_mul, Finset.sum_add_distrib, hu, hv]
  have hc : TensorProduct.comm k A A R * TensorProduct.comm k A A (comul x) =
      comul x * TensorProduct.comm k A A R := by
    have h := congrArg (TensorProduct.comm k A A) (hR.mul_comul x)
    rwa [comm_mul, comm_mul, TensorProduct.comm_comm] at h
  rw [dualBraidedComul_eq_sum_adjoint_tmul hs, hL, hR', hc]

/-- The counit is a counit for `∇`. -/
theorem counit_dualBraidedComul (hR : IsUniversalRMatrix k R) (x : A) :
    TensorProduct.lid k A ((counit (R := k)).rTensor A (dualBraidedComul R x)) = x ∧
      TensorProduct.rid k A ((counit (R := k)).lTensor A (dualBraidedComul R x)) = x := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  rw [dualBraidedComul_eq_sum hR hs]
  constructor
  · have h : ∀ X : A ⊗[k] A, TensorProduct.lid k A ((counit (R := k)).rTensor A (∑ i ∈ s,
        TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) X)) =
        adjoint k (∑ i ∈ s, counit (R := k) i.2 • i.1)
          (TensorProduct.lid k A ((counit (R := k)).rTensor A X)) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp [map_sum, mul_smul, Bialgebra.counit_mul, Finset.smul_sum, LinearMap.sum_apply]
      | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
    rw [h, sum_counit_snd_smul hR hs, adjoint_one_left, rTensor_counit_comul]
    simp
  · have h : ∀ X : A ⊗[k] A, TensorProduct.rid k A ((counit (R := k)).lTensor A (∑ i ∈ s,
        TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) X)) =
        TensorProduct.rid k A ((counit (R := k)).lTensor A X) *
          antipode k (∑ i ∈ s, counit (R := k) i.1 • i.2) := by
      intro X
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        simp only [map_sum, TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          LinearMap.mulRight_apply, counit_adjoint_apply, map_smul, Finset.mul_sum,
          mul_smul_comm, smul_mul_assoc, smul_smul]
      | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, add_mul, hu, hv]
    rw [h, sum_counit_fst_smul hR hs, antipode_one, mul_one, lTensor_counit_comul]
    simp

/-- Quasi-cocommutativity `R Δ(h) = Δᵒᵖ(h) R` on sums of pure tensors. -/
theorem sum_mul_comul_eq (hR : IsUniversalRMatrix k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (h : A) :
    ∑ i ∈ s, ∑ p ∈ (ℛ k h).index, (i.1 * (ℛ k h).left p) ⊗ₜ[k] (i.2 * (ℛ k h).right p) =
      ∑ i ∈ s, ∑ p ∈ (ℛ k h).index, ((ℛ k h).right p * i.1) ⊗ₜ[k] ((ℛ k h).left p * i.2) := by
  have e := hR.mul_comul h
  rw [← (ℛ k h).eq] at e
  conv_lhs at e => rw [hs]
  conv_rhs at e => rw [hs]
  simpa only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, Finset.sum_comm (s := (ℛ k h).index)] using e

/-- The pairwise adjoint action `(a ⊗ b) ▷ (y ⊗ z) = (a ▷ y) ⊗ (b ▷ z)`. -/
noncomputable def adjointPair : A ⊗[k] A →ₗ[k] A ⊗[k] A →ₗ[k] A ⊗[k] A :=
  TensorProduct.map₂ (adjoint k) (adjoint k)

/-- `adjointPair` on pure tensors. -/
@[simp] theorem adjointPair_tmul (a b y z : A) :
    adjointPair (a ⊗ₜ[k] b) (y ⊗ₜ[k] z) = adjoint k a y ⊗ₜ[k] adjoint k b z := by
  simp [adjointPair]

/-- The braided comultiplication is invariant under the symmetry `y ⊗ z ↦ ∑ (b ▷ z) ⊗ (a ▷ y)`
of a triangular structure. -/
theorem comm_adjointPair_dualBraidedComul (hR : IsTriangular k R) (x : A) :
    TensorProduct.comm k A A (adjointPair R (dualBraidedComul R x)) = dualBraidedComul R x := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  conv_rhs => rw [dualBraidedComul_eq_sum_adjoint_tmul hs]
  rw [dualBraidedComul_eq_sum hR.toIsUniversalRMatrix hs]
  conv_lhs => rw [hs]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [map_add, Finset.sum_add_distrib, hu, hv]
  | tmul w y =>
    simp only [map_sum, LinearMap.sum_apply, TensorProduct.map_tmul, adjointPair_tmul,
      TensorProduct.comm_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    have h1 : ∀ i : A × A, ∑ j ∈ s,
        adjoint k j.2 (adjoint k i.1 y) ⊗ₜ[k] adjoint k j.1 (w * antipode k i.2) =
        ∑ j ∈ s, ∑ m ∈ s, adjoint k (j.2 * (m.2 * i.1)) y ⊗ₜ[k]
          (j.1 * w * antipode k (m.1 * i.2)) := by
      intro i
      let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
        TensorProduct.map ((adjoint k).flip y ∘ₗ mulRight k i.1)
          (adjointAux k (w * antipode k i.2)) ∘ₗ
          (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
      have h := congrArg F (sum_comul_fst_eq hR.toIsUniversalRMatrix hs)
      simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        TensorProduct.map_tmul, adjointAux_tmul, LinearMap.flip_apply,
        LinearMap.mulRight_apply] at h
      simp only [adjoint_apply (R := k) _ (w * antipode k i.2), ← adjoint_mul_left]
      rw [h]
      simp only [antipode_mul_antidistrib, mul_assoc]
    have h2 : ∀ j : A × A, ∑ m ∈ s, ∑ i ∈ s, adjoint k (j.2 * (m.2 * i.1)) y ⊗ₜ[k]
        (j.1 * w * antipode k (m.1 * i.2)) = adjoint k j.2 y ⊗ₜ[k] (j.1 * w) := by
      intro j
      let G : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
        TensorProduct.map ((adjoint k).flip y ∘ₗ mulLeft k j.2)
          (mulLeft k (j.1 * w) ∘ₗ antipode k)
      have h := congrArg G (sum_flip_mul_eq hR hs)
      simp only [G, map_sum, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.mulLeft_apply, antipode_one, mul_one] at h
      exact h
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact h2 j

/-- `∑ Δ(h₁) ⊗ Δ(h₂)` regrouped as `∑ h₁ ⊗ (Δ ⊗ id) Δ(h₂)`. -/
theorem assoc_map_comul_comul (h : A) :
    TensorProduct.assoc k A A (A ⊗[k] A)
        (TensorProduct.map (comul (R := k)) (comul (R := k)) (comul (R := k) h)) =
      TensorProduct.map LinearMap.id ((TensorProduct.assoc k A A A).toLinearMap ∘ₗ
        (comul (R := k)).rTensor A ∘ₗ comul) (comul (R := k) h) := by
  have h1 : TensorProduct.map (comul (R := k) (A := A)) (comul (R := k)) (comul (R := k) h) =
      (comul (R := k)).lTensor (A ⊗[k] A) ((TensorProduct.assoc k A A A).symm
        ((comul (R := k)).lTensor A (comul (R := k) h))) := by
    rw [coassoc_symm_apply]
    induction comul (R := k) h using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp
  rw [h1]
  simp only [Coalgebra.coassoc]
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.comp_apply]
    induction comul (R := k) v using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul y z => simp

/-- The braided comultiplication commutes with the adjoint action. -/
theorem dualBraidedComul_adjoint (hR : IsUniversalRMatrix k R) (h x : A) :
    dualBraidedComul R (adjoint k h x) = adjointPair (comul h) (dualBraidedComul R x) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have e : comul (R := k) (adjoint k h x) = ∑ l ∈ (ℛ k h).index, comul (R := k) ((ℛ k h).left l) *
      comul (R := k) x * comul (R := k) (antipode k ((ℛ k h).right l)) := by
    rw [adjoint_eq_sum, map_sum]
    simp only [Bialgebra.comul_mul]
  rw [dualBraidedComul_eq_sum hR hs, dualBraidedComul_eq_sum hR hs, e]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv =>
    simp only [mul_add, add_mul, Finset.sum_add_distrib, map_add, hu, hv]
  | tmul u v =>
    calc ∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1)
          (∑ l ∈ (ℛ k h).index, comul (R := k) ((ℛ k h).left l) * (u ⊗ₜ[k] v) *
            comul (R := k) (antipode k ((ℛ k h).right l)))
        = ∑ i ∈ s, ∑ l ∈ (ℛ k h).index, ∑ q ∈ (ℛ k ((ℛ k h).right l)).index,
            ((ℛ k h).left l * u * antipode k (i.2 * (ℛ k ((ℛ k h).right l)).right q)) ⊗ₜ[k]
              adjoint k (i.1 * (ℛ k ((ℛ k h).right l)).left q) v := by
          refine Finset.sum_congr rfl fun i _ => ?_
          let G : A ⊗[k] (A ⊗[k] (A ⊗[k] A)) →ₗ[k] A ⊗[k] A :=
            TensorProduct.map (LinearMap.mul' k A ∘ₗ TensorProduct.map (mulRight k u)
                (antipode k ∘ₗ mulLeft k i.2)) (adjoint k i.1 ∘ₗ adjointAux k v) ∘ₗ
              (TensorProduct.assoc k A A (A ⊗[k] A)).symm.toLinearMap ∘ₗ
              ((TensorProduct.comm k (A ⊗[k] A) A).toLinearMap ∘ₗ
                (TensorProduct.assoc k A A A).symm.toLinearMap).lTensor A
          have key := congrArg G (assoc_map_comul_comul (k := k) h)
          rw [← (ℛ k h).eq] at key
          simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe] at key ⊢
          refine (Finset.sum_congr rfl fun l _ => ?_).trans (key.trans
            (Finset.sum_congr rfl fun l _ => ?_))
          · rw [← (ℛ k ((ℛ k h).left l)).eq,
              comul_antipode_eq_sum _ _ _ (ℛ k ((ℛ k h).right l)).eq.symm,
              ← (ℛ k ((ℛ k h).right l)).eq]
            simp only [G, tmul_sum, sum_tmul, map_sum, Finset.sum_mul, Finset.mul_sum,
              Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
              LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul,
              TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
              LinearMap.mulRight_apply, LinearMap.mulLeft_apply, adjointAux_tmul,
              antipode_mul_antidistrib, mul_assoc]
          · rw [← (ℛ k ((ℛ k h).right l)).eq]
            simp only [map_sum, tmul_sum, LinearMap.rTensor_tmul]
            refine Finset.sum_congr rfl fun q _ => ?_
            have hq : adjoint k (i.1 * (ℛ k ((ℛ k h).right l)).left q) v = adjoint k i.1
                (adjointAux k v (comul (R := k) ((ℛ k ((ℛ k h).right l)).left q))) := by
              rw [adjoint_mul_left, ← adjoint_apply]
            rw [hq]
            induction comul (R := k) ((ℛ k ((ℛ k h).right l)).left q)
              using TensorProduct.induction_on with
            | zero => simp [G]
            | add y z hy hz => simp only [add_tmul, tmul_add, map_add, hy, hz]
            | tmul y z => simp [G]
      _ = ∑ i ∈ s, ∑ l ∈ (ℛ k h).index, ∑ q ∈ (ℛ k ((ℛ k h).right l)).index,
            ((ℛ k h).left l * u * antipode k ((ℛ k ((ℛ k h).right l)).left q * i.2)) ⊗ₜ[k]
              adjoint k ((ℛ k ((ℛ k h).right l)).right q * i.1) v := by
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          let F : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
            TensorProduct.map (mulLeft k ((ℛ k h).left l * u) ∘ₗ antipode k)
              ((adjoint k).flip v) ∘ₗ (TensorProduct.comm k A A).toLinearMap
          have key := congrArg F (sum_mul_comul_eq hR hs ((ℛ k h).right l))
          simpa [F, map_sum, mul_assoc] using key
      _ = adjointPair (comul h) (∑ i ∈ s,
            TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) (u ⊗ₜ[k] v)) := by
          rw [← (ℛ k h).eq]
          simp only [map_sum, LinearMap.sum_apply, TensorProduct.map_tmul, adjointPair_tmul,
            LinearMap.mulRight_apply, adjoint_eq_sum _ (u * _), sum_tmul, ← adjoint_mul_left]
          refine Finset.sum_congr rfl fun i _ => ?_
          let G : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
            TensorProduct.map (LinearMap.mul' k A ∘ₗ TensorProduct.map (mulRight k u)
                (antipode k ∘ₗ mulRight k i.2)) ((adjoint k).flip v ∘ₗ mulRight k i.1) ∘ₗ
              (TensorProduct.assoc k A A A).symm.toLinearMap
          have key := congrArg G (sum_tmul_tmul_eq (ℛ k h) (fun l => ℛ k ((ℛ k h).left l))
            (fun l => ℛ k ((ℛ k h).right l)))
          simpa [G, map_sum, mul_assoc, antipode_mul_antidistrib] using key.symm

/-- The endomorphism `x ⊗ y` acting on `V ⊗ A` as `ρ(y)` on the first factor and left
multiplication by `x` on the second. -/
noncomputable def mapRep {V : Type*} [AddCommGroup V] [Module k V] (ρ : A →ₐ[k] Module.End k V) :
    A ⊗[k] A →ₐ[k] Module.End k (V ⊗[k] A) :=
  Module.endTensorEndAlgHom.comp ((Algebra.TensorProduct.map ρ (Algebra.lmul k A)).comp
    (Algebra.TensorProduct.comm k A A).toAlgHom)

/-- `mapRep` on pure tensors. -/
@[simp] theorem mapRep_tmul {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] Module.End k V) (x y : A) :
    mapRep ρ (x ⊗ₜ[k] y) = TensorProduct.map (ρ y) (mulLeft k x) := by
  ext v a
  simp [mapRep, Module.endTensorEndAlgHom_apply]

/-- The operator `∑ ρ(b) ⊗ (a ▷ z)` by which `z` acts on the last factor of `V ⊗ A` through the
symmetry. -/
noncomputable def braidLeft (R : A ⊗[k] A) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] Module.End k V) : A →ₗ[k] Module.End k (V ⊗[k] A) :=
  (mapRep ρ).toLinearMap ∘ₗ LinearMap.applyₗ R ∘ₗ LinearMap.rTensorHom A ∘ₗ (adjoint k).flip

/-- `braidLeft` on a sum of pure tensors. -/
theorem braidLeft_apply {V : Type*} [AddCommGroup V] [Module k V]
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (ρ : A →ₐ[k] Module.End k V) (z : A) :
    braidLeft R ρ z =
      ∑ i ∈ s, TensorProduct.map (ρ i.2) (mulLeft k (adjoint k i.1 z)) := by
  conv_lhs => rw [hs]
  simp [braidLeft, map_sum]

/-- The adjoint action as a representation. -/
noncomputable def adjointRep : A →ₐ[k] Module.End k A :=
  AlgHom.ofLinearMap (adjoint k) (LinearMap.ext adjoint_one_left)
    fun x y => LinearMap.ext fun z => adjoint_mul_left x y z

/-- `adjointRep` is the adjoint action. -/
@[simp] theorem adjointRep_apply (x y : A) : adjointRep (k := k) x y = adjoint k x y := rfl

/-- The braided product of adjoint modules as an operator: `p ⊗ q` sends `y ⊗ z` to
`∑ p (b ▷ y) ⊗ (a ▷ q) z`. -/
noncomputable def braidMul (R : A ⊗[k] A) : A ⊗[k] A →ₗ[k] Module.End k (A ⊗[k] A) :=
  LinearMap.mul' k _ ∘ₗ
    TensorProduct.map (LinearMap.rTensorHom A ∘ₗ LinearMap.mul k A) (braidLeft R adjointRep)

/-- The braided comultiplication is multiplicative for the braided product. -/
theorem dualBraidedComul_mul (hR : IsUniversalRMatrix k R) (x y : A) :
    dualBraidedComul R (x * y) = braidMul R (dualBraidedComul R x) (dualBraidedComul R y) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  rw [dualBraidedComul_eq_sum hR hs, dualBraidedComul_eq_sum hR hs, dualBraidedComul_eq_sum hR hs,
    Bialgebra.comul_mul]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [add_mul, map_add, LinearMap.add_apply, Finset.sum_add_distrib,
      hu, hv]
  | tmul u u' =>
    induction comul (R := k) y using TensorProduct.induction_on with
    | zero => simp
    | add w z hw hz => simp only [mul_add, map_add, Finset.sum_add_distrib, hw, hz]
    | tmul v v' =>
      simp only [braidMul, braidLeft_apply hs, map_sum, LinearMap.sum_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, Finset.mul_sum,
        Module.End.mul_apply, LinearMap.coe_rTensorHom, LinearMap.rTensor_tmul,
        LinearMap.mul_apply', LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        adjointRep_apply, Algebra.TensorProduct.tmul_mul_tmul, ← adjoint_mul_left]
      have h1 : ∀ m : A × A, ∑ i ∈ s, ∑ j ∈ s,
          (u * antipode k i.2 * adjoint k j.2 (v * antipode k m.2)) ⊗ₜ[k]
            (adjoint k (j.1 * i.1) u' * adjoint k m.1 v') =
          ∑ i ∈ s, (u * v * antipode k (i.2 * m.2)) ⊗ₜ[k]
            (adjoint k i.1 u' * adjoint k m.1 v') := by
        intro m
        let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
          TensorProduct.map
            (mulLeft k u ∘ₗ LinearMap.mul' k A ∘ₗ
              TensorProduct.map (antipode k) ((adjoint k).flip (v * antipode k m.2)))
            (mulRight k (adjoint k m.1 v') ∘ₗ (adjoint k).flip u') ∘ₗ
          (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap
        have h := congrArg F (sum_comul_snd_eq hR hs)
        simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, LinearMap.flip_apply, sum_antipode_mul_adjoint] at h
        simp only [antipode_mul_antidistrib, mul_assoc] at h ⊢
        exact h.symm
      have h2 : ∑ i ∈ s, ∑ m ∈ s, (u * v * antipode k (i.2 * m.2)) ⊗ₜ[k]
            (adjoint k i.1 u' * adjoint k m.1 v') =
          ∑ i ∈ s, (u * v * antipode k i.2) ⊗ₜ[k] adjoint k i.1 (u' * v') := by
        let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
          TensorProduct.map (mulLeft k (u * v) ∘ₗ antipode k)
            (LinearMap.mul' k A ∘ₗ
              TensorProduct.map ((adjoint k).flip u') ((adjoint k).flip v')) ∘ₗ
          (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
        have h := congrArg F (sum_comul_fst_eq hR hs)
        simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
          TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply,
          LinearMap.flip_apply] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [adjoint_mul_right, ← (ℛ k i.1).eq]
        simp [map_sum]
      exact ((Finset.sum_congr rfl fun m _ => h1 m).trans (Finset.sum_comm.trans h2)).symm

/-- The braided comultiplication is coassociative. -/
theorem coassoc_dualBraidedComul (hR : IsUniversalRMatrix k R) (x : A) :
    TensorProduct.assoc k A A A ((dualBraidedComul R).rTensor A (dualBraidedComul R x)) =
      (dualBraidedComul R).lTensor A (dualBraidedComul R x) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  let G : (A × A) → (A × A) → (A × A) → A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
    fun i j l => TensorProduct.map (mulRight k (antipode k (j.2 * l.2)))
      (TensorProduct.map (adjoint k j.1 ∘ₗ mulRight k (antipode k i.2))
        (adjoint k (l.1 * i.1)))
  have hl : ∀ u v : A, TensorProduct.assoc k A A A ((dualBraidedComul R).rTensor A
      (∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) (u ⊗ₜ[k] v))) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, G i j l
        (TensorProduct.assoc k A A A (comul (R := k) u ⊗ₜ[k] v)) := by
    intro u v
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mulRight_apply,
      dualBraidedComul_eq_sum hR hs, sum_tmul, Bialgebra.comul_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← (ℛ k u).eq]
    simp only [Finset.sum_mul, map_sum, sum_tmul]
    rw [Finset.sum_comm,
      Finset.sum_congr rfl fun i _ => Finset.sum_comm (s := s) (t := (ℛ k u).index)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    let F : A ⊗[k] (A ⊗[k] A) →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
      TensorProduct.map (mulLeft k ((ℛ k u).left p) ∘ₗ antipode k ∘ₗ mulLeft k j.2)
          (TensorProduct.map (adjoint k j.1 ∘ₗ mulLeft k ((ℛ k u).right p) ∘ₗ antipode k)
            ((adjoint k).flip v)) ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
        (TensorProduct.map ((TensorProduct.comm k A A).toLinearMap) LinearMap.id) ∘ₗ
        (TensorProduct.comm k A (A ⊗[k] A)).toLinearMap
    have h := congrArg F (sum_comul_snd_eq hR hs)
    simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul,
      LinearMap.mulLeft_apply, LinearMap.flip_apply] at h
    simp only [G, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.mulRight_apply,
      LinearMap.comp_apply]
    refine Eq.trans ?_ (h.trans ?_)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [comul_antipode, ← (ℛ k i.2).eq]
      simp only [map_sum, TensorProduct.comm_tmul, TensorProduct.map_tmul, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, sum_tmul, TensorProduct.assoc_tmul,
        LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, LinearMap.flip_apply, antipode_mul_antidistrib, mul_assoc]
    · rfl
  have hr : ∀ u v : A, (dualBraidedComul R).lTensor A
      (∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) (u ⊗ₜ[k] v)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, G i j l (u ⊗ₜ[k] comul (R := k) v) := by
    intro u v
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.mulRight_apply,
      dualBraidedComul_adjoint hR]
    let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] (A ⊗[k] A) :=
      TensorProduct.map (mulLeft k u ∘ₗ antipode k)
          ((LinearMap.applyₗ (dualBraidedComul R v)) ∘ₗ adjointPair) ∘ₗ
        (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
    have h := congrArg F (sum_comul_fst_eq hR hs)
    simp only [F, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.applyₗ_apply_apply] at h
    rw [h, dualBraidedComul_eq_sum hR hs, ← (ℛ k v).eq]
    simp only [G, map_sum, TensorProduct.map_tmul, adjointPair_tmul,
      tmul_sum, LinearMap.mulRight_apply, LinearMap.comp_apply, ← adjoint_mul_left]
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
  have key := coassoc_apply (R := k) x
  rw [dualBraidedComul_eq_sum hR hs]
  have hl' : ∀ X : A ⊗[k] A, TensorProduct.assoc k A A A ((dualBraidedComul R).rTensor A
      (∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) X)) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, G i j l
        (TensorProduct.assoc k A A A ((comul (R := k)).rTensor A X)) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
    | tmul u v => rw [hl u v, LinearMap.rTensor_tmul]
  have hr' : ∀ X : A ⊗[k] A, (dualBraidedComul R).lTensor A
      (∑ i ∈ s, TensorProduct.map (mulRight k (antipode k i.2)) (adjoint k i.1) X) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, G i j l ((comul (R := k)).lTensor A X) := by
    intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, Finset.sum_add_distrib, hu, hv]
    | tmul u v => rw [hr u v, LinearMap.lTensor_tmul]
  rw [hl', hr', key]

end Hopf.Triangular
