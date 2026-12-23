/-
Sweedler powers of a triangular Hopf algebra against powers in its transmutation.
-/
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Triangular.TransmutedPower

/-!
# Comparison of Sweedler powers with transmuted powers

For a triangular involutory Hopf algebra with `R = ∑ a ⊗ b`, the map
`f ↦ (c ↦ ∑ a₂ f(S(a₁) c b))` on linear endomorphisms is injective and carries the Sweedler powers
to the powers of the identity in the transmutation.

* `Hopf.Triangular.toSelf_pow_eq_one_iff`: the two identities have the same periods.
-/

open Coalgebra TensorProduct HopfAlgebra WithConv
open LinearMap (mulLeft mulRight)

namespace Hopf.Triangular

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {s : Finset (A × A)}

/-- For `R = ∑ a ⊗ b`, the endomorphism `c ↦ ∑ a' f(S(a) c b b')`. -/
noncomputable def compare (s : Finset (A × A)) (f : A →ₗ[k] A) : A →ₗ[k] A :=
  ∑ i ∈ s, ∑ j ∈ s,
    mulLeft k j.1 ∘ₗ f ∘ₗ mulRight k (i.2 * j.2) ∘ₗ mulLeft k (antipode k i.1)

/-- The value of `compare`. -/
theorem compare_apply (f : A →ₗ[k] A) (c : A) :
    compare s f c = ∑ i ∈ s, ∑ j ∈ s, j.1 * f (antipode k i.1 * c * (i.2 * j.2)) := by
  simp [compare, mul_assoc]

/-- `compare` is injective. -/
theorem compare_injective (hR : IsTriangular k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2)
    {f g : A →ₗ[k] A} (h : compare s f = compare s g) : f = g := by
  have key : ∀ (f : A →ₗ[k] A) (c : A), ∑ i ∈ s, ∑ j ∈ s,
      j.2 * compare s f (antipode k i.2 * c * (j.1 * i.1)) = f c := by
    intro f c
    have h1 : ∀ j m : A × A, ∑ i ∈ s, ∑ l ∈ s, j.2 * (m.1 *
        f (antipode k l.1 * (antipode k i.2 * c * (j.1 * i.1)) * (l.2 * m.2))) =
        j.2 * m.1 * f (c * (j.1 * m.2)) := by
      intro j m
      let F : A ⊗[k] A →ₗ[k] A := mulLeft k (j.2 * m.1) ∘ₗ f ∘ₗ LinearMap.mul' k A ∘ₗ
        TensorProduct.map (mulRight k (c * j.1) ∘ₗ antipode k) (mulRight k m.2)
      have e := congrArg F (sum_flip_mul_eq hR hs)
      simpa [F, map_sum, antipode_mul_antidistrib, mul_assoc] using e
    calc _ = ∑ j ∈ s, ∑ m ∈ s, j.2 * m.1 * f (c * (j.1 * m.2)) := by
          simp only [compare_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_rhs => rw [← Finset.sum_congr rfl fun m _ => h1 j m]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = f c := by
          let F : A ⊗[k] A →ₗ[k] A :=
            LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id (f ∘ₗ mulLeft k c)
          have e := congrArg F (sum_flip_mul_eq hR hs)
          simpa [F, map_sum] using e
  ext c
  rw [← key f c, h, key g c]

/-- `compare` sends the unit to the unit. -/
theorem compare_one (hR : IsTriangular k R) (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    compare s (1 : WithConv (A →ₗ[k] A)).ofConv =
      ev hR (1 : WithConv (Transmuted hR →ₗ[k] A)) := by
  ext c
  have h2 : ∑ i ∈ s, counit (R := k) i.1 * counit (R := k) i.2 = 1 := by
    have e := congrArg (counit (R := k)) (sum_counit_fst_smul hR.toIsUniversalRMatrix hs)
    simpa [map_sum] using e
  rw [compare_apply]
  calc _ = (∑ i ∈ s, counit (R := k) i.1 * counit (R := k) i.2) •
        counit (R := k) c • ∑ j ∈ s, counit (R := k) j.2 • j.1 := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [LinearMap.convOne_apply, Bialgebra.counit_mul, counit_antipode,
          Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul]
        congr 1
        ring
    _ = _ := by
        rw [h2, sum_counit_snd_smul hR.toIsUniversalRMatrix hs, one_smul, ev_one,
          Algebra.algebraMap_eq_smul_one]

/-- `∑ a₂ (id * f)(S(a₁) c b) = ∑ c₁ b₁ f(S(a) c₂ b₂)`, summand by summand. -/
theorem rTensor_comul_convMul_id (hS : IsInvolutory k A) (f : A →ₗ[k] A) (a b c : A) :
    LinearMap.mul' k A (TensorProduct.map LinearMap.id
        ((toConv LinearMap.id * toConv f).ofConv ∘ₗ mulRight k b ∘ₗ mulRight k c ∘ₗ antipode k)
        (TensorProduct.comm k A A (comul a))) =
      LinearMap.mul' k A (TensorProduct.map LinearMap.id (f ∘ₗ mulLeft k (antipode k a))
        (comul c * comul b)) := by
  let Ψ : A ⊗[k] A → (A ⊗[k] A) ⊗[k] A →ₗ[k] A := fun W =>
    LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ
      (LinearMap.mul' k A ∘ₗ TensorProduct.map LinearMap.id f ∘ₗ mulRight k W ∘ₗ
        (TensorProduct.comm k A A).toLinearMap ∘ₗ
          TensorProduct.map (antipode k) (antipode k)).rTensor A
  calc _ = Ψ (comul c * comul b) ((comul (R := k)).rTensor A (comul a)) := by
        induction comul (R := k) a using TensorProduct.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul u v => simp [Ψ, Bialgebra.comul_mul, comul_antipode, mul_assoc, map_comm]
    _ = _ := by
        rw [← coassoc_symm_apply]
        generalize comul (R := k) c * comul (R := k) b = W
        induction W using TensorProduct.induction_on with
        | zero => simp [Ψ]
        | add u v hu hv =>
          have hΨ : Ψ (u + v) = Ψ u + Ψ v := by
            ext a
            simp [Ψ, mul_add]
          simp only [hΨ, LinearMap.add_apply, map_add, ← hu, ← hv]
        | tmul y z =>
          have h1 : ∀ u v : A, Ψ (y ⊗ₜ[k] z) ((TensorProduct.assoc k A A A).symm
              ((comul (R := k)).lTensor A (u ⊗ₜ[k] v))) =
              counit (R := k) v • (y * f (antipode k u * z)) := by
            intro u v
            have h0 : LinearMap.mul' k A (TensorProduct.map LinearMap.id (antipode k)
                (TensorProduct.comm k A A (comul v))) = counit (R := k) v • (1 : A) := by
              have e := congrArg (antipode k) (sum_mul_antipode_eq_smul (ℛ k v))
              rw [map_sum, map_smul, antipode_one] at e
              simp only [antipode_mul_antidistrib, hS _] at e
              rw [← (ℛ k v).eq, ← e]
              simp [map_sum]
            rw [LinearMap.lTensor_tmul, ← one_mul (y * _), ← smul_mul_assoc, ← h0]
            induction comul (R := k) v using TensorProduct.induction_on with
            | zero => simp
            | add p q hp hq => simp only [tmul_add, map_add, add_mul, hp, hq]
            | tmul p q => simp [Ψ, mul_assoc]
          conv_lhs => rw [← (ℛ k a).eq]
          have e : ∑ i ∈ (ℛ k a).index,
              counit (R := k) ((ℛ k a).right i) • (ℛ k a).left i = a := by
            have := congrArg (TensorProduct.rid k A) (lTensor_counit_comul (R := k) a)
            conv_lhs at this => rw [← (ℛ k a).eq]
            simpa only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
              one_smul] using this
          conv_rhs => rw [← e]
          simp only [map_sum, h1]
          simp [map_sum, Finset.sum_mul, Finset.mul_sum]

/-- `∑ y S(b) ⊗ (a ▷ z)`, after two uses of `(S ⊗ S) R = R`. -/
theorem sum_map_antipode_adjoint_eq (hR : IsUniversalRMatrix k R) (hS : IsInvolutory k A)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (y z : A) :
    ∑ l ∈ s, TensorProduct.map (mulRight k (antipode k l.2)) (adjoint k l.1) (y ⊗ₜ[k] z) =
      ∑ l ∈ s, ∑ m ∈ s, (y * (m.2 * l.2)) ⊗ₜ[k] (antipode k l.1 * z * m.1) := by
  let G : (A ⊗[k] A) ⊗[k] A →ₗ[k] A ⊗[k] A :=
    TensorProduct.map (mulLeft k y ∘ₗ antipode k) (adjointAux k z) ∘ₗ
      (TensorProduct.comm k (A ⊗[k] A) A).toLinearMap
  have h := congrArg G (sum_comul_fst_eq hR hs)
  simp only [G, map_sum, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.map_tmul, adjointAux_tmul,
    LinearMap.mulLeft_apply] at h
  simp only [TensorProduct.map_tmul, LinearMap.mulRight_apply, adjoint_apply]
  rw [h]
  have hl : ∀ m : A × A, ∑ l ∈ s, (y * antipode k (l.2 * m.2)) ⊗ₜ[k]
      (l.1 * z * antipode k m.1) = ∑ l ∈ s, (y * (antipode k m.2 * l.2)) ⊗ₜ[k]
        (antipode k l.1 * z * antipode k m.1) := by
    intro m
    let H : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
      TensorProduct.map (mulLeft k y ∘ₗ mulLeft k (antipode k m.2) ∘ₗ antipode k)
        (mulRight k (antipode k m.1) ∘ₗ mulRight k z) ∘ₗ
        (TensorProduct.comm k A A).toLinearMap
    have e := congrArg H (sum_antipode_tmul_antipode_eq hR hs)
    simpa [H, map_sum, hS _, antipode_mul_antidistrib] using e.symm
  rw [Finset.sum_comm, Finset.sum_congr rfl fun m _ => hl m]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  let H : A ⊗[k] A →ₗ[k] A ⊗[k] A :=
    TensorProduct.map (mulLeft k y ∘ₗ mulRight k l.2)
      (mulLeft k (antipode k l.1 * z)) ∘ₗ (TensorProduct.comm k A A).toLinearMap
  have e := congrArg H (sum_antipode_tmul_antipode_eq hR hs)
  simpa [H, map_sum, mul_assoc] using e

/-- `∑ y b₁ f(S(a) z b₂)` is the transmuted product of the identity with `compare s f`, before
summing over `Δ c`. -/
theorem sum_mul'_map_eq_map_compare (hR : IsTriangular k R) (hS : IsInvolutory k A)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (f : A →ₗ[k] A) (y z : A) :
    ∑ i ∈ s, LinearMap.mul' k A (TensorProduct.map LinearMap.id
        (f ∘ₗ mulLeft k (antipode k i.1)) ((y ⊗ₜ[k] z) * comul i.2)) =
      LinearMap.mul' k A (TensorProduct.map LinearMap.id (compare s f) (∑ l ∈ s,
        TensorProduct.map (mulRight k (antipode k l.2)) (adjoint k l.1) (y ⊗ₜ[k] z))) := by
  let Φ : A ⊗[k] (A ⊗[k] A) →ₗ[k] A := LinearMap.mul' k A ∘ₗ
    TensorProduct.map (mulLeft k y)
        (f ∘ₗ LinearMap.mul' k A ∘ₗ
          TensorProduct.map (mulRight k z ∘ₗ antipode k) LinearMap.id) ∘ₗ
      (TensorProduct.leftComm k A A A).toLinearMap
  let T : A ⊗[k] A →ₗ[k] A ⊗[k] A := mulRight k R ∘ₗ
    mulLeft k (TensorProduct.comm k A A R) ∘ₗ (TensorProduct.comm k A A).toLinearMap
  have hT : ∀ b : A, T (comul b) = comul b := by
    intro b
    have e := congrArg (TensorProduct.comm k A A) (hR.mul_comul b)
    rw [comm_mul, comm_mul, TensorProduct.comm_comm] at e
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, e, mul_assoc, hR.flip_mul, mul_one]
  have hI := congrArg (Φ ∘ₗ T.lTensor A) (sum_comul_snd_eq hR.toIsUniversalRMatrix hs)
  simp only [map_sum, LinearMap.comp_apply, LinearMap.lTensor_tmul, hT] at hI
  have hTt : ∀ p q : A, T (p ⊗ₜ[k] q) =
      ∑ m ∈ s, ∑ j ∈ s, (m.2 * q * j.1) ⊗ₜ[k] (m.1 * p * j.2) := by
    intro p q
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, TensorProduct.comm_tmul]
    conv_lhs => rw [hs]
    simp only [map_sum, TensorProduct.comm_tmul, Finset.sum_mul, Finset.mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_comm]
  have hexp : ∀ l : A × A, ∑ m ∈ s, ∑ i ∈ s, ∑ j ∈ s, y * (m.2 * l.2) *
      (j.1 * f (antipode k i.1 * (antipode k l.1 * z * m.1) * (i.2 * j.2))) =
      ∑ i ∈ s, Φ ((l.1 * i.1) ⊗ₜ[k] T (i.2 ⊗ₜ[k] l.2)) := by
    intro l
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Φ, hTt, tmul_sum, map_sum, antipode_mul_antidistrib, mul_assoc]
  rw [sum_map_antipode_adjoint_eq hR.toIsUniversalRMatrix hS hs]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
    compare_apply, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun l _ => hexp l, Finset.sum_comm, ← hI]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction comul (R := k) i.2 using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [mul_add, map_add, tmul_add, hu, hv]
  | tmul u v => simp [Φ, mul_assoc]

/-- `compare` carries left multiplication by the identity to the transmuted one. -/
theorem compare_id_mul (hR : IsTriangular k R) (hS : IsInvolutory k A)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) (f : A →ₗ[k] A) :
    compare s (toConv LinearMap.id * toConv f).ofConv =
      ev hR (toSelf hR * (ev hR).symm (compare s f)) := by
  ext c
  rw [ev_mul, ev_toSelf, LinearEquiv.apply_symm_apply,
    dualBraidedComul_eq_sum hR.toIsUniversalRMatrix hs]
  refine Eq.trans (b := ∑ i ∈ s, LinearMap.mul' k A (TensorProduct.map LinearMap.id
          (f ∘ₗ mulLeft k (antipode k i.1)) (comul c * comul i.2))) ?_ ?_
  · simp only [← rTensor_comul_convMul_id hS f _ _ c]
    let F : (A ⊗[k] A) ⊗[k] A →ₗ[k] A := LinearMap.mul' k A ∘ₗ
      TensorProduct.map LinearMap.id ((toConv LinearMap.id * toConv f).ofConv ∘ₗ
          LinearMap.mul' k A ∘ₗ TensorProduct.map (mulRight k c ∘ₗ antipode k) LinearMap.id) ∘ₗ
        (TensorProduct.assoc k A A A).toLinearMap ∘ₗ
          (TensorProduct.comm k A A).toLinearMap.rTensor A
    have h := congrArg F (sum_comul_fst_eq hR.toIsUniversalRMatrix hs)
    rw [compare_apply]
    simp only [F, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.id_apply, LinearMap.mulRight_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    induction comul (R := k) i.1 using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
    | tmul u v => simp [mul_assoc]
  · induction comul (R := k) c using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_mul, map_add, Finset.sum_add_distrib, hu, hv]
    | tmul y z => exact sum_mul'_map_eq_map_compare hR hS hs f y z

/-- `compare` carries the Sweedler powers to the transmuted powers. -/
theorem compare_convPow_id (hR : IsTriangular k R) (hS : IsInvolutory k A)
    (hs : R = ∑ i ∈ s, i.1 ⊗ₜ[k] i.2) :
    ∀ m : ℕ, compare s (toConv (LinearMap.id (R := k) (M := A)) ^ m).ofConv =
      ev hR (toSelf hR ^ m) := by
  intro m
  induction m with
  | zero => simpa using compare_one hR hs
  | succ m ih =>
    rw [pow_succ', pow_succ', ← toConv_ofConv (toConv (LinearMap.id (R := k) (M := A)) ^ m),
      compare_id_mul hR hS hs, ih, LinearEquiv.symm_apply_apply]

/-- A Sweedler power is trivial exactly when the transmuted power is. -/
theorem toSelf_pow_eq_one_iff (hR : IsTriangular k R) (hS : IsInvolutory k A) (m : ℕ) :
    toSelf hR ^ m = 1 ↔ toConv (LinearMap.id (R := k) (M := A)) ^ m = 1 := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset R
  have h := compare_convPow_id hR hS hs m
  constructor
  · intro e
    rw [e, ← compare_one hR hs] at h
    exact WithConv.ext (compare_injective hR hs h)
  · intro e
    rw [e, compare_one hR hs] at h
    exact ((ev hR).injective h).symm

end Hopf.Triangular
