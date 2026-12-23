/-
The maps into a Hopf algebra given by a morphism out of a Drinfeld double and by an R-matrix.
-/
import Canon.Lemmas.Hopf.DoubleTripletLaws

/-!
# Maps that give triplets

A morphism of bialgebras out of the Drinfeld double of `H`, and a universal R-matrix of `H`,
give maps from the dual of `H` and from `H` that satisfy the hypotheses of
`Hopf.isTriplet_of_maps`.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

universe u

variable {k H K : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  [Ring K] [HopfAlgebra k K] [FiniteDimensional k K]

/-- The two restrictions of a morphism out of the Drinfeld double give a triplet. -/
theorem isTriplet_doubleRestrictions (φ : DrinfeldDouble k H →ₐc[k] K) :
    IsTriplet (evalPairing (k := k) (H := H))
      (rightPairing ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inr k H))
      (leftPairing ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.inl k H)) := by
  have hc : ∀ z : DrinfeldDouble k H,
      Coalgebra.comul (R := k) ((φ : DrinfeldDouble k H →ₗ[k] K) z) =
        TensorProduct.map (φ : DrinfeldDouble k H →ₗ[k] K) (φ : DrinfeldDouble k H →ₗ[k] K)
          (Coalgebra.comul (R := k) z) :=
    fun z => (CoalgHomClass.map_comp_comul_apply φ z).symm
  have hm : ∀ {M : Type u} [AddCommGroup M] [Module k M] (g : M →ₗ[k] DrinfeldDouble k H)
      (t : M ⊗[k] M),
      TensorProduct.map (φ : DrinfeldDouble k H →ₗ[k] K) (φ : DrinfeldDouble k H →ₗ[k] K)
          (TensorProduct.map g g t) =
        TensorProduct.map ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ g)
          ((φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ g) t :=
    fun g t => (LinearMap.congr_fun (TensorProduct.map_comp _ _ g g) t).symm
  refine isTriplet_of_maps _ _ (fun x y => ?_) (map_one φ) (fun x => ?_) (fun x => ?_)
    (fun x y => ?_) (map_one φ) (fun x => ?_) (fun x => ?_) fun f h κ n u v huv => ?_
  · exact (congrArg φ (DrinfeldDouble.inl_mul_inl k H x y).symm).trans (map_mul φ _ _)
  · refine (hc _).trans ?_
    rw [DrinfeldDouble.comul_def, DrinfeldDouble.comul_inl]
    exact hm _ _
  · refine (CoalgHomClass.counit_comp_apply φ _).trans ?_
    change Dual.counit k H x * Coalgebra.counit (R := k) (1 : H) = _
    rw [Bialgebra.counit_one, mul_one]
  · exact (congrArg φ (DrinfeldDouble.inr_mul_inr k H x y).symm).trans (map_mul φ _ _)
  · refine (hc _).trans ?_
    rw [DrinfeldDouble.comul_def, DrinfeldDouble.comul_inr]
    exact hm _ _
  · refine (CoalgHomClass.counit_comp_apply φ _).trans ?_
    change Dual.counit k H 1 * Coalgebra.counit (R := k) x = _
    rw [Dual.counit_one, one_mul]
  · have key := congrArg φ (DrinfeldDouble.sum_inr_mul_inl_translate k H f n u v huv)
    rw [map_sum, map_sum] at key
    simp only [map_mul] at key
    exact key

/-- An R-matrix at a product of a form: `(f ⊗ id ⊗ id) (id ⊗ Δ) R`. -/
theorem IsUniversalRMatrix.comul_evalFst {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R)
    (f : Dual k H) :
    Coalgebra.comul (R := k) (evalFst k H R f) =
      TensorProduct.map (evalFst k H R) (evalFst k H R)
        (TensorProduct.comm k _ _ (Dual.comul k H f)) := by
  let F : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ
      (Dual.linearEquiv k H f).rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k H H H).toLinearMap
  have h₁ : ∀ X : H ⊗[k] H,
      F ((TensorProduct.assoc k H H H).symm
          ((Coalgebra.comul (R := k) (A := H)).lTensor H X)) =
        Coalgebra.comul (R := k) (evalFst k H X f) := by
    intro X
    induction X with
    | zero => simp
    | tmul a b => simp [F]
    | add x y hx hy => simp only [map_add, evalFst_add, hx, hy]
  have h₂ : ∀ (X Y : H ⊗[k] H), F (leg13 k X * leg12 k Y) =
      TensorProduct.map (evalFst k H Y) (evalFst k H X)
        (TensorProduct.comm k _ _ (Dual.comul k H f)) := by
    intro X Y
    induction X with
    | zero =>
      have h0 : evalFst k H (0 : H ⊗[k] H) = 0 := LinearMap.ext evalFst_zero
      simp [h0]
    | add x y hx hy =>
      have h0 : evalFst k H (x + y) = evalFst k H x + evalFst k H y :=
        LinearMap.ext (evalFst_add x y)
      simp only [map_add, add_mul, hx, hy, h0, TensorProduct.map_add_right, LinearMap.add_apply]
    | tmul a b =>
      induction Y with
      | zero =>
        have h0 : evalFst k H (0 : H ⊗[k] H) = 0 := LinearMap.ext evalFst_zero
        simp [h0]
      | add x y hx hy =>
        have h0 : evalFst k H (x + y) = evalFst k H x + evalFst k H y :=
          LinearMap.ext (evalFst_add x y)
        simp only [map_add, mul_add, hx, hy, h0, TensorProduct.map_add_left, LinearMap.add_apply]
      | tmul c d =>
        have hR' : ∀ t : Dual k H ⊗[k] Dual k H,
            TensorProduct.map (evalFst k H (c ⊗ₜ[k] d)) (evalFst k H (a ⊗ₜ[k] b))
              (TensorProduct.comm k _ _ t) = Dual.dualDistrib k H t (a ⊗ₜ[k] c) • d ⊗ₜ[k] b := by
          intro t
          induction t with
          | zero => simp
          | tmul p q => simp [TensorProduct.smul_tmul', smul_smul]
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
        rw [hR', Dual.dualDistrib_comul_tmul]
        simp [F, leg13, leg12, TensorProduct.smul_tmul']
  rw [← h₁ R, hR.comul_snd, h₂]

/-- A universal R-matrix gives a triplet with the identity of `H`. -/
theorem IsUniversalRMatrix.isTriplet_evalFst {R : H ⊗[k] H} (hR : IsUniversalRMatrix k R) :
    IsTriplet (evalPairing (k := k) (H := H)) (rightPairing (LinearMap.id : H →ₗ[k] H))
      (leftPairing (evalFst k H R)) := by
  refine isTriplet_of_maps _ _ hR.evalFst_mul hR.evalFst_one hR.comul_evalFst (fun f => ?_)
    (fun _ _ => rfl) rfl (fun x => ?_) (fun _ => rfl) fun f h κ n u v huv => ?_
  · have h₁ : ∀ X : H ⊗[k] H, Coalgebra.counit (R := k) (evalFst k H X f) =
        f (TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H X)) := by
      intro X
      induction X with
      | zero => simp
      | tmul a b => simp [mul_comm]
      | add x y hx hy => simp only [map_add, evalFst_add, hx, hy]
    rw [h₁, hR.rid_counit_lTensor]
    rfl
  · rw [TensorProduct.map_id]
    rfl
  · have key := congrArg (fun X : H ⊗[k] H => evalFst k H X f) (hR.mul_comul h)
    rw [← huv, Finset.mul_sum, map_sum, Finset.sum_mul] at key
    simp only [evalFst_sum, TensorProduct.comm_tmul] at key
    refine Eq.trans ?_ (key.symm.trans ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      have e : (v j ⊗ₜ[k] u j) * R = (1 ⊗ₜ[k] u j) * ((v j ⊗ₜ[k] 1) * R) := by
        rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [e, evalFst_one_tmul_mul]
      refine congrArg _ ?_
      have h2 := evalFst_mul_mul (k := k) (v j) 1 1 f R
      rw [← Algebra.TensorProduct.one_def, mul_one, mul_one] at h2
      exact h2.symm
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h2 := evalFst_mul_mul (k := k) (1 : H) (u j) (v j) f R
      rw [← Algebra.TensorProduct.one_def, one_mul] at h2
      exact h2

end Hopf
