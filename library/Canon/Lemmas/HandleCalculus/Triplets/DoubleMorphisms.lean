/-
The integral of a Drinfeld double, and morphisms out of a Drinfeld double.
-/
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.HandleCalculus.Triplets.TraceIntegrals
import Canon.Lemmas.Hopf.DoubleInvolutory
import Canon.Lemmas.Hopf.DoubleTripletMaps
import Canon.Lemmas.Hopf.TripletToDouble

/-!
# Morphisms out of the Drinfeld double of a semisimple Hopf algebra

Let `μ` be the trace form of a semisimple Hopf algebra `H` and `e` its normalised integral.  The
product `μ e` in `D(H)`, divided by `dim H`, is the normalised two-sided integral of the double,
so that its image under a morphism `φ : D(H) → K` is an idempotent of counit one and
`μ_K` is a positive integer there.  A morphism restricts to morphisms of the two factors and is
their product, and a universal R-matrix gives the morphism `q ⊗ h ↦ (q ⊗ id) R * h`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv Hopf

namespace HandleCalculus

universe u

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
omit [FiniteDimensional k H] in
/-- Contracting the middle factor of the outer coproduct with the counit gives the coproduct. -/
theorem rid_lTensor_counit_comulOuter (h : H) :
    TensorProduct.rid k (H ⊗[k] H)
      ((counit (R := k) (A := H)).lTensor (H ⊗[k] H) (comulOuter k H h)) = comul h := by
  let r := ℛ k h
  have hc : comulOuter k H h = ∑ i ∈ r.index, ∑ j ∈ (ℛ k (r.right i)).index,
      ((r.left i ⊗ₜ[k] (ℛ k (r.right i)).right j) ⊗ₜ[k] (ℛ k (r.right i)).left j) := by
    simp only [comulOuter, AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [← r.eq]
    simp only [map_sum, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (ℛ k (r.right i)).eq]
    simp [tmul_sum]
  rw [hc]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
  rw [← r.eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← tmul_smul, ← tmul_sum]
  exact congrArg _ (Coalgebra.sum_counit_smul (ℛ k (r.right i)))

/-- The product of the trace form and the normalised integral is a left integral of the double. -/
theorem isLeftIntegral_double {e : H} (he : IsLeftIntegral k e) :
    IsLeftIntegral k
      (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
        DrinfeldDouble.inrBialgHom k H e) := by
  set τ := LinearMap.trace k H ∘ₗ LinearMap.mul k H with hτ
  let f : Dual k H := toConv τ
  change IsLeftIntegral k (DrinfeldDouble.inl k H f * DrinfeldDouble.inr k H e)
  have hf : IsLeftIntegral k f :=
    (Dual.isLeftIntegral_toConv_iff τ).2 (isIntegralOn_mulTrace k H).1
  set z : DrinfeldDouble k H := DrinfeldDouble.inl k H f * DrinfeldDouble.inr k H e with hz
  have hl : ∀ g : Dual k H, DrinfeldDouble.inl k H g * z =
      Coalgebra.counit (R := k) g • z := fun g => by
    rw [hz, ← mul_assoc, DrinfeldDouble.inl_mul_inl, hf g]
    change DrinfeldDouble.inl k H (Coalgebra.counit (R := k) g • f) * _ = _
    rw [LinearMap.map_smul]
    exact smul_mul_assoc (α := k) (β := DrinfeldDouble k H) _ _ _
  have hT := DrinfeldDouble.antipodeInv_antipode k H
  have hT' := DrinfeldDouble.antipode_antipodeInv k H
  have hr : ∀ h : H, DrinfeldDouble.inr k H h * z = counit (R := k) h • z := fun h => by
    let G : (H ⊗[k] H) ⊗[k] H →ₗ[k] DrinfeldDouble k H :=
      LinearMap.mulRight k (DrinfeldDouble.inr k H e : DrinfeldDouble k H) ∘ₗ
        LinearMap.applyₗ (f ⊗ₜ[k] (1 : H)) ∘ₗ (tripleAct k hT hT').toLinearMap
    let G' : H ⊗[k] H →ₗ[k] DrinfeldDouble k H :=
      LinearMap.mulRight k (DrinfeldDouble.inr k H e : DrinfeldDouble k H) ∘ₗ
        DrinfeldDouble.inl k H ∘ₗ LinearMap.applyₗ f ∘ₗ (biTranslate k hT hT').toLinearMap
    have hG : G = G' ∘ₗ (TensorProduct.rid k (H ⊗[k] H)).toLinearMap ∘ₗ
        (counit (R := k) (A := H)).lTensor (H ⊗[k] H) := by
      refine TensorProduct.ext' fun p b => ?_
      change G (p ⊗ₜ[k] b) = G' (counit (R := k) b • p)
      have h1 : tripleAct k hT hT' (p ⊗ₜ[k] b) (f ⊗ₜ[k] 1) =
          DrinfeldDouble.inl k H (biTranslate k hT hT' p f) *
            (DrinfeldDouble.inr k H b : DrinfeldDouble k H) := by
        rw [DrinfeldDouble.inl_mul_inr, tripleAct_tmul_apply, mul_one]
      rw [LinearMap.map_smul]
      refine (congrArg (fun w : DrinfeldDouble k H =>
        w * (DrinfeldDouble.inr k H e : DrinfeldDouble k H)) h1).trans ?_
      change _ = counit (R := k) b •
        (DrinfeldDouble.inl k H (biTranslate k hT hT' p f) *
          (DrinfeldDouble.inr k H e : DrinfeldDouble k H))
      rw [mul_assoc, DrinfeldDouble.inr_mul_inr, he b, LinearMap.map_smul]
      exact mul_smul_comm (α := k) (β := DrinfeldDouble k H) _ _ _
    have hτ' : biTranslate k hT hT' (comul h) f = counit (R := k) h • f := by
      refine Dual.ext fun y => ?_
      rw [← (ℛ k h).eq, map_sum, LinearMap.sum_apply, Dual.finsetSum_apply, Dual.smul_apply]
      simp only [biTranslate_tmul_apply]
      have hTS : ∀ x, DrinfeldDouble.antipodeInv k H x = HopfAlgebra.antipode k x := fun x => by
        conv_lhs => rw [← Hopf.isInvolutory_of_isSemisimpleRing k H x]
        exact hT _
      change ∑ i ∈ (ℛ k h).index,
        τ (DrinfeldDouble.antipodeInv k H ((ℛ k h).right i) * y * (ℛ k h).left i) = _ * τ y
      simp only [hτ, mulTrace_mul_comm (k := k) _ ((ℛ k h).left _), ← mul_assoc, hTS]
      rw [← map_sum, ← Finset.sum_mul, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ k h),
        smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
    rw [hz, ← mul_assoc, DrinfeldDouble.inr_mul_inl]
    change G (comulOuter k H h) = _
    rw [hG]
    change G' (TensorProduct.rid k (H ⊗[k] H) _) = _
    rw [rid_lTensor_counit_comulOuter]
    change DrinfeldDouble.inl k H (biTranslate k hT hT' (comul h) f) * _ = _
    rw [hτ', LinearMap.map_smul]
    exact smul_mul_assoc (α := k) (β := DrinfeldDouble k H) _ _ _
  intro x
  refine LinearMap.congr_fun (show LinearMap.mulRight k z =
    (Coalgebra.counit (R := k) (A := DrinfeldDouble k H)).smulRight z from
      TensorProduct.ext' fun g h => ?_) x
  change LinearMap.mulRight k z (g ⊗ₜ[k] h) =
    (Coalgebra.counit (R := k) g * counit (R := k) h) • z
  refine (congrArg (LinearMap.mulRight k z) (DrinfeldDouble.inl_mul_inr k H g h).symm).trans ?_
  change DrinfeldDouble.inl k H g * DrinfeldDouble.inr k H h * z = _
  rw [mul_assoc, hr, mul_smul_comm, hl, smul_smul, mul_comm]

/-- The normalised product of trace form and integral is the two-sided integral of counit one of
the double, and an idempotent. -/
theorem double_integral {e : H} (he : IsLeftIntegral k e) (hε : counit (R := k) e = 1) :
    let z : DrinfeldDouble k H := (Module.finrank k H : k)⁻¹ •
      (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
        DrinfeldDouble.inrBialgHom k H e)
    IsLeftIntegral k z ∧ IsRightIntegral k z ∧ counit (R := k) z = 1 ∧ z * z = z := by
  intro z
  have hd : (Module.finrank k H : k) ≠ 0 := finrank_ne_zero k H
  have hl : IsLeftIntegral k z := (isLeftIntegral_double he).smul _
  have := DrinfeldDouble.isSemisimpleRing_of_isInvolutory k H
    (Hopf.isInvolutory_of_isSemisimpleRing k H) hd
  have hc : counit (R := k) z = 1 := by
    rw [map_smul, Bialgebra.counit_mul, smul_eq_mul]
    have h1 : counit (R := k)
        (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H)) =
        (Module.finrank k H : k) := by
      change (LinearMap.trace k H ∘ₗ LinearMap.mul k H) 1 * counit (R := k) (1 : H) = _
      rw [Bialgebra.counit_one, mul_one, mulTrace_one]
    rw [h1, CoalgHomClass.counit_comp_apply, hε, mul_one, inv_mul_cancel₀ hd]
  refine ⟨hl, ?_, hc, ?_⟩
  · exact (left_integral_iff_right_integral_of_isSemisimpleRing
      (Bialgebra.counitAlgHom k (DrinfeldDouble k H)) z).1 hl
  · rw [hl z, hc, one_smul]

/-- For a morphism out of the double, the trace form of the target is a positive integer at the
image of the normalised integral of the double. -/
theorem exists_pos_natCast_eq_mulTrace_map {K : Type u} [Ring K] [HopfAlgebra k K]
    [FiniteDimensional k K] (φ : DrinfeldDouble k H →ₐc[k] K) {e : H} (he : IsLeftIntegral k e)
    (hε : counit (R := k) e = 1) :
    ∃ n : ℕ, 0 < n ∧ LinearMap.trace k K (LinearMap.mulLeft k ((Module.finrank k H : k)⁻¹ •
      φ (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
        DrinfeldDouble.inrBialgHom k H e))) = (n : k) := by
  obtain ⟨-, -, hc, hi⟩ := double_integral he hε
  rw [← map_smul]
  refine exists_pos_natCast_eq_mulTrace ?_ fun h0 => ?_
  · rw [← map_mul, hi]
  · have h1 := CoalgHomClass.counit_comp_apply (R := k) φ ((Module.finrank k H : k)⁻¹ •
      (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
        DrinfeldDouble.inrBialgHom k H e))
    rw [h0, map_zero, hc] at h1
    exact zero_ne_one h1

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] in
/-- The restrictions of a morphism out of the double to the two factors are morphisms, and the
morphism is their product. -/
theorem double_restrictions {K : Type u} [Ring K] [HopfAlgebra k K]
    (φ : DrinfeldDouble k H →ₐc[k] K) :
    let φ₁ : Module.Dual k H →ₗ[k] K :=
      (φ : DrinfeldDouble k H →ₗ[k] K) ∘ₗ DrinfeldDouble.dualInclusion k H
    (∀ l l' : Module.Dual k H,
        φ₁ (LinearMap.mul' k k ∘ₗ TensorProduct.map l l' ∘ₗ Coalgebra.comul) = φ₁ l * φ₁ l') ∧
      φ₁ (Coalgebra.counit (R := k) (A := H)) = 1 ∧
      (∀ (l : Module.Dual k H) (t : Module.Dual k H ⊗[k] Module.Dual k H),
        (∀ a b : H, TensorProduct.dualDistrib k H H t (a ⊗ₜ[k] b) = l (b * a)) →
          Coalgebra.comul (R := k) (φ₁ l) = TensorProduct.map φ₁ φ₁ t) ∧
      (∀ l : Module.Dual k H, Coalgebra.counit (R := k) (φ₁ l) = l 1) ∧
      (∃ φ₂ : H →ₐc[k] K, ∀ h, φ₂ h = φ (DrinfeldDouble.inrBialgHom k H h)) ∧
      ∀ (l : Module.Dual k H) (h : H),
        φ (DrinfeldDouble.dualInclusion k H l * DrinfeldDouble.inrBialgHom k H h) =
          φ₁ l * φ (DrinfeldDouble.inrBialgHom k H h) := by
  intro φ₁
  refine ⟨fun l l' => ?_, ?_, fun l t ht => ?_, fun l => ?_,
    ⟨φ.comp (DrinfeldDouble.inrBialgHom k H), fun h => rfl⟩, fun l h => map_mul φ _ _⟩
  · exact (congrArg φ (DrinfeldDouble.inl_mul_inl k H (toConv l) (toConv l')).symm).trans
      (map_mul φ _ _)
  · exact map_one φ
  · have hs : TensorProduct.map (Dual.linearEquiv k H).symm.toLinearMap
        (Dual.linearEquiv k H).symm.toLinearMap t =
          TensorProduct.comm k _ _ (Dual.comul k H (toConv l)) := by
      refine (Dual.dualDistribEquiv k H).injective (TensorProduct.ext' fun a b => ?_)
      change Dual.dualDistrib k H _ (a ⊗ₜ[k] b) = Dual.dualDistrib k H _ (a ⊗ₜ[k] b)
      have h1 : ∀ s : Dual k H ⊗[k] Dual k H,
          Dual.dualDistrib k H (TensorProduct.comm k _ _ s) (a ⊗ₜ[k] b) =
            Dual.dualDistrib k H s (b ⊗ₜ[k] a) := fun s => by
        induction s with
        | zero => simp
        | tmul p q => simp [mul_comm]
        | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      rw [h1]
      refine Eq.trans ?_ (Dual.dualDistrib_comul_tmul k H (toConv l) b a).symm
      change _ = l (b * a)
      rw [← ht a b]
      clear ht
      induction t with
      | zero => simp
      | tmul p q => rfl
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    change Coalgebra.comul (R := k) (φ (DrinfeldDouble.inl k H (toConv l))) = _
    refine (CoalgHomClass.map_comp_comul_apply φ _).symm.trans ?_
    refine (congrArg (TensorProduct.map (φ : DrinfeldDouble k H →ₗ[k] K)
      (φ : DrinfeldDouble k H →ₗ[k] K)) (DrinfeldDouble.comul_inl k H (toConv l))).trans ?_
    rw [← hs]
    clear hs ht
    induction t with
    | zero => simp
    | tmul p q => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · refine (CoalgHomClass.counit_comp_apply φ _).trans ?_
    change l 1 * Coalgebra.counit (R := k) (1 : H) = _
    rw [Bialgebra.counit_one, mul_one]

/-- The morphism of a universal R-matrix from the double, and its value at the normalised
integral of the double: the trace form there is one. -/
theorem exists_quasitriangular_morphism (R : H ⊗[k] H) (hR : IsUniversalRMatrix k R) :
    ∃ φ : DrinfeldDouble k H →ₐc[k] H,
      (∀ (l : Module.Dual k H) (h : H),
        φ (DrinfeldDouble.dualInclusion k H l * DrinfeldDouble.inrBialgHom k H h) =
          TensorProduct.lid k H (l.rTensor H R) * h) ∧
      ∀ e : H, IsLeftIntegral k e → IsRightIntegral k e → counit (R := k) e = 1 →
        LinearMap.trace k H (LinearMap.mulLeft k ((Module.finrank k H : k)⁻¹ •
          φ (DrinfeldDouble.dualInclusion k H (LinearMap.trace k H ∘ₗ LinearMap.mul k H) *
            DrinfeldDouble.inrBialgHom k H e))) = 1 := by
  obtain ⟨φ, h1, h2⟩ := hR.isTriplet_evalFst.exists_doubleHom
  have hφ : ∀ (l : Module.Dual k H) (h : H),
      φ (DrinfeldDouble.dualInclusion k H l * DrinfeldDouble.inrBialgHom k H h) =
        TensorProduct.lid k H (l.rTensor H R) * h := fun l h =>
    (map_mul φ _ _).trans (congrArg₂ (· * ·) (LinearMap.congr_fun h1 (toConv l))
      (LinearMap.congr_fun h2 h))
  refine ⟨φ, hφ, fun e hl hr hε => ?_⟩
  have hc : ∀ (l : H →ₗ[k] k) (X : H ⊗[k] H),
      counit (R := k) (TensorProduct.lid k H (l.rTensor H X)) =
        l (TensorProduct.rid k H ((Coalgebra.counit (R := k) (A := H)).lTensor H X)) := fun l X => by
    induction X with
    | zero => simp
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hd : (Module.finrank k H : k) ≠ 0 := finrank_ne_zero k H
  rw [hφ, hl, hc, hR.rid_counit_lTensor, mulTrace_one, smul_smul, inv_mul_cancel₀ hd, one_smul]
  exact mulTrace_integral hr hε

end HandleCalculus
