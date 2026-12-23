/-
The affine quantum group on tensor products of type one modules.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Twist
import Canon.Lemmas.QuantumAffine.NodeZeroIndependence

/-!
# The affine quantum group on tensor products of type one modules

Let the quantum group of the affine datum act on type one modules through the quantum loop algebra.
On the tensor product of a module twisted by the principal grading with another one the generators
act by the Drinfeld–Jimbo coproduct.

## Main statements

* `FurtherNotions.exists_twistedTensor`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop TensorProduct

namespace FurtherNotions

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

/-- The monomials in the `k_i` are group-like if the `k_i` are. -/
theorem kMonomial_smul_tmul {V W T : TypeOneModule C q} {φ : V ⊗[ℂ] W ≃ₗ[ℂ] T}
    (h : ∀ s i v w, k C q s i • φ (v ⊗ₜ w) = φ ((k C q s i • v) ⊗ₜ (k C q s i • w)))
    (μ : I →₀ ℤ) (v : V) (w : W) :
    (kMonomial C q μ : QuantumAffine C q) • φ (v ⊗ₜ w) =
      φ (((kMonomial C q μ : QuantumAffine C q) • v) ⊗ₜ
        ((kMonomial C q μ : QuantumAffine C q) • w)) := by
  induction μ using Finsupp.induction_linear generalizing v w with
  | zero => simp
  | add μ ν hμ hν => simp only [kMonomial_add, Units.val_mul, mul_smul, hν, hμ]
  | single i n =>
    rw [kMonomial_single]
    induction n using Int.induction_on generalizing v w with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, mul_smul, mul_smul, mul_smul]
      rw [show (kUnit C q i : QuantumAffine C q) = k C q 1 i from rfl, h, ih]
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, mul_smul, mul_smul, mul_smul]
      rw [show (((kUnit C q i)⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q) = k C q (-1) i
        from rfl, h, ih]

variable [Fintype I] [DecidableEq I] {hC : C.IsFiniteType} {hind : C.IsIndecomposable}
  (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hΨ

/-- The principal grading on the images of the generators. -/
theorem exists_principal_affine (c : ℂˣ) : ∃ σ : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q,
    (∀ i, σ (toLoop C q (k C q 1 i)) = toLoop C q (k C q 1 i)) ∧
    (∀ o, σ (Ψ (Uq.E ℂ q _ o)) = (c : ℂ) • Ψ (Uq.E ℂ q _ o)) ∧
    ∀ o, σ (Ψ (Uq.F ℂ q _ o)) = ((c⁻¹ : ℂˣ) : ℂ) • Ψ (Uq.F ℂ q _ o) := by
  obtain ⟨σ, hk, he, hf, he0, hf0⟩ := exists_principal (C := C) (q := q) l j c
  obtain ⟨d, -, hd⟩ := hΨ.map_F_none
  refine ⟨σ, hk, ?_, ?_⟩
  · rintro (_ | i)
    · rw [hΨ.map_E_none, he0]
    · rw [hΨ.map_E, he]
  · rintro (_ | i)
    · rw [hd, map_smul, hf0, smul_comm]
    · rw [hΨ.map_F, hf]

include hq

/-- **The Drinfeld–Jimbo coproduct on a twisted tensor product of type one modules.** -/
theorem exists_twistedTensor (V W : TypeOneModule C q) (c : ℂˣ) :
    ∃ (T : TypeOneModule C q) (φ : V ⊗[ℂ] W ≃ₗ[ℂ] T),
      (∀ o v w, T.loopEnd (Ψ (Uq.E ℂ q _ o)) (φ (v ⊗ₜ w)) =
        φ ((c : ℂ) • (V.loopEnd (Ψ (Uq.E ℂ q _ o)) v ⊗ₜ
          W.loopEnd (Ψ (Uq.K ℂ q _ (Finsupp.single o 1))) w) +
            v ⊗ₜ W.loopEnd (Ψ (Uq.E ℂ q _ o)) w)) ∧
      (∀ o v w, (c : ℂ) • T.loopEnd (Ψ (Uq.F ℂ q _ o)) (φ (v ⊗ₜ w)) =
        φ (V.loopEnd (Ψ (Uq.F ℂ q _ o)) v ⊗ₜ w +
          (c : ℂ) • (V.loopEnd (Ψ (Uq.K ℂ q _ (-Finsupp.single o 1))) v ⊗ₜ
            W.loopEnd (Ψ (Uq.F ℂ q _ o)) w))) ∧
      ∀ μ v w, T.loopEnd (Ψ (Uq.K ℂ q _ μ)) (φ (v ⊗ₜ w)) =
        φ (V.loopEnd (Ψ (Uq.K ℂ q _ μ)) v ⊗ₜ W.loopEnd (Ψ (Uq.K ℂ q _ μ)) w) := by
  obtain ⟨σ, hk, he, hf⟩ := exists_principal_affine hΨ c
  obtain ⟨V', e, hV'⟩ := exists_pullback σ 1 hk (zpow_one q).symm V
  obtain ⟨T, hT⟩ := exists_isTensorProduct hC hind hq V' W
  obtain ⟨φ, hφ⟩ := hT.forall_path hC hind (not_isOfFinOrder_qPow (C := C) hq)
  replace hφ := hφ l j hΨ.path
  have hK : ∀ μ, σ (Ψ (Uq.K ℂ q _ μ)) = Ψ (Uq.K ℂ q _ μ) := fun μ => by
    rw [hΨ.map_K]
    exact map_kMonomial_of_fix hk _
  have hTK : ∀ μ v w, T.loopEnd (Ψ (Uq.K ℂ q _ μ)) (φ (v ⊗ₜ w)) =
      φ (V'.loopEnd (Ψ (Uq.K ℂ q _ μ)) v ⊗ₜ W.loopEnd (Ψ (Uq.K ℂ q _ μ)) w) := fun μ v w => by
    simp only [hΨ.map_K, loopEnd_toLoop]
    exact kMonomial_smul_tmul (fun s i v w => (hφ v w).2.2.1 s i) _ v w
  have hKi : ∀ (s : ℤˣ) i, Ψ (Uq.K ℂ q _ ((s : ℤ) • Finsupp.single (some i) 1)) =
      toLoop C q (k C q s i) := fun s i => by
    rw [hΨ.map_K, map_zsmul, CartanDatum.finiteWeight_single_some, ← Pi.single_smul, smul_eq_mul,
      mul_one, kWeight_single]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [Units.val_one, zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, zpow_neg_one]
      rfl
  have hKz : ∀ s : ℤˣ, Ψ (Uq.K ℂ q _ ((s : ℤ) • Finsupp.single none 1)) =
      toLoop C q (kTheta C q l j (-s)) := fun s => by
    rw [hΨ.map_K, map_zsmul, CartanDatum.finiteWeight_single_none, ← hΨ.path.2]
    refine congrArg (fun μ : I → ℤ => toLoop C q (kWeight C q μ : QuantumAffine C q)) ?_
    funext i
    simp
  have hE : ∀ o (v : V') (w : W), T.loopEnd (Ψ (Uq.E ℂ q _ o)) (φ (v ⊗ₜ w)) =
      φ (V'.loopEnd (Ψ (Uq.E ℂ q _ o)) v ⊗ₜ W.loopEnd (Ψ (Uq.K ℂ q _ (Finsupp.single o 1))) w +
        v ⊗ₜ W.loopEnd (Ψ (Uq.E ℂ q _ o)) w) := by
    rintro (_ | i) v w
    · have h := hKz 1
      rw [Units.val_one, one_smul] at h
      rw [hΨ.map_E_none, h]
      simp only [loopEnd_toLoop]
      exact (hφ v w).2.2.2.1
    · have h := hKi 1 i
      rw [Units.val_one, one_smul] at h
      rw [hΨ.map_E, h]
      simp only [loopEnd_toLoop]
      exact (hφ v w).1 i
  have hF : ∀ o (v : V') (w : W), T.loopEnd (Ψ (Uq.F ℂ q _ o)) (φ (v ⊗ₜ w)) =
      φ (V'.loopEnd (Ψ (Uq.F ℂ q _ o)) v ⊗ₜ w +
        V'.loopEnd (Ψ (Uq.K ℂ q _ (-Finsupp.single o 1))) v ⊗ₜ
          W.loopEnd (Ψ (Uq.F ℂ q _ o)) w) := by
    rintro (_ | i) v w
    · have h := hKz (-1)
      rw [Units.val_neg, Units.val_one, neg_one_smul, neg_neg] at h
      obtain ⟨d, -, hd⟩ := hΨ.map_F_none
      rw [hd, h]
      simp only [map_smul, LinearMap.smul_apply, loopEnd_toLoop]
      rw [(hφ v w).2.2.2.2, ← map_smul, smul_add, TensorProduct.smul_tmul',
        ← TensorProduct.tmul_smul]
    · have h := hKi (-1) i
      rw [Units.val_neg, Units.val_one, neg_one_smul] at h
      rw [hΨ.map_F, h]
      simp only [loopEnd_toLoop]
      exact (hφ v w).2.1 i
  refine ⟨T, (TensorProduct.congr e (LinearEquiv.refl ℂ W)).trans φ, fun o v w => ?_,
    fun o v w => ?_, fun μ v w => ?_⟩
  · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hE, hV',
      he, map_smul, LinearMap.smul_apply, map_add]
    rw [← TensorProduct.smul_tmul', map_smul]
  · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hF, hV',
      hf, hK, map_smul, LinearMap.smul_apply, map_add]
    rw [← TensorProduct.smul_tmul', map_smul, smul_add, smul_smul, Units.mul_inv, one_smul]
  · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hTK,
      hV', hK]

end FurtherNotions
