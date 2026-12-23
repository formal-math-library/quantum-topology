/-
Type one modules at inverse parameters.
-/
import Canon.Lemmas.Checks.QuantumAffine.TensorOrder
import Canon.Lemmas.GarsideBaxter.Transfer.Evaluation
import Canon.Lemmas.FurtherNotions.DualCategoryO.LoopTwist

/-!
# Type one modules at inverse parameters

Let `q q' = 1` and let `τ` be the antipode from the quantum loop algebra at `q'` to the one at `q`.
A type one module at `q` is one at `q'` through `τ`, with the same weights.  Simple modules stay
simple, and tensor products become tensor products of the factors in the opposite order.

## Main statements

* `FurtherNotions.GradedDual.IsLoopTwist.exists_module`: the module at `q'`.
* `FurtherNotions.GradedDual.IsLoopTwist.mem_weightSpace_iff`,
  `FurtherNotions.GradedDual.IsLoopTwist.cartanFactor_apply`: its weights.
* `FurtherNotions.GradedDual.IsLoopTwist.isTensorOfSimples`: tensor products of simple modules.
-/

open MulOpposite TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open GarsideBaxter.Borel (invertBorel invertLoop qPow_eq_inv)

namespace FurtherNotions.GradedDual

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q q' : ℂˣ}

/-- The invariant form commutes with negation. -/
theorem weightPairing_neg_left (y z : I → ℤ) : weightPairing C (-y) z = -weightPairing C y z := by
  have h : (fun j => ((-y) j : ℚ)) = -fun j => (y j : ℚ) := funext fun j => by simp
  rw [weightPairing, h]
  simp only [Matrix.mulVec_neg, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
  rfl

/-- **Tensor products by the generators of all nodes.** -/
theorem isTensorProduct_iff_node (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {e₀ : borel C q} {f₀ : QuantumLoop C q} (h : IsNodeZeroPair C q e₀ f₀)
    {V W T : TypeOneModule C q} :
    IsTensorProduct C q V W T ↔ ∃ φ : V ⊗[ℂ] W ≃ₗ[ℂ] T, ∀ (o : Option I) (v : V) (w : W),
      T.loopEnd (nodeE C q e₀ o) (φ (v ⊗ₜ w)) =
        φ (V.loopEnd (nodeE C q e₀ o) v ⊗ₜ W.loopEnd (nodeK C q 1 o) w +
          v ⊗ₜ W.loopEnd (nodeE C q e₀ o) w) ∧
      T.loopEnd (nodeF C q f₀ o) (φ (v ⊗ₜ w)) =
        φ (V.loopEnd (nodeF C q f₀ o) v ⊗ₜ w +
          V.loopEnd (nodeK C q (-1) o) v ⊗ₜ W.loopEnd (nodeF C q f₀ o) w) ∧
      ∀ s, T.loopEnd (nodeK C q s o) (φ (v ⊗ₜ w)) =
        φ (V.loopEnd (nodeK C q s o) v ⊗ₜ W.loopEnd (nodeK C q s o) w) := by
  obtain ⟨l, j, hpath, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := h
  have hk : ∀ s : ℤˣ, (nodeK C q s none : QuantumLoop C q) = toLoop C q (kTheta C q l j (-s)) :=
    coe_kZero hpath
  constructor
  · intro hT
    obtain ⟨φ, hφ⟩ := hT.forall_path hC hind (not_isOfFinOrder_qPow (C := C) hq)
    refine ⟨φ, fun o v w => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hφ l j hpath v w
    cases o with
    | none =>
      change T.loopEnd e₀ _ = φ (V.loopEnd e₀ v ⊗ₜ _ + v ⊗ₜ W.loopEnd e₀ w) ∧
        T.loopEnd f₀ _ = φ (V.loopEnd f₀ v ⊗ₜ w + _ ⊗ₜ W.loopEnd f₀ w) ∧ _
      rw [ha, hb]
      simp only [hk, map_smul, LinearMap.smul_apply, loopEnd_toLoop, h4, h5, neg_neg,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add, true_and]
      exact fun s => kMonomial_smul_tmul (fun s i v w => (hφ l j hpath v w).2.2.1 s i) _ v w
    | some i =>
      simp only [← loopEnd_toLoop] at h1 h2 h3
      exact ⟨h1 i, h2 i, fun s => h3 s i⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨l, j, hpath, φ, fun v w => ?_⟩
    obtain ⟨h1, h2, -⟩ := hφ none v w
    change T.loopEnd e₀ _ = φ (V.loopEnd e₀ v ⊗ₜ _ + v ⊗ₜ W.loopEnd e₀ w) at h1
    change T.loopEnd f₀ _ = φ (V.loopEnd f₀ v ⊗ₜ w + _ ⊗ₜ W.loopEnd f₀ w) at h2
    rw [ha] at h1
    rw [hb] at h2
    simp only [hk, map_smul, LinearMap.smul_apply, neg_neg, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, ← smul_add] at h1 h2
    simp only [← loopEnd_toLoop]
    exact ⟨fun i => (hφ (some i) v w).1, fun i => (hφ (some i) v w).2.1,
      fun s i => (hφ (some i) v w).2.2 s, smul_right_injective _ a.ne_zero h1,
      smul_right_injective _ b.ne_zero h2⟩

namespace IsLoopTwist

variable
  {hqq : q * q' = 1} {hqq' : q' * q = 1} {e₀ : borel C q'} {f₀ : QuantumLoop C q'}
  {τ : QuantumLoop C q' →ₐ[ℂ] QuantumLoop C q} (hτ : IsLoopTwist hqq hqq' e₀ f₀ τ)
include hτ

/-- **A type one module at `q` is one at `q'`** through the antipode. -/
theorem exists_module (W : TypeOneModule C q) :
    ∃ (W' : TypeOneModule C q') (e : W ≃ₗ[ℂ] W'), ∀ u w, W'.loopEnd u (e w) =
      e (W.loopEnd (τ u) w) :=
  exists_pullback τ (-1) (fun i => hτ.map_k 1 (some i)) (t := -1)
    (by rw [zpow_neg_one, eq_inv_of_mul_eq_one_left hqq]) W

variable {W : TypeOneModule C q} {W' : TypeOneModule C q'} {e : W ≃ₗ[ℂ] W'}
  (he : ∀ u w, W'.loopEnd u (e w) = e (W.loopEnd (τ u) w))
include he

/-- The weights are the same. -/
theorem mem_weightSpace_iff {y : I → ℤ} {w : W} :
    e w ∈ QuantumAffine.weightSpace C q' W' y ↔ w ∈ QuantumAffine.weightSpace C q W y := by
  refine forall_congr' fun i => ?_
  have h1 : QuantumAffine.k C q' 1 i • e w = e (QuantumAffine.k C q (-1) i • w) := by
    rw [← loopEnd_toLoop, he, ← loopEnd_toLoop]
    exact congrArg (fun u => e (W.loopEnd u w)) (hτ.map_k 1 (some i))
  have h2 : ∀ s : ℤˣ, QuantumAffine.k C q s i • QuantumAffine.k C q (-s) i • w = w := fun s => by
    rw [← mul_smul, k_mul_k_neg, one_smul]
  have key : ∀ (s : ℤˣ) (c : ℂˣ), QuantumAffine.k C q s i • w = (c : ℂ) • w →
      QuantumAffine.k C q (-s) i • w = ((c⁻¹ : ℂˣ) : ℂ) • w := fun s c h => by
    have h3 := h2 (-s)
    rw [neg_neg, h, smul_comm] at h3
    conv_rhs => rw [← h3]
    rw [smul_smul, Units.inv_mul, one_smul]
  rw [h1, ← map_smul, e.injective.eq_iff, qPow_eq_inv C hqq, inv_zpow]
  exact ⟨fun h => by simpa using key (-1) _ h, key 1 _⟩

/-- The operator `q^{-(λ, ·)}` is the one of `-λ` at the inverse parameter. -/
theorem cartanFactor_apply (hq : ¬ IsOfFinOrder q) (h : ℂ) (y : I → ℤ) (w : W) :
    cartanFactor C q' (-h) (-y) W' (e w) = e (cartanFactor C q h y W w) := by
  have hq' : ¬ IsOfFinOrder q' := by
    rwa [eq_inv_of_mul_eq_one_right hqq, isOfFinOrder_inv_iff]
  have hw : w ∈ ⨆ z, QuantumAffine.weightSpace C q W z := W.typeOne.2 ▸ Submodule.mem_top
  induction hw using Submodule.iSup_induction' with
  | mem z w hw =>
    rw [GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq h y W hw,
      GarsideBaxter.Transfer.cartanFactor_apply_of_mem hq' (-h) (-y) W'
        ((hτ.mem_weightSpace_iff he).2 hw), map_smul, weightPairing_neg_left]
    simp
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, hu, hv]

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq' : ¬ IsOfFinOrder q')
include hC hind hq'

/-- Simple modules stay simple. -/
theorem isSimpleModule (hW : IsSimpleModule (QuantumAffine C q) W) :
    IsSimpleModule (QuantumAffine C q') W' := by
  obtain ⟨hnt, hW⟩ := isSimpleModule_iff_toSpanSingleton_surjective.1 hW
  refine isSimpleModule_iff_toSpanSingleton_surjective.2
    ⟨e.symm.toEquiv.nontrivial, fun v hv w => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective v
  obtain ⟨w, rfl⟩ := e.surjective w
  obtain ⟨u, hu⟩ := hW v (fun h => hv (by rw [h, map_zero])) w
  obtain ⟨u', hu'⟩ := hτ.surjective hC hind hq' (toLoop C q u)
  obtain ⟨u', rfl⟩ := Loop.toLoop_surjective u'
  refine ⟨u', ?_⟩
  change u' • e v = e w
  rw [← loopEnd_toLoop, he, hu', loopEnd_toLoop]
  exact congrArg e hu

omit he in
/-- Tensor products become tensor products in the opposite order. -/
theorem isTensorProduct {V T : TypeOneModule C q} {V' W' T' : TypeOneModule C q'}
    {eV : V ≃ₗ[ℂ] V'} (hV : ∀ u v, V'.loopEnd u (eV v) = eV (V.loopEnd (τ u) v))
    {eW : W ≃ₗ[ℂ] W'} (hW : ∀ u w, W'.loopEnd u (eW w) = eW (W.loopEnd (τ u) w))
    {eT : T ≃ₗ[ℂ] T'} (hT : ∀ u t, T'.loopEnd u (eT t) = eT (T.loopEnd (τ u) t))
    (h : IsTensorProduct C q V W T) : IsTensorProduct C q' W' V' T' := by
  have hq : ¬ IsOfFinOrder q := by
    rwa [eq_inv_of_mul_eq_one_left hqq, isOfFinOrder_inv_iff]
  obtain ⟨φ, hφ⟩ := (isTensorProduct_iff_node hC hind hq
    (isNodeZeroPair_invert hqq' hqq hτ.pair)).1 h
  let ψ : W' ⊗[ℂ] V' ≃ₗ[ℂ] T' := (TensorProduct.congr eW.symm eV.symm).trans
    ((TensorProduct.comm ℂ W V).trans (φ.trans eT))
  have hψ : ∀ w v, ψ (eW w ⊗ₜ eV v) = eT (φ (v ⊗ₜ w)) := fun w v => by simp [ψ]
  refine (isTensorProduct_iff_node hC hind hq' hτ.pair).2 ⟨ψ, fun o w' v' => ?_⟩
  obtain ⟨w, rfl⟩ := eW.surjective w'
  obtain ⟨v, rfl⟩ := eV.surjective v'
  have hk : ∀ (M : TypeOneModule C q) (s : ℤˣ) (x : M),
      M.loopEnd (nodeK C q s o) (M.loopEnd (nodeK C q (-s) o) x) = x := fun M s x => by
    rw [← Module.End.mul_apply, ← map_mul, ← MulMemClass.coe_mul, Loop.nodeK_eq_kBorel,
      Loop.nodeK_eq_kBorel, Units.val_neg, neg_smul, Loop.kBorel_mul_neg, OneMemClass.coe_one,
      map_one, Module.End.one_apply]
  have hk' : ∀ (M : TypeOneModule C q) (x : M),
      M.loopEnd (nodeK C q (-1) o) (M.loopEnd (nodeK C q 1 o) x) = x := fun M x => by
    simpa using hk M (-1) x
  refine ⟨?_, ?_, fun s => ?_⟩
  · simp only [hV, hW, hT, hψ, hτ.map_e, hτ.map_k, map_neg, map_mul, LinearMap.neg_apply,
      Module.End.mul_apply, (hφ o _ _).1, (hφ o _ _).2.2, map_add, tmul_neg, neg_tmul, hk']
    abel
  · simp only [hV, hW, hT, hψ, hτ.map_f, hτ.map_k, map_neg, map_mul, LinearMap.neg_apply,
      Module.End.mul_apply, (hφ o _ _).2.1, (hφ o _ _).2.2, map_add, tmul_neg, neg_tmul, hk',
      neg_neg]
    abel
  · simp only [hV, hW, hT, hψ, hτ.map_k, (hφ o _ _).2.2]

/-- **A tensor product of simple modules stays one.** -/
theorem isTensorOfSimples (h : IsTensorOfSimples C q W) : IsTensorOfSimples C q' W' := by
  refine (Checks.QuantumAffine.isTensorOfSimples_iff hC hind hq' W').2 ?_
  induction h generalizing W' with
  | simple S hS => exact .simple _ (hτ.isSimpleModule he hC hind hq' hS)
  | tensor V S T _ hS hT ih =>
    obtain ⟨V', eV, hV⟩ := hτ.exists_module V
    obtain ⟨S', eS, hS'⟩ := hτ.exists_module S
    exact .tensor V' S' W' (ih hV) (hτ.isSimpleModule hS' hC hind hq' hS)
      (hτ.isTensorProduct hC hind hq' hV hS' he hT)

end IsLoopTwist

end FurtherNotions.GradedDual
