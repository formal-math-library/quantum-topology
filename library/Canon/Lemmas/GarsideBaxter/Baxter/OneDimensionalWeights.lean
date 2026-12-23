import Canon.Lemmas.GarsideBaxter.Baxter.OneDimensional
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Borel.WeightSpaces
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The weights of one-dimensional modules

On a one-dimensional module over the Borel algebra the `e_i` and the `φ^+_{i,n}`, `n > 0`, act by
zero, the latter as commutators. So a one-dimensional module on which `k` acts by `ω` is
`L([ω])`, and the weights multiply in tensor products.

## Main statements

* `GarsideBaxter.Baxter.isSimpleOfLWeight_of_finrank_eq_one`
* `GarsideBaxter.Baxter.isSimpleOfLWeight_constant_tensor`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

open QuantumAffine.Borel (IsSimpleOfLWeight IsCategoryO constantLWeight)

/-- In dimension one all endomorphisms commute. -/
theorem commute_end_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h : finrank K V = 1) (f g : End K V) : Commute f g := by
  have := Module.finite_of_finrank_eq_succ h
  obtain ⟨v, hv⟩ : ∃ v : V, v ≠ 0 :=
    @exists_ne V (Module.nontrivial_of_finrank_eq_succ h) 0
  refine LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h w
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h (f v)
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h (g v)
  simp [← ha, ← hb, smul_smul, mul_comm a b]

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The `e_i` kill a one-dimensional weight module. -/
theorem e_smul_eq_zero_of_finrank_eq_one (hq : ¬ IsOfFinOrder q) (h : finrank ℂ V = 1)
    {ω : I → ℂˣ} {v : V} (hv : v ≠ 0) (hk : v ∈ QuantumAffine.Borel.weightSpace C q V ω) (i : I) :
    QuantumAffine.Borel.e C q i • v = 0 := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h (QuantumAffine.Borel.e C q i • v)
  have hmem := Borel.xPlus_apply_mem_weightSpace (Borel.toLoop_x_zero_mem_borel i) hk
  rw [Borel.xPlus_zero_apply, ← hc] at hmem
  rw [← hc]
  by_contra hne
  have h1 := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hmem i)
  have h2 := End.mem_eigenspace_iff.1
    ((Submodule.mem_iInf _).1 (Submodule.smul_mem _ c hk) i)
  have h3 : ω i * Borel.rootWeight C q (Pi.single i 1) i = ω i :=
    Units.ext (smul_left_injective ℂ hne (h1.symm.trans h2))
  rw [mul_eq_left, Borel.rootWeight_single, QuantumAffine.Borel.weightCharacter, C.cartan_diag,
    zpow_ofNat] at h3
  exact Borel.not_isOfFinOrder_qPow hq i (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h3⟩)

variable (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hfin hind hq

/-- The `φ^+_{i,n}`, `n > 0`, act as zero on a one-dimensional module. -/
theorem phi_smul_eq_zero_of_finrank_eq_one (h : finrank ℂ V = 1) (i : I) (n : ℕ) (v : V) :
    (⟨_, Borel.phi_mem_borel hfin hind hq i (n + 1 : ℕ)⟩ : borel C q) • v = 0 := by
  set X := toLoop C q (x C q 1 i 0)
  set Y := toLoop C q (x C q (-1) i (n + 1 : ℕ))
  have hX : X ∈ borel C q := Borel.toLoop_x_zero_mem_borel i
  have hY : Y ∈ borel C q := Borel.xMinus_mem_borel hfin hind hq i (by omega)
  set δ : ℂ := (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) with hδ
  have hne : δ ≠ 0 := by
    rw [hδ, Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder
      (Borel.not_isOfFinOrder_qPow hq i)
  have heq : toLoop C q (phi C q 1 i (n + 1 : ℕ)) = δ • (X * Y - Y * X) := by
    rw [map_x_commutator Borel.toLoop_cHalf, zero_add,
      phi_eq_zero i (s := -1) (by simp; omega), map_zero, sub_zero, hδ, smul_smul,
      mul_inv_cancel₀ hne, one_smul]
  rw [← Borel.act_apply, heq, Borel.act_smul δ (sub_mem (mul_mem hX hY) (mul_mem hY hX)),
    Borel.act_sub (mul_mem hX hY) (mul_mem hY hX), Borel.act_mul hX hY, Borel.act_mul hY hX,
    (commute_end_of_finrank_eq_one h _ _).eq, sub_self, smul_zero, LinearMap.zero_apply]

/-- **A one-dimensional module of weight `ω` is `L([ω])`.** -/
theorem isSimpleOfLWeight_of_finrank_eq_one (h : finrank ℂ V = 1) {ω : I → ℂˣ}
    (hω : QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥) :
    IsSimpleOfLWeight C q V (constantLWeight ω) := by
  obtain ⟨v, hk, hv⟩ := (Submodule.ne_bot_iff _).1 hω
  refine ⟨isSimpleModule_of_finrank_eq_one h, Borel.isHighestLWeight_of_generator hv ?_
    (e_smul_eq_zero_of_finrank_eq_one hq h hv hk)
    fun i m => ⟨Borel.phi_mem_borel hfin hind hq i m, ?_⟩⟩
  · refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).1 h w
    rw [← algebraMap_smul (borel C q) c v]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rcases m with _ | m
    · rw [← Borel.act_apply]
      change Borel.phiPlus C q V i 0 v = _
      rw [Borel.phiPlus_zero_apply]
      simpa [constantLWeight] using End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hk i)
    · rw [phi_smul_eq_zero_of_finrank_eq_one hfin hind hq h i m v]
      simp [constantLWeight]

omit hfin hind hq in
/-- A one-dimensional module with a weight is an object of category `O`. -/
theorem isCategoryO_of_finrank_eq_one (h : finrank ℂ V = 1) {ω : I → ℂˣ}
    (hω : QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥) : IsCategoryO C q V := by
  have := Module.finite_of_finrank_eq_succ h
  have htop : QuantumAffine.Borel.weightSpace C q V ω = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (h.le.trans (Submodule.one_le_finrank_iff.2 hω)))
  refine ⟨eq_top_iff.2 (htop ▸ le_iSup (QuantumAffine.Borel.weightSpace C q V) ω),
    fun _ => inferInstance, {ω}, fun μ hμ => ⟨ω, Finset.mem_singleton_self ω, 0, ?_⟩⟩
  simp only [Pi.zero_apply, pow_zero, inv_one, Finset.prod_const_one, mul_one]
  by_contra hne
  refine hμ (eq_bot_iff.2 ?_)
  simpa [htop, Function.onFun] using
    (Borel.iSupIndep_weightSpace (C := C) (q := q) (V := V)).pairwiseDisjoint hne

omit hfin hind hq in
/-- A weight vector of an `L([ω])` has weight `ω`. -/
theorem weightSpace_ne_bot_of_constant {ω : I → ℂˣ}
    (hV : IsSimpleOfLWeight C q V (constantLWeight ω)) :
    QuantumAffine.Borel.weightSpace C q V ω ≠ ⊥ := by
  have := Borel.nontrivial_of_isSimpleOfLWeight hV
  obtain ⟨v, hv, -, -, hphi⟩ := Borel.exists_generator hV.2
  refine (Submodule.ne_bot_iff _).2 ⟨v, (Submodule.mem_iInf _).2 fun i => ?_, hv⟩
  obtain ⟨hm, h0⟩ := hphi i 0
  rw [End.mem_eigenspace_iff]
  change QuantumAffine.Borel.k C q 1 i • v = _
  rw [← Borel.phiPlus_zero_apply, Borel.phiPlus, Borel.act_apply hm, h0]
  simp [constantLWeight]

omit [IsScalarTower ℂ (borel C q) V] in
/-- **Weights multiply.** A tensor product of one-dimensional modules `L([ω_r])` is the
one-dimensional module `L([∏ ω_r])`. -/
theorem isSimpleOfLWeight_constant_tensor {n : ℕ} {M : Fin n → ModuleCat.{0} (borel C q)}
    {T : ModuleCat.{0} (borel C q)} {ω : Fin n → I → ℂˣ}
    (hM : ∀ r, IsSimpleOfLWeight C q (M r) (constantLWeight (ω r)))
    (hdim : ∀ r, finrank ℂ (M r) = 1) (hT : QuantumAffine.Borel.IsTensorProduct C q M T) :
    finrank ℂ T = 1 ∧ IsSimpleOfLWeight C q T (constantLWeight (∏ r, ω r)) := by
  obtain ⟨φ, hφ⟩ := hT
  choose v hv using fun r =>
    (Submodule.ne_bot_iff _).1 (weightSpace_ne_bot_of_constant (hM r))
  let b : (r : Fin n) → Basis Unit ℂ (M r) := fun r =>
    Basis.singleton Unit ℂ |>.map
      ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (M r) (v r))
        ⟨fun c c' hc => smul_left_injective ℂ (hv r).2 hc,
          (finrank_eq_one_iff_of_nonzero' (v r) (hv r).2).1 (hdim r)⟩))
  let B := (Basis.piTensorProduct b).map φ
  have hfr : finrank ℂ T = 1 := by simp [Module.finrank_eq_card_basis B]
  refine ⟨hfr, isSimpleOfLWeight_of_finrank_eq_one hfin hind hq hfr
    ((Submodule.ne_bot_iff _).2 ⟨B fun _ => (), (Submodule.mem_iInf _).2 fun i => ?_,
      B.ne_zero _⟩)⟩
  rw [End.mem_eigenspace_iff]
  change QuantumAffine.Borel.k C q 1 i • B (fun _ => ()) = _
  have hB : B (fun _ => ()) = φ (PiTensorProduct.tprod ℂ v) := by
    simp only [B, b, Basis.map_apply, Basis.piTensorProduct_apply, Basis.singleton_apply]
    exact congrArg (fun w => φ (PiTensorProduct.tprod ℂ w)) (funext fun r => one_smul ℂ (v r))
  have hkv : (fun r => QuantumAffine.Borel.k C q 1 i • v r) =
      fun r => (ω r i : ℂ) • v r := funext fun r => by
    have h := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 (hv r).1 i)
    exact h
  rw [hB, (hφ v).1, hkv, MultilinearMap.map_smul_univ, map_smul]
  congr 1
  rw [Finset.prod_apply, ← Units.coeHom_apply, map_prod]
  rfl

omit [IsScalarTower ℂ (borel C q) V] in
/-- `[y] ⊗ [z] = [y + z]` for one-dimensional modules. -/
theorem isSimpleOfLWeight_weightCharacter_add (y z : I → ℤ)
    {M N T : ModuleCat.{0} (borel C q)}
    (hM : IsSimpleOfLWeight C q M (constantLWeight (QuantumAffine.Borel.weightCharacter C q y)))
    (hN : IsSimpleOfLWeight C q N (constantLWeight (QuantumAffine.Borel.weightCharacter C q z)))
    (hdM : finrank ℂ M = 1) (hdN : finrank ℂ N = 1)
    (hT : QuantumAffine.Borel.IsTensorProduct C q ![M, N] T) :
    finrank ℂ T = 1 ∧ IsSimpleOfLWeight C q T
      (constantLWeight (QuantumAffine.Borel.weightCharacter C q (y + z))) := by
  have h := isSimpleOfLWeight_constant_tensor hfin hind hq
    (ω := ![QuantumAffine.Borel.weightCharacter C q y, QuantumAffine.Borel.weightCharacter C q z])
    (Fin.forall_fin_two.2 ⟨hM, hN⟩) (Fin.forall_fin_two.2 ⟨hdM, hdN⟩) hT
  have hmul : QuantumAffine.Borel.weightCharacter C q y *
      QuantumAffine.Borel.weightCharacter C q z =
      QuantumAffine.Borel.weightCharacter C q (y + z) := by
    funext i
    simp [QuantumAffine.Borel.weightCharacter, zpow_add]
  simpa [Fin.prod_univ_two, hmul] using h

end GarsideBaxter.Baxter
