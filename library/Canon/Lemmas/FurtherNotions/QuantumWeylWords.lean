/-
The products of Lusztig's operators along the reduced words of a Weyl group.
-/
import Canon.Lemmas.Checks.QuantumGroup.WeylConjugation
import Canon.Lemmas.FurtherTheory.QuantumWeyl.LusztigOperator
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumGroup.KMatrix.LongestBraid
import Canon.Lemmas.RootSystem.MatsumotoFinite
import Canon.Lemmas.RootSystem.WeylCharacterValue

/-!
# The quantum Weyl group along reduced words

Let `T_i = T''_{i,-1}` be Lusztig's operators on the finite-dimensional modules of the quantum group
of a Cartan datum of finite type, at a parameter `q` that is no root of unity.  This file studies
the products `T_w = T_(i_1) ⋯ T_(i_r)` along the reduced words of the elements `w` of the Weyl
group.

* `quantumWeylT_inv_apply_equiv`: `T''_{i,-1}` at `q⁻¹` is `T''_{i,1}` at `q`.
* `prod_quantumWeylT_eq_of_isReducedWord`: `T_w` does not depend on the reduced word.
* `prod_quantumWeylT_E_F_smul_of_wordProd`, `prod_quantumWeylT_longest_smul`: the conjugation of
  `E_l` and `F_l` by `T_w`, if `w α_l` is a simple root and for the longest element.
* `quantumWeylT_prod_simpleVac`, `F_smul_prod_quantumWeylT_simpleVac`: the vectors `T_w v_λ` for a
  highest weight vector `v_λ`, and the lowest weight vector among them.
-/

open Finsupp QuantumGroup QuantumGroup.Uq

namespace FurtherNotions.QuantumWeylWords

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- If `q` is not a root of unity, neither is `q⁻¹`. -/
theorem inv_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : ∀ n : ℕ, n ≠ 0 → q⁻¹ ^ n ≠ 1 :=
  fun n hn h => hq n hn (by rwa [inv_pow, inv_eq_one] at h)

section Inverse

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum C Λ}
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q R) M] [IsScalarTower k (Uq k q R) M]
  {N : Type*} [AddCommGroup N] [Module k N] [Module (Uq k q⁻¹ R) N]
  [IsScalarTower k (Uq k q⁻¹ R) N]

/-- Lusztig's operators `T''_{i,1}` and `T''_{i,-1}` are the same operators for the parameters `q`
and `q⁻¹`: an isomorphism from a module at `q` to a module at `q⁻¹` that commutes with the `E_i` and
`F_i` and exchanges `K_μ` and `K_(-μ)` carries the first to the second. -/
theorem quantumWeylT_inv_apply_equiv (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    (hsup : ⨆ wt, weightSpace q R M wt = ⊤)
    (hE : ∀ x : M, ∃ n : ℕ, E k q R i ^ n • x = 0)
    (hF : ∀ x : M, ∃ n : ℕ, F k q R i ^ n • x = 0) (φ : M ≃ₗ[k] N)
    (hφE : ∀ x, φ (E k q R i • x) = E k q⁻¹ R i • φ x)
    (hφF : ∀ x, φ (F k q R i • x) = F k q⁻¹ R i • φ x)
    (hφK : ∀ μ x, φ (K k q R μ • x) = K k q⁻¹ R (-μ) • φ x) (x : M) :
    quantumWeylT q⁻¹ R N i (φ x) = φ (lusztigT q R M i x) := by
  have hpowE (n : ℕ) (x : M) : φ (E k q R i ^ n • x) = E k q⁻¹ R i ^ n • φ x := by
    induction n generalizing x with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, hφE]
  have hpowF (n : ℕ) (x : M) : φ (F k q R i ^ n • x) = F k q⁻¹ R i ^ n • φ x := by
    induction n generalizing x with
    | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
    | succ n ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, hφF]
  have hdiv (n : ℕ) (x : M) : φ (dividedPowerB (q ^ C.d i) (F k q R i) n • x) =
      dividedPowerB (q⁻¹ ^ C.d i) (F k q⁻¹ R i) n • φ x := by
    rw [inv_pow, dividedPower_inv, dividedPowerB, dividedPowerB, smul_assoc, smul_assoc, map_smul,
      hpowF]
  have hE' (y : N) : ∃ n : ℕ, E k q⁻¹ R i ^ n • y = 0 := by
    obtain ⟨n, hn⟩ := hE (φ.symm y)
    exact ⟨n, by rw [← φ.apply_symm_apply y, ← hpowE, hn, map_zero]⟩
  have hF' (y : N) : ∃ n : ℕ, F k q⁻¹ R i ^ n • y = 0 := by
    obtain ⟨n, hn⟩ := hF (φ.symm y)
    exact ⟨n, by rw [← φ.apply_symm_apply y, ← hpowF, hn, map_zero]⟩
  have hsup' : ⨆ wt, weightSpace q⁻¹ R N wt = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    have h : φ.symm y ∈ ⨆ wt, weightSpace q R M wt := hsup ▸ Submodule.mem_top
    have h1 : (⨆ wt, weightSpace q R M wt) ≤
        (⨆ wt, weightSpace q⁻¹ R N wt).comap (φ : M →ₗ[k] N) := by
      refine iSup_le fun wt z hz => Submodule.mem_iSup_of_mem wt fun μ => ?_
      have h2 := hφK (-μ) z
      rw [neg_neg, hz (-μ), map_smul, map_neg, ← inv_zpow'] at h2
      exact h2.symm
    have h3 := h1 h
    rwa [Submodule.mem_comap, LinearEquiv.coe_coe, φ.apply_symm_apply] at h3
  refine string_induction_of_iSup_weightSpace hq hsup i hE hF
    (P := fun x => quantumWeylT q⁻¹ R N i (φ x) = φ (lusztigT q R M i x)) (by simp)
    (fun x y hx hy => by simp only [map_add, hx, hy]) (fun m j η hj hEη hKη => ?_) x
  have h1 : K k q R (-R.root i) • η = (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) • η := by
    have h2 := congrArg (K k q R (-R.root i) • ·) hKη
    simp only [← mul_smul, K_mul_K, neg_add_cancel, K_zero, one_smul] at h2
    rw [smul_comm] at h2
    conv_rhs => rw [h2, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_smul]
  have h2 := hφK (-R.root i) η
  rw [neg_neg, h1, φ.map_smul, ← inv_zpow', ← inv_pow] at h2
  rw [hdiv, FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul (inv_pow_ne_one hq) i hsup' hE'
    hF' hj (by rw [← hφE, hEη, map_zero]) h2.symm,
    lusztigT_dividedPower_smul hq hsup i hE hF hj hEη hKη, φ.map_smul, hdiv, inv_pow, inv_zpow',
    neg_neg]

end Inverse

section Conjugation

variable [Fintype I] [DecidableEq I]
  {M : Type*} [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]

/-- Conjugation by the operator `T''_{i,-1}` is Lusztig's automorphism `T''_{i,1}` of the quantum
group at `q⁻¹`, which has the same generators `E_i`, `F_i` and has `K_(-μ)` in the place of
`K_μ`. -/
theorem quantumWeylT_ofRootLatticeInv_smul (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I)
    (y : Uq k q⁻¹ (RootDatum.rootLattice C)) (v : M) :
    quantumWeylT q (RootDatum.rootLattice C) M i
        (ofRootLatticeInv q (RootDatum.rootLattice C) y • v) =
      ofRootLatticeInv q (RootDatum.rootLattice C) (braid k q⁻¹ hC (inv_pow_ne_one hq) i y) •
        quantumWeylT q (RootDatum.rootLattice C) M i v := by
  obtain ⟨P, hP⟩ := exists_isSl2WeightModule (C := C) (M := M) hq hsup i
  let ρ : Uq k q⁻¹ (RootDatum.rootLattice C) →ₐ[k] Module.End k M :=
    (Algebra.lsmul k k M).comp (ofRootLatticeInv q (RootDatum.rootLattice C))
  have hρE : ρ (E k q⁻¹ _ i) = Algebra.lsmul k k M (E k q (RootDatum.rootLattice C) i) := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_E]
  have hρF : ρ (F k q⁻¹ _ i) = Algebra.lsmul k k M (F k q (RootDatum.rootLattice C) i) := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_F]
  have hρK (ν : I →₀ ℤ) :
      ρ (K k q⁻¹ _ ν) = Algebra.lsmul k k M (K k q (RootDatum.rootLattice C) (-ν)) := by
    rw [AlgHom.comp_apply, ofRootLatticeInv_K, rootSum_rootLattice_apply]
  have h := LinearMap.congr_fun (braidElt_mul_map_eq_map_braid (ρ := ρ) hC (inv_pow_ne_one hq) i
    (P := fun _ => P) (by
      rw [hρE, hρF, hρK, hρK, inv_pow, ← single_neg, ← single_neg, neg_neg]
      exact hP.inv) y) v
  have hT : braidElt (q⁻¹ ^ C.d i) (dividedPowerB (q⁻¹ ^ C.d i) (ρ (E k q⁻¹ _ i)))
      (dividedPowerB (q⁻¹ ^ C.d i) (ρ (F k q⁻¹ _ i))) P =
      quantumWeylT q (RootDatum.rootLattice C) M i := by
    rw [quantumWeylT_eq_braidElt hq hsup i hP, hρE, hρF, inv_pow]
    congr 1 <;> exact funext fun n => dividedPower_inv _ _ n
  rw [hT, Module.End.mul_apply, Module.End.mul_apply] at h
  exact h

/-- The product `T_(i_1) ⋯ T_(i_r)` of the operators `T''_{i,-1}` along a word conjugates the
quantum group as the product of the automorphisms `T''_{i,1}` at `q⁻¹`. -/
theorem prod_quantumWeylT_ofRootLatticeInv_smul (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I)
    (y : Uq k q⁻¹ (RootDatum.rootLattice C)) (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
        (ofRootLatticeInv q (RootDatum.rootLattice C) y • v) =
      ofRootLatticeInv q (RootDatum.rootLattice C)
          (braidWord k q⁻¹ hC (inv_pow_ne_one hq) w y) •
        (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih,
      quantumWeylT_ofRootLatticeInv_smul hC hq hsup, braidWord_cons, Module.End.mul_apply]

/-- `T_w K_μ = K_(w μ) T_w`. -/
theorem prod_quantumWeylT_K_smul (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I) (μ : I →₀ ℤ)
    (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
        (K k q (RootDatum.rootLattice C) μ • v) =
      K k q (RootDatum.rootLattice C) (C.wordProd w μ) •
        (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v := by
  have h := prod_quantumWeylT_ofRootLatticeInv_smul hC hq hsup w (K k q⁻¹ _ (-μ)) v
  rwa [braidWord_K, ofRootLatticeInv_K, ofRootLatticeInv_K, rootSum_rootLattice_apply,
    rootSum_rootLattice_apply, map_neg, neg_neg, neg_neg] at h

/-- If `w` is reduced and sends the simple root `α_l` to the simple root `α_m`, then
`T_w E_l = E_m T_w` and `T_w F_l = F_m T_w`. -/
theorem prod_quantumWeylT_E_F_smul_of_wordProd [Algebra ℚ k] (hC : C.IsFiniteType)
    (htr : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {w : List I}
    (hw : C.IsReducedWord w) {l m : I} (h : C.wordProd w (single l 1) = single m 1) (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (E k q (RootDatum.rootLattice C) l • v) =
        E k q (RootDatum.rootLattice C) m •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v ∧
      (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (F k q (RootDatum.rootLattice C) l • v) =
        F k q (RootDatum.rootLattice C) m •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X_inv htr
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  have hq := pow_ne_one_of_map_X hσ'
  have hred : C.IsReducedWord (w ++ [l]) := CartanDatum.IsReducedWord.append_singleton C hw l
    (by rw [h]; exact single_nonneg.mpr zero_le_one)
  obtain ⟨hE, hF⟩ := braidWord_E_F_eq_of_map_X hσ hC (inv_pow_ne_one hq) hred h
  have h1 := prod_quantumWeylT_ofRootLatticeInv_smul hC hq hsup w (E k q⁻¹ _ l) v
  have h2 := prod_quantumWeylT_ofRootLatticeInv_smul hC hq hsup w (F k q⁻¹ _ l) v
  rw [hE, ofRootLatticeInv_E, ofRootLatticeInv_E] at h1
  rw [hF, ofRootLatticeInv_F, ofRootLatticeInv_F] at h2
  exact ⟨h1, h2⟩

/-- For the longest element `w₀` with `w₀ α_l = -α_m`: `T_(w₀) E_l = -F_m K_m⁻¹ T_(w₀)` and
`T_(w₀) F_l = -K_m E_m T_(w₀)`. -/
theorem prod_quantumWeylT_longest_smul [Algebra ℚ k] (hC : C.IsFiniteType)
    (htr : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {w : List I}
    (hw : C.IsLongestWord w) {l m : I} (h : C.wordProd w (single l 1) = -single m 1) (v : M) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (E k q (RootDatum.rootLattice C) l • v) =
        (-(F k q (RootDatum.rootLattice C) m *
            K k q (RootDatum.rootLattice C) (single m (-1)))) •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v ∧
      (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod
          (F k q (RootDatum.rootLattice C) l • v) =
        (-(K k q (RootDatum.rootLattice C) (single m 1) *
            E k q (RootDatum.rootLattice C) m)) •
          (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v := by
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X_inv htr
  obtain ⟨σ', hσ'⟩ := exists_ringHom_map_X htr
  have hq := pow_ne_one_of_map_X hσ'
  obtain ⟨τ₀, hτ₀, -⟩ := CartanDatum.existsUnique_isOppositionInvolution hC
  obtain rfl : τ₀ l = m := Finsupp.single_left_injective one_ne_zero
    (neg_injective ((hτ₀.wordProd_single hw l).symm.trans h))
  obtain ⟨hE, hF⟩ := braidWord_longest_E_F hσ hC (inv_pow_ne_one hq) hτ₀ hw l
  have h1 := prod_quantumWeylT_ofRootLatticeInv_smul hC hq hsup w (E k q⁻¹ _ l) v
  have h2 := prod_quantumWeylT_ofRootLatticeInv_smul hC hq hsup w (F k q⁻¹ _ l) v
  rw [hE, ofRootLatticeInv_E, map_neg, map_mul, ofRootLatticeInv_F, ofRootLatticeInv_K,
    rootSum_rootLattice_apply, ← single_neg] at h1
  rw [hF, ofRootLatticeInv_F, map_neg, map_mul, ofRootLatticeInv_E, ofRootLatticeInv_K,
    rootSum_rootLattice_apply, ← single_neg, neg_neg] at h2
  exact ⟨h1, h2⟩

/-- The operators `T''_{i,-1}` satisfy the braid relations, so that the product along a reduced
word depends only on the element of the Weyl group that the word spells. -/
theorem prod_quantumWeylT_eq_of_isReducedWord [Algebra ℚ k] (hC : C.IsFiniteType)
    (htr : Transcendental ℚ (q : k))
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {u v : List I}
    (hu : C.IsReducedWord u) (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    (u.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod =
      (v.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod :=
  hC.prod_map_eq_of_isReducedWord (quantumWeylT_alternating hC htr hsup).2 hu hv h

/-- `T_w` maps the vectors of weight `μ` to vectors of weight `w μ`. -/
theorem prod_quantumWeylT_mem_weightSpace (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I)
    {μ : (I →₀ ℤ) →+ ℤ} {v : M} (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M μ) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod v ∈
      weightSpace q (RootDatum.rootLattice C) M (μ.comp (C.wordProd w.reverse)) := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
    have h := quantumWeylT_mem_weightSpace hC hq hsup i ih
    rwa [AddMonoidHom.comp_assoc, ← CartanDatum.wordProd_append_singleton,
      ← List.reverse_cons] at h

omit [Fintype I] [DecidableEq I] in
/-- Each operator `T''_{i,-1}` of a finite-dimensional module is bijective. -/
theorem quantumWeylT_bijective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (i : I) :
    Function.Bijective (quantumWeylT q (RootDatum.rootLattice C) M i) := by
  have hE := exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hF := exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := M) hq i
  have hT : Function.Surjective (quantumWeylT q (RootDatum.rootLattice C) M i) := fun y => by
    refine string_induction_of_iSup_weightSpace hq hsup i hE hF
      (P := fun y => ∃ x, quantumWeylT q (RootDatum.rootLattice C) M i x = y)
      ⟨0, map_zero _⟩ (fun a b ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]⟩)
      (fun N j η hj hEη hKη => ?_) y
    have h := FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul hq i hsup hE hF
      (Nat.sub_le N j) hEη hKη
    rw [Nat.sub_sub_self hj] at h
    exact ⟨_, (map_smul _ _ _).trans ((congrArg _ h).trans (inv_smul_smul₀ (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Units.ne_zero _)) _))⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hT, hT⟩

omit [Fintype I] [DecidableEq I] in
/-- The products of the operators `T''_{i,-1}` of a finite-dimensional module are bijective. -/
theorem prod_quantumWeylT_bijective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I) :
    Function.Bijective (w.map (quantumWeylT q (RootDatum.rootLattice C) M)).prod := by
  induction w with
  | nil => exact Function.bijective_id
  | cons i w ih => exact (quantumWeylT_bijective hq hsup i).comp ih

end Conjugation

section Extremal

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The pairing with an element of the root lattice is its weight. -/
theorem latticeForm_eq_weight_toWeight (β : I →₀ ℤ) :
    C.latticeForm β = C.weight (C.toWeight β) :=
  CartanDatum.weight_ext fun j => by
    rw [CartanDatum.weight_single, one_mul, CartanDatum.latticeForm_single_right, one_mul,
      CartanDatum.simpleCoroot_eq_sum, CartanDatum.toWeight_apply]

omit [DecidableEq I] in
/-- The pairing with the simple root `α_i`. -/
theorem pairing_eq_latticeForm (i : I) :
    (RootDatum.rootLattice C).pairing i = C.latticeForm (single i 1) := by
  classical
  rw [LatticeDatum.rootLattice_pairing, latticeForm_eq_weight_toWeight,
    Finsupp.single_eq_pi_single, CartanDatum.toWeight_single]

/-- The simple module of highest weight `λ` has no vector of weight `λ + β` for `β > 0`. -/
theorem weightSpace_simpleModule_add_latticeForm (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : I → ℤ) {β : I →₀ ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0) :
    weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) (C.weight x + C.latticeForm β) =
        ⊥ := by
  by_contra h
  rw [latticeForm_eq_weight_toWeight, ← CartanDatum.weight_add] at h
  obtain ⟨ν, hν⟩ := Uq.exists_of_weightSpace_ne_bot hq
    (K_smul_simpleVac q (RootDatum.rootLattice C) _)
    (E_smul_simpleVac q (RootDatum.rootLattice C) _)
    (span_simpleVac q (RootDatum.rootLattice C) _) h
  have h1 : C.toWeight (⇑β + fun i => (ν.count i : ℤ)) = C.toWeight 0 := by
    rw [C.toWeight_zero, C.toWeight_add]
    linear_combination hν
  have h2 := hC.toWeight_injective h1
  refine hβ0 (Finsupp.ext fun i => ?_)
  have h3 := congrFun h2 i
  have h4 := Finsupp.le_def.mp hβ i
  simp only [Pi.add_apply, Pi.zero_apply, Finsupp.coe_zero] at h3 h4 ⊢
  omega

/-- If `u⁻¹ β > 0`, the simple module of highest weight `λ` has no vector of weight `u λ + β`. -/
theorem eq_zero_of_mem_weightSpace_wordProd (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x) (u : List I) {β : I →₀ ℤ}
    (hβ : 0 ≤ C.wordProd u.reverse β) (hβ0 : β ≠ 0)
    {z : SimpleModule q (RootDatum.rootLattice C) (C.weight x)}
    (hz : z ∈ weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
        ((C.weight x).comp (C.wordProd u.reverse) + C.latticeForm β)) : z = 0 := by
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hx
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := k) (q := q) (C := C) x)
  have h1 := prod_quantumWeylT_mem_weightSpace hC hq hsup u.reverse hz
  have h2 : ((C.weight x).comp (C.wordProd u.reverse) + C.latticeForm β).comp (C.wordProd u) =
      C.weight x + C.latticeForm (C.wordProd u.reverse β) := by
    refine AddMonoidHom.ext fun μ => ?_
    have h3 := C.latticeForm_wordProd u (C.wordProd u.reverse β) μ
    rw [C.wordProd_apply_reverse] at h3
    rw [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      C.wordProd_reverse_apply, AddMonoidHom.add_apply, ← h3]
  rw [List.reverse_reverse, h2, weightSpace_simpleModule_add_latticeForm hC hq x hβ fun h =>
    hβ0 (C.wordProd_injective _ (h.trans (map_zero _).symm)), Submodule.mem_bot] at h1
  exact (prod_quantumWeylT_bijective hq hsup u.reverse).1 (h1.trans (map_zero _).symm)

/-- **Extremal vectors.** If `[i, i_1, …, i_r]` is a reduced word, then `E_i` kills the vector
`T_(i_1) ⋯ T_(i_r) v_λ` of the simple module with highest weight vector `v_λ`. -/
theorem E_smul_prod_quantumWeylT_simpleVac (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x) {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) :
    E k q (RootDatum.rootLattice C) i •
      (u.map (quantumWeylT q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
          (simpleVac q (RootDatum.rootLattice C) (C.weight x)) = 0 := by
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hx
  have h := E_smul_mem_weightSpace (prod_quantumWeylT_mem_weightSpace hC hq
    (iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule (k := k) (q := q) x)) u
    (K_smul_simpleVac q (RootDatum.rootLattice C) (C.weight x))) i
  rw [pairing_eq_latticeForm] at h
  have hr := CartanDatum.IsReducedWord.reverse C hu
  rw [List.reverse_cons] at hr
  exact eq_zero_of_mem_weightSpace_wordProd hC hq hx u
    (CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C (b := []) hr) (by simp) h

/-- **The lowest weight vector.** For the longest element `w₀` of the Weyl group, `T_(w₀)` takes the
highest weight vector `v_λ` of the simple module to a nonzero vector that every `F_l` kills. -/
theorem F_smul_prod_quantumWeylT_simpleVac (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x) {w : List I}
    (hw : C.IsLongestWord w) :
    (w.map (quantumWeylT q (RootDatum.rootLattice C)
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
          (simpleVac q (RootDatum.rootLattice C) (C.weight x)) ≠ 0 ∧
      ∀ l, F k q (RootDatum.rootLattice C) l •
        (w.map (quantumWeylT q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
            (simpleVac q (RootDatum.rootLattice C) (C.weight x)) = 0 := by
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hx
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := k) (q := q) (C := C) x)
  refine ⟨fun h => simpleVac_ne_zero q (RootDatum.rootLattice C) (C.weight x)
    ((prod_quantumWeylT_bijective hq hsup w).1 (h.trans (map_zero _).symm)), fun l => ?_⟩
  have h := F_smul_mem_weightSpace (prod_quantumWeylT_mem_weightSpace hC hq hsup w
    (K_smul_simpleVac q (RootDatum.rootLattice C) (C.weight x))) l
  rw [pairing_eq_latticeForm, sub_eq_add_neg, ← map_neg] at h
  refine eq_zero_of_mem_weightSpace_wordProd hC hq hx w ?_ (by simp) h
  rw [map_neg]
  exact neg_nonneg.mpr (CartanDatum.IsLongestWord.wordProd_single_nonpos C
    (CartanDatum.IsLongestWord.reverse C hw) l)

/-- **Extremal vectors.** For a reduced word `[i, i_1, …, i_r]` the number
`n = ⟨s_(i_1) ⋯ s_(i_r) λ, α_i^∨⟩` is natural, and `T_i` takes the vector `T_(i_1) ⋯ T_(i_r) v_λ` of
the simple module of highest weight `λ` to `(-1)^n q_i^(-n) F_i^(n)` of it. -/
theorem quantumWeylT_prod_simpleVac (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x) {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) :
    ∃ n : ℕ, C.weightWord u x i = n ∧
      quantumWeylT q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) i
          ((u.map (quantumWeylT q (RootDatum.rootLattice C)
            (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
              (simpleVac q (RootDatum.rootLattice C) (C.weight x))) =
        ((-1 : k) ^ n * (((q ^ C.d i) ^ (-(n : ℤ)) : kˣ) : k)) •
          dividedPowerB (q ^ C.d i) (F k q (RootDatum.rootLattice C) i) n •
            (u.map (quantumWeylT q (RootDatum.rootLattice C)
              (SimpleModule q (RootDatum.rootLattice C) (C.weight x)))).prod
                (simpleVac q (RootDatum.rootLattice C) (C.weight x)) := by
  have := finiteDimensional_simpleModule (k := k) (q := q) hC hq hx
  have hsup := iSup_weightSpace_eq_top_of_isTypeOne
    (isTypeOne_simpleModule (k := k) (q := q) (C := C) x)
  have hw : (C.weight x).comp (C.wordProd u.reverse) = C.weight (C.weightWord u x) :=
    AddMonoidHom.ext fun μ => (C.weight_weightWord u x μ).symm
  have h0 : 0 ≤ C.weightWord u x i := by
    have hβ : 0 ≤ C.wordProd u.reverse (single i 1) := by
      have h := CartanDatum.IsReducedWord.reverse C hu
      rw [List.reverse_cons] at h
      exact CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C (b := []) h
    have h : 0 ≤ C.weight x (C.wordProd u.reverse (single i 1)) := by
      rw [CartanDatum.weight, Finsupp.liftAddHom_apply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (Finsupp.le_def.mp hβ j)
        (mul_nonneg (Int.natCast_nonneg _) (hx j))
    rw [← C.weight_weightWord, C.weight_single, one_mul] at h
    exact nonneg_of_mul_nonneg_right h (by exact_mod_cast C.d_pos i)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  refine ⟨n, hn, ?_⟩
  have hη := prod_quantumWeylT_mem_weightSpace hC hq hsup u
    (K_smul_simpleVac q (RootDatum.rootLattice C) (C.weight x))
  rw [hw] at hη
  have h := FurtherTheory.QuantumWeyl.quantumWeylT_dividedPower_smul hq i hsup
    (exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) hq i)
    (exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) hq i) (N := n) (Nat.zero_le n)
    (E_smul_prod_quantumWeylT_simpleVac hC hq hx hu) ((hη _).trans ?_)
  · simpa using h
  · rw [weight_rootLattice_root, hn, zpow_mul, zpow_natCast q]

end Extremal

end FurtherNotions.QuantumWeylWords
