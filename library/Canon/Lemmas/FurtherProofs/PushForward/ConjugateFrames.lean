/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Normalizer

/-!
# The frames of a compact form are conjugate

Two maximal tori of a simply connected compact form, each with its simple roots, are conjugate in
the group: an element carries a regular vector of the closed chamber of the first to a vector of the
closed chamber of the second, and then the first torus to the second and simple roots to simple
roots.

## Main results

* `LieStrata.IsCompactFrame.exists_conj_coroot`: the simple coroots of two frames with one
  conjugation are conjugate, up to a bijection that respects the Cartan matrices.
-/

open LieAlgebra

noncomputable section

/-- Natural numbers with sum one. -/
theorem exists_eq_single_of_sum_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] {θ : κ → ℤ}
    (h0 : ∀ j, 0 ≤ θ j) (h1 : ∑ j, θ j = 1) : ∃ j, θ = Pi.single j 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  have h2 := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ j)
  have h3 : 0 ≤ ∑ k ∈ Finset.univ.erase j, θ k := Finset.sum_nonneg fun k _ => h0 k
  have h4 := h0 j
  have h5 : ∑ k ∈ Finset.univ.erase j, θ k = 0 := by omega
  refine ⟨j, funext fun k => ?_⟩
  rcases eq_or_ne k j with rfl | hk
  · rw [Pi.single_eq_same]
    omega
  · rw [Pi.single_eq_of_ne hk]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 k).1 h5 k (by simp [hk])

/-- The image of an `sl₂`-triple under an isomorphism. -/
theorem IsSl2Triple.map_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L] {h x y : L}
    (t : IsSl2Triple h x y) (e : L ≃ₗ⁅ℂ⁆ L) : IsSl2Triple (e h) (e x) (e y) where
  h_ne_zero h0 := t.h_ne_zero (e.toLinearEquiv.map_eq_zero_iff.1 h0)
  lie_e_f := by rw [← LieEquiv.map_lie, t.lie_e_f]
  lie_h_e_nsmul := by rw [← LieEquiv.map_lie, t.lie_h_e_nsmul, map_nsmul]
  lie_h_f_nsmul := by rw [← LieEquiv.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]

namespace LieStrata

variable {ι ι' L : Type*} [Fintype ι] [Fintype ι'] [LieRing L] [LieAlgebra ℂ L]
  {H H' : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {b' : LieAlgebra.Basis ι' H'}

omit [Fintype ι'] in
/-- A coordinate vector. -/
theorem cartanVec_single [DecidableEq ι] (i : ι) : cartanVec b (Pi.single i 1) = b.h i := by
  simp [cartanVec, Pi.single_apply]

omit [Fintype ι'] in
/-- The values of a root are determined by those of the simple roots. -/
theorem rootForm_eq_sum [DecidableEq ι] (β : ι → ℤ) (x : ι → ℝ) :
    rootForm b β x = ∑ i, β i * rootForm b (Pi.single i 1) x := by
  simp only [rootForm_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An isomorphism of Lie algebras that carries one real Cartan subalgebra to another carries weight
vectors to weight vectors. -/
theorem exists_map_mem_weightSpace (e : L ≃ₗ⁅ℂ⁆ L) {S : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ)}
    (hS : ∀ x, e (cartanVec b x) = cartanVec b' (S x)) {β : ι → ℤ} {y : L}
    (hy : y ∈ b.weightSpace β) (hy0 : y ≠ 0) :
    ∃ θ : ι' → ℤ, e y ∈ b'.weightSpace θ ∧ ∀ x, rootForm b' θ (S x) = rootForm b β x := by
  classical
  have hey : ∀ x, ⁅cartanVec b' x, e y⁆ = (rootForm b β (S.symm x) : ℂ) • e y := fun x => by
    rw [← S.apply_symm_apply x, ← hS, ← LieEquiv.map_lie, lie_cartanVec b hy,
      S.symm_apply_apply]
    exact map_smul e.toLinearEquiv _ y
  have hey0 : e y ≠ 0 := fun h => hy0 (e.toLinearEquiv.map_eq_zero_iff.1 h)
  obtain ⟨θ, hθ, hμ⟩ := b'.exists_mem_weightSpace_of_lie_h hey0
    (μ := fun j => (rootForm b β (S.symm (Pi.single j 1)) : ℂ)) fun j => by
      rw [← cartanVec_single, hey]
  have heq : rootForm b' θ = (rootForm b β).comp S.symm.toLinearMap :=
    LinearMap.pi_ext fun j c => by
      rw [show (Pi.single j c : ι' → ℝ) = c • Pi.single j 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul]
      congr 1
      rw [rootForm_single, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
      have h1 := hμ j
      rw [← Complex.ofReal_intCast, Complex.ofReal_inj] at h1
      exact h1.symm
  exact ⟨θ, hθ, fun x => by rw [heq]; simp⟩

omit [Fintype ι'] in
/-- The elements of the real Cartan subalgebra commute. -/
theorem lie_cartanVec_cartanVec (x y : ι → ℝ) : ⁅cartanVec b x, cartanVec b y⁆ = 0 := by
  simp only [cartanVec, LinearMap.coe_mk, AddHom.coe_mk, sum_lie, lie_sum, smul_lie, lie_smul,
    b.lie_h_h, smul_zero, Finset.sum_const_zero]

variable {n : Type*} [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L} [FiniteDimensional ℂ L]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ) (hF' : IsCompactFrame G φ b' τ)
include hF

omit [Fintype ι'] in
/-- The real elements that commute with a regular element of the real Cartan subalgebra. -/
theorem exists_eq_cartanVec {r : ι → ℝ} (hr : ∀ α ∈ rootForms b, α r ≠ 0) {y : L}
    (h : ⁅cartanVec b r, y⁆ = 0) (hy : τ y = -y) : ∃ x, y = cartanVec b x := by
  have hG := hF.isCompactForm
  have h1 : y ∈ H := hF.mem_cartan_of_commute hr (by
    refine sub_eq_zero.1 ?_
    rw [torusDir, ← hG.map_lie, smul_lie, h, smul_zero, map_zero])
  obtain ⟨x, hx⟩ := hF.exists_torusDir_eq (x := (2 * Real.pi * Complex.I : ℂ) • y)
    (H.smul_mem _ h1) (by
      rw [LinearMap.map_smulₛₗ, hy, map_mul, map_mul, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_smul_neg])
  exact ⟨x, smul_right_injective L Complex.two_pi_I_ne_zero (hG.injective hx)⟩

variable [IsKilling ℂ L]
include hF'

/-- **The coordinates of conjugate tori**: an automorphism that carries a regular element of the
real Cartan subalgebra to an element of the other one carries one to the other. -/
theorem exists_equiv_of_map_cartanVec {e : L ≃ₗ⁅ℂ⁆ L} (he : ∀ y, τ (e y) = e (τ y))
    {u : ι → ℝ} (hu : ∀ α ∈ rootForms b, α u ≠ 0) {v : ι' → ℝ}
    (hv : e (cartanVec b u) = cartanVec b' v) :
    ∃ S : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ), ∀ x, e (cartanVec b x) = cartanVec b' (S x) := by
  classical
  have hinj : Function.Injective e := e.injective
  have hT (x : ι' → ℝ) : ∃ y, e.symm (cartanVec b' x) = cartanVec b y := by
    refine hF.exists_eq_cartanVec hu (hinj ?_) (hinj ?_)
    · rw [LieEquiv.map_lie, hv, e.apply_symm_apply, lie_cartanVec_cartanVec]
      exact (map_zero e.toLinearEquiv).symm
    · rw [← he, e.apply_symm_apply, hF'.conj_cartanVec]
      exact ((map_neg e.toLinearEquiv _).trans (congrArg Neg.neg (e.apply_symm_apply _))).symm
  obtain ⟨u', hu'⟩ := hF'.alcoveSystem.exists_simple_eq fun _ => 1
  have hS (x : ι → ℝ) : ∃ y, e (cartanVec b x) = cartanVec b' y := by
    refine hF'.exists_eq_cartanVec (r := u') (fun α hα => hF'.alcoveSystem.apply_ne_zero_of_pos
      (fun i => by rw [hu']; norm_num) hα) ?_ ?_
    · obtain ⟨y, hy⟩ := hT u'
      rw [← e.apply_symm_apply (cartanVec b' u'), hy, ← LieEquiv.map_lie, lie_cartanVec_cartanVec]
      exact map_zero e.toLinearEquiv
    · rw [he, hF.conj_cartanVec]
      exact map_neg e.toLinearEquiv _
  choose S hS using hS
  choose T hT using hT
  refine ⟨{ toFun := S, invFun := T, map_add' := fun x y => ?_, map_smul' := fun c x => ?_,
            left_inv := fun x => ?_, right_inv := fun x => ?_ }, hS⟩
  · refine cartanVec_injective (b := b') ?_
    rw [← hS, map_add, map_add, map_add, ← hS, ← hS]
  · refine cartanVec_injective (b := b') ?_
    rw [← hS, RingHom.id_apply, map_smul (cartanVec b), map_smul (cartanVec b'), ← hS,
      ← Complex.coe_smul, ← Complex.coe_smul]
    exact map_smul e.toLinearEquiv _ _
  · refine cartanVec_injective (b := b) ?_
    rw [← hT, ← hS, e.symm_apply_apply]
  · refine cartanVec_injective (b := b') ?_
    rw [← hS, ← hT, e.apply_symm_apply]

/-- **Chevalley generators that make frames with one conjugation have conjugate coroots**, up to a
bijection that respects the Cartan matrices. -/
theorem exists_conj_coroot :
    ∃ g ∈ G, ∃ f : ι ≃ ι', (∀ i, φ (b'.h (f i)) = g * φ (b.h i) * g.adjugate) ∧
      ∀ i j, b'.A (f i) (f j) = b.A i j := by
  classical
  have hG := hF.isCompactForm
  obtain ⟨u, hu⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hreg : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu]; norm_num) hα
  obtain ⟨g₁, hg₁, z, hz⟩ :=
    hF'.exists_conj_torusDir_of_fixed (hF.conj_smul_cartanVec (2 * Real.pi) u)
  obtain ⟨A, hA, hdom⟩ := hF'.alcoveSystem.exists_isDominant z
  obtain ⟨p, hp, hpA⟩ := hF'.mem_torusNormalizer.1 hA
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint (mul_mem hp hg₁)
  have hv : e (cartanVec b u) = cartanVec b' (A z) := by
    have h1 : φ (e ((2 * Real.pi * Complex.I : ℂ) • cartanVec b u)) = torusDir b' φ (A z) := by
      rw [he, ← hpA, ← hz, ← torusDir_eq, Matrix.adjugate_mul_distrib]
      simp only [torusDir, mul_assoc]
    exact smul_right_injective L Complex.two_pi_I_ne_zero
      ((map_smul e.toLinearEquiv _ _).symm.trans (hG.injective h1))
  obtain ⟨S, hS⟩ := hF.exists_equiv_of_map_cartanVec hF' heτ hreg hv
  have hSu : S u = A z := cartanVec_injective (b := b') (by rw [← hS, hv])
  have hone (j : ι') : 1 ≤ rootForm b' (Pi.single j 1) (S u) := by
    have he0 : e.symm (b'.e j) ≠ 0 := fun h =>
      (b'.sl2 j).e_ne_zero (e.symm.toLinearEquiv.map_eq_zero_iff.1 h)
    obtain ⟨θ, hθe, hθ⟩ := exists_map_mem_weightSpace e.symm (b' := b) (S := S.symm) (fun x => by
      rw [← S.apply_symm_apply x, ← hS, e.symm_apply_apply, S.symm_apply_apply])
      (b'.e_mem_weightSpace j) (b'.sl2 j).e_ne_zero
    have hθ0 : θ ≠ 0 := fun h => by
      have h1 := hθ (Pi.single j 1)
      rw [h, rootForm_single] at h1
      simp [rootForm_apply, Pi.single_apply, b'.A_diag_eq_two_of_field] at h1
    have h4 := hreg _ (mem_rootForms.2 ⟨θ, hθ0, (Submodule.ne_bot_iff _).2 ⟨_, hθe, he0⟩, rfl⟩)
    have h1 := hθ (S u)
    have h2 : rootForm b θ u = ((∑ i, θ i : ℤ) : ℝ) := by
      rw [rootForm_eq_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show rootForm b (Pi.single i 1) u = 1 from hu i, mul_one]
    rw [S.symm_apply_apply, h2] at h1
    have h3 : 0 ≤ rootForm b' (Pi.single j 1) (S u) := hSu ▸ hdom j
    rw [← h1] at h3 ⊢
    rw [h2] at h4
    have h5 : 0 ≤ ∑ i, θ i := by exact_mod_cast h3
    have h6 : ∑ i, θ i ≠ 0 := by exact_mod_cast h4
    exact_mod_cast (show 1 ≤ ∑ i, θ i by omega)
  have hf (i : ι) : ∃ j, e (b.e i) ∈ b'.weightSpace (Pi.single j 1) ∧
      ∀ x, rootForm b' (Pi.single j 1) (S x) = rootForm b (Pi.single i 1) x := by
    obtain ⟨θ, hθe, hθ⟩ := exists_map_mem_weightSpace (b' := b') e hS (b.e_mem_weightSpace i)
      (b.sl2 i).e_ne_zero
    have h1 : ∑ j, (θ j : ℝ) * rootForm b' (Pi.single j 1) (S u) = 1 := by
      rw [← rootForm_eq_sum, hθ]
      exact hu i
    have h2 : ∀ j, 0 ≤ θ j := (b'.nonneg_or_nonpos_of_weightSpace_ne_bot ((Submodule.ne_bot_iff _).2
      ⟨_, hθe, fun h => (b.sl2 i).e_ne_zero (e.toLinearEquiv.map_eq_zero_iff.1 h)⟩)).resolve_right
        fun h => by
        have h3 : ∑ j, (θ j : ℝ) * rootForm b' (Pi.single j 1) (S u) ≤ 0 :=
          Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 (h j))
            (zero_le_one.trans (hone j))
        linarith
    have h3 : ((∑ j, θ j : ℤ) : ℝ) ≤ 1 := by
      rw [← h1, Int.cast_sum]
      exact Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (Int.cast_nonneg (h2 j)) (hone j)
    have h4 : 0 < ∑ j, θ j := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => h2 j) fun h => by
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => h2 j).1 h.symm
      simp [h5] at h1
    have h5 : ∑ j, θ j ≤ 1 := by exact_mod_cast h3
    obtain ⟨j, rfl⟩ := exists_eq_single_of_sum_eq_one h2 (by omega)
    exact ⟨j, hθe, hθ⟩
  choose f hf hfS using hf
  have hSf (i : ι) : S (Pi.single i 1) = Pi.single (f i) 1 := by
    refine (hF'.corootOf_eq (hF'.alcoveSystem.simple_mem (f i))
      ⟨_, e (b.e i), rfl, hf i, ?_, ?_⟩).symm.trans (hF'.alcoveSystem.coroot_simple (f i))
    · change rootForm b' (Pi.single (f i) 1) _ = 2
      rw [hfS, rootForm_single]
      simp [Pi.single_apply, b.A_diag_eq_two_of_field]
    · rw [← hS, heτ, ← map_neg e]
      exact (hF.isSl2Triple_simple i).map_lieEquiv e
  have hh (i : ι) : e (b.h i) = b'.h (f i) := by
    rw [← cartanVec_single, hS, hSf, cartanVec_single]
  have hinj : Function.Injective f := fun i j hij => by
    have h1 := S.injective ((hSf i).trans ((congrArg (Pi.single · 1) hij).trans (hSf j).symm))
    by_contra hne
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  refine ⟨p * g₁, mul_mem hp hg₁, Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simpa using S.finrank_eq⟩),
    fun i => ?_, fun i j => ?_⟩
  · rw [Equiv.ofBijective_apply, ← hh, he]
  · have h1 := hfS i (Pi.single j 1)
    rw [hSf, rootForm_single, rootForm_single] at h1
    simpa [Pi.single_apply] using h1

end IsCompactFrame

end LieStrata
