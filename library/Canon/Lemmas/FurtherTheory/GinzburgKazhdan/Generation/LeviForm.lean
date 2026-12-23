/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Inequality
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.LeviWeights
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.TraceForm

/-!
# Invariant forms on a parabolic subalgebra from highest weight modules

Let `p` be the parabolic subalgebra of an element `θ` of the Cartan subalgebra.  It preserves the
highest eigenspace of `θ` on a highest weight module.  The traces of the products of operators on
this eigenspace, twisted by a character of `p`, make an invariant form on `p`.

## Main statements

* `cartanForm_lie_eq_zero`: the characters of `p`.
* `exists_form_of_highest`: the invariant form and its values on the Cartan subalgebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {θ : H}

/-- An eigenvector of an element of the Cartan subalgebra is a sum of root vectors. -/
theorem eigenspace_ad_le (θ : H) (a : K) : (ad K L (θ : L)).eigenspace a ≤
    ⨆ (α : Weight K H L) (_ : α θ = a), (rootSpace H α).toSubmodule :=
  eigenspace_le_iSup (c := fun α : Weight K H L => α θ)
    (fun α x hx => End.mem_eigenspace_iff.2 (lie_eq_smul_of_mem_rootSpace hx θ))
    (by rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' K H L]; rfl) a

variable (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)

include hθ

/-- The root vectors of the positive roots are in the parabolic subalgebra. -/
theorem gradedPart_principalElement_le : gradedPart (K := K) (principalElement b : L) {n | 0 < n} ≤
    (parabolic (K := K) (θ : L)).toSubmodule := by
  refine iSup₂_le fun n (hn : 0 < n) => (eigenspace_ad_le _ _).trans (iSup₂_le fun α hα x hx => ?_)
  have hα0 : α.IsNonZero := fun h0 =>
    hn.ne' (Int.cast_eq_zero.1 (hα.symm.trans (congrFun h0 (principalElement b))))
  let β : H.root := ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα0⟩⟩
  have hβ : b.IsPos β := by
    have h : ((b.height β : ℤ) : K) = (n : ℤ) := (root_principalElement b β).symm.trans hα
    rw [RootPairing.Base.isPos_iff, Int.cast_injective h]
    exact hn
  obtain ⟨m, hm⟩ := exists_nat_root_apply hθ hβ
  refine Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_nonneg m) ?_)
  rw [End.mem_eigenspace_iff, Int.cast_natCast, ← hm]
  exact lie_eq_smul_of_mem_rootSpace hx θ

/-- A linear form that vanishes at the coroots of the centraliser of `θ` is represented by an
element that commutes with this centraliser. -/
theorem lie_cartanEquivDual_symm_eq_zero {χ : Dual K H}
    (hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → χ (coroot i.1) = 0) {z : L}
    (hz : ⁅(θ : L), z⁆ = 0) : ⁅(((cartanEquivDual H).symm χ : H) : L), z⁆ = 0 := by
  suffices (ad K L (θ : L)).eigenspace 0 ≤
      LinearMap.ker (ad K L (((cartanEquivDual H).symm χ : H) : L)) from
    this (End.mem_eigenspace_iff.2 (by rw [ad_apply, hz, zero_smul]))
  refine (eigenspace_ad_le _ _).trans (iSup₂_le fun α hα x hx => ?_)
  rw [LinearMap.mem_ker, ad_apply]
  refine (lie_eq_smul_of_mem_rootSpace hx _).trans ?_
  suffices α ((cartanEquivDual H).symm χ) = 0 by rw [this, zero_smul]
  by_cases hα0 : α.IsZero
  · exact congrFun hα0 _
  let β : H.root := ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα0⟩⟩
  obtain ⟨c, -, hc⟩ := exists_forall_dualForm_root β
  have h1 : α ((cartanEquivDual H).symm χ) = c * χ (coroot α) :=
    (dualForm_comm ((rootSystem H).root β) χ).trans (hc χ)
  have hpos : ∀ γ : H.root, b.IsPos γ → (rootSystem H).root γ θ = 0 → χ (coroot γ.1) = 0 :=
    fun γ hγ h0 => (AddSubmonoid.mem_bot).1
      (apply_coroot_mem hθ (fun i hi hi0 => AddSubmonoid.mem_bot.2 (hχ i hi hi0)) hγ h0)
  suffices χ (coroot α) = 0 by rw [h1, this, mul_zero]
  let := (rootSystem H).indexNeg
  rcases RootPairing.Base.IsPos.or_neg b β with h | h
  · exact hpos β h hα
  · have h2 := hpos _ h (by
      rw [show (rootSystem H).root (-β) = -(rootSystem H).root β from
        ((rootSystem H).root_reflectionPerm β β).trans ((rootSystem H).reflection_apply_self β),
        LinearMap.neg_apply, neg_eq_zero]
      exact hα)
    rwa [show coroot (-β).1 = -coroot β.1 from coroot_reflectionPerm_self β, map_neg,
      neg_eq_zero] at h2

/-- A linear form that vanishes at the coroots of the centraliser of `θ` is a character of the
parabolic subalgebra. -/
theorem cartanForm_lie_eq_zero {χ : Dual K H}
    (hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → χ (coroot i.1) = 0) {z y : L}
    (hz : z ∈ parabolic (K := K) (θ : L)) (hy : y ∈ parabolic (K := K) (θ : L)) :
    cartanForm χ ⁅z, y⁆ = 0 := by
  set t : L := (((cartanEquivDual H).symm χ : H) : L) with ht
  have key : ∀ {m n : ℤ}, 0 ≤ m → 0 ≤ n → ∀ {z y : L}, ⁅(θ : L), z⁆ = (m : K) • z →
      ⁅(θ : L), y⁆ = (n : K) • y → cartanForm χ ⁅z, y⁆ = 0 := by
    intro m n hm hn z y hz hy
    have hinv : ∀ x w : L, cartanForm χ ⁅x, w⁆ = killingForm K L ⁅t, x⁆ w := fun x w =>
      (traceForm_apply_lie_apply K L L t x w).symm
    by_cases h0 : m = 0
    · rw [h0, Int.cast_zero, zero_smul] at hz
      rw [hinv, lie_cartanEquivDual_symm_eq_zero hθ hχ hz, map_zero, LinearMap.zero_apply]
    · have h1 : cartanForm χ ⁅(θ : L), ⁅z, y⁆⁆ = 0 := by
        have h2 : ⁅t, (θ : L)⁆ = 0 := congrArg Subtype.val
          (trivial_lie_zero H H ((cartanEquivDual H).symm χ) θ)
        rw [hinv, h2, map_zero, LinearMap.zero_apply]
      rw [leibniz_lie, hz, hy, smul_lie, lie_smul, ← add_smul, map_smul, smul_eq_mul,
        ← Int.cast_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Int.cast_ne_zero.2 (by omega))
  have h1 : ∀ {m : ℤ}, 0 ≤ m → ∀ {z : L}, ⁅(θ : L), z⁆ = (m : K) • z →
      ∀ y ∈ parabolic (K := K) (θ : L), cartanForm χ ⁅z, y⁆ = 0 := fun {m} hm {z} hz =>
    show gradedPart (K := K) (θ : L) {n | 0 ≤ n} ≤ LinearMap.ker (cartanForm χ ∘ₗ ad K L z) from
      iSup₂_le fun n hn y hy => key hm hn hz (End.mem_eigenspace_iff.1 hy)
  have h2 : ∀ z ∈ parabolic (K := K) (θ : L), cartanForm χ ⁅y, z⁆ = 0 :=
    show gradedPart (K := K) (θ : L) {n | 0 ≤ n} ≤ LinearMap.ker (cartanForm χ ∘ₗ ad K L y) from
      iSup₂_le fun m hm z hz => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, ad_apply, ← lie_skew, map_neg,
          h1 hm (End.mem_eigenspace_iff.1 hz) y hy, neg_zero]
  rw [← lie_skew, map_neg, h2 z hz, neg_zero]

section Module

open formalCharacter UniversalEnvelopingAlgebra

variable {V : Type*} [AddCommGroup V] [Module K V] [Module (UniversalEnvelopingAlgebra K L) V]
  [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] {g : V} {μ : Dual K H}
  (hn : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ι K x • g = 0)
  (hh : ∀ h : H, ι K (h : L) • g = μ h • g)
  (hgen : ∀ m : V, ∃ u : UniversalEnvelopingAlgebra K L, u • g = m)

include hn hh hgen

omit hθ in
/-- The weight spaces span a highest weight module. -/
theorem iSup_weightSpace_eq_top : ⨆ τ, weightSpace H V τ = ⊤ :=
  top_le_iff.1 <| (iSup_weightSpace_lowered_eq_top hn hh hgen).ge.trans
    (iSup₂_le fun ν _ => le_iSup (weightSpace H V) ν)

/-- The eigenvalues of `θ` on a highest weight module are not higher than the one of the highest
weight. -/
theorem eigenspace_add_eq_bot {m : ℤ} (hm : 0 < m) :
    (envelopingAction K L V (θ : L)).eigenspace (μ θ + m) = ⊥ := by
  refine eq_bot_iff.2 ((eigenspace_le_iSup (W := weightSpace H V) (c := fun τ => τ θ)
    (fun τ v hv => End.mem_eigenspace_iff.2 (mem_weightSpace_iff.1 hv θ))
    (iSup_weightSpace_eq_top hn hh hgen) _).trans (iSup₂_le fun τ hτ => ?_))
  by_contra hne
  obtain ⟨k, hk, -⟩ := exists_nat_apply_of_mem_closure hθ
    (sub_mem_closure_of_weightSpace_ne_bot hn hh hgen fun h => hne h.le)
  rw [LinearMap.sub_apply, hτ, sub_add_cancel_left] at hk
  have h1 : ((-m : ℤ) : K) = ((k : ℤ) : K) := by rw [Int.cast_neg, hk, Int.cast_natCast]
  have := Int.cast_injective h1
  omega

open scoped Classical in
/-- The part of highest degree of a highest weight module, twisted by a character of the parabolic
subalgebra, gives an invariant form on this subalgebra. -/
theorem exists_form_of_highest [FiniteDimensional K V] {χ : Dual K H}
    (hχ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → χ (coroot i.1) = 0) (n : ℕ) :
    ∃ φ : MultilinearMap K (fun _ : Fin n => L) K,
      (∀ z ∈ parabolic (K := K) (θ : L), ∀ y : Fin n → L, (∀ i, y i ∈ parabolic (K := K) (θ : L)) →
        ∑ i, φ (Function.update y i ⁅z, y i⁆) = 0) ∧
      ∀ h : H, ∀ y ∈ gradedPart (K := K) (principalElement b : L) {n | 0 < n},
        (φ fun _ => (h : L) + y) =
          ∑ τ ∈ (finite_setOf_weightSpace_ne_bot (H := H) (M := V)).toFinset,
            (if τ θ = μ θ then (τ h - χ h) ^ n else 0) * finrank K (weightSpace H V τ) := by
  set ρ : L →ₗ⁅K⁆ End K V := envelopingAction K L V with hρ
  have hρw : ∀ {τ : Dual K H} {v : V}, v ∈ weightSpace H V τ → ∀ h : H, ρ (h : L) v = τ h • v :=
    fun hv h => mem_weightSpace_iff.1 hv h
  obtain ⟨q, hq1, hq0⟩ := exists_spectral_projection (ρ (θ : L)) (μ θ)
  set P : End K V := Polynomial.aeval (ρ (θ : L)) q
  have hPw : ∀ {τ : Dual K H} {v : V}, v ∈ weightSpace H V τ →
      P v = (if τ θ = μ θ then 1 else 0 : K) • v := fun {τ} {v} hv => by
    split_ifs with h
    · rw [one_smul]
      exact hq1 v (h ▸ hρw hv θ)
    · rw [zero_smul]
      exact hq0 _ h v (hρw hv θ)
  have hext : ∀ {X Y : End K V}, (∀ τ, ∀ v ∈ weightSpace H V τ, X v = Y v) → X = Y := fun h =>
    LinearMap.eqLocus_eq_top.1 (top_le_iff.1 ((iSup_weightSpace_eq_top hn hh hgen).ge.trans
      (iSup_le h)))
  let B : L →ₗ[K] End K V := ρ.toLinearMap - (cartanForm χ).smulRight 1
  have hB : ∀ x, B x = ρ x - cartanForm χ x • 1 := fun _ => rfl
  have hBlie : ∀ z ∈ parabolic (K := K) (θ : L), ∀ y ∈ parabolic (K := K) (θ : L),
      B ⁅z, y⁆ = B z * B y - B y * B z := fun z hz y hy => by
    rw [hB, cartanForm_lie_eq_zero hθ hχ hz hy, zero_smul, sub_zero, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, hB, hB]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hP : P * P = P := hext fun τ v hv => by
    rw [End.mul_apply, hPw hv, map_smul, hPw hv]
    split_ifs <;> simp
  have hPB : ∀ z ∈ parabolic (K := K) (θ : L), P * B z * P = B z * P := fun z hz =>
    hext fun τ v hv => by
      rw [End.mul_apply, End.mul_apply, End.mul_apply, hPw hv]
      split_ifs with h
      swap
      · rw [zero_smul, map_zero, map_zero]
      rw [one_smul]
      have hv' : v ∈ (ρ (θ : L)).eigenspace (μ θ) := End.mem_eigenspace_iff.2 (h ▸ hρw hv θ)
      refine hq1 _ (End.mem_eigenspace_iff.1 ?_)
      rw [hB, LinearMap.sub_apply]
      exact sub_mem (apply_mem_eigenspace (fun m hm => eigenspace_add_eq_bot hθ hn hh hgen hm)
        hv' hz) (Submodule.smul_mem _ _ hv')
  obtain ⟨φ, hφ, hφ'⟩ := exists_traceForm (parabolic (K := K) (θ : L)) hBlie hP hPB n
  refine ⟨φ, hφ, fun h y hy => ?_⟩
  have hBw : ∀ {τ : Dual K H} {v : V}, v ∈ weightSpace H V τ → ∀ h : H,
      B (h : L) v = (τ h - χ h) • v := fun hv h => by
    rw [hB, LinearMap.sub_apply, hρw hv, cartanForm_coe, sub_smul]
    rfl
  have hmem : ∀ X : End K V, (∀ τ, ∀ v ∈ weightSpace H V τ, ∃ a : K, X v = a • v) →
      X ∈ gradedPart (K := K) (B (principalElement b : L)) {0} := fun X hX => by
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem rfl ?_)
    rw [End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket, Int.cast_zero,
      zero_smul, sub_eq_zero]
    refine hext fun τ v hv => ?_
    obtain ⟨a, ha⟩ := hX τ v hv
    rw [End.mul_apply, End.mul_apply, ha, hBw hv, map_smul, map_smul, hBw hv, ha, smul_comm]
  have hy' : B y ∈ gradedPart (K := K) (B (principalElement b : L)) {n | 0 < n} := by
    suffices gradedPart (K := K) (principalElement b : L) {n | 0 < n} ≤
        (gradedPart (K := K) (B (principalElement b : L)) {n | 0 < n}).comap B from this hy
    refine iSup₂_le fun m hm x hx => Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ?_)
    have hxp := gradedPart_principalElement_le hθ
      (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm hx))
    rw [End.mem_eigenspace_iff, ad_apply, LieRing.of_associative_ring_bracket,
      ← hBlie _ (coe_mem_parabolic _) x hxp, ← map_smul]
    exact congrArg B (End.mem_eigenspace_iff.1 hx)
  rw [hφ', map_add, trace_mul_add_pow (hmem P fun τ v hv => ⟨_, hPw hv⟩)
    (hmem _ fun τ v hv => ⟨_, hBw hv h⟩) hy']
  have hpow : ∀ {τ : Dual K H} {v : V}, v ∈ weightSpace H V τ →
      (P * B (h : L) ^ n) v = (if τ θ = μ θ then (τ h - χ h) ^ n else 0) • v := fun {τ} {v} hv => by
    have h1 : (B (h : L) ^ n) v = (τ h - χ h) ^ n • v := by
      clear hφ hφ' φ
      induction n with
      | zero => rw [pow_zero, pow_zero, one_smul, End.one_apply]
      | succ n ih => rw [pow_succ', End.mul_apply, ih, map_smul, hBw hv, smul_smul, pow_succ]
    rw [End.mul_apply, h1, map_smul, hPw hv, smul_smul, mul_ite, mul_one, mul_zero]
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace H V) (iSup_weightSpace_eq_top hn hh hgen)
  rw [LinearMap.trace_eq_sum_trace_restrict' hint finite_setOf_weightSpace_ne_bot fun τ v hv => by
    rw [SetLike.mem_coe, hpow hv]
    exact Submodule.smul_mem _ _ hv]
  refine Finset.sum_congr rfl fun τ _ => ?_
  trans LinearMap.trace K (weightSpace H V τ)
    ((if τ θ = μ θ then (τ h - χ h) ^ n else 0) • LinearMap.id)
  · exact congrArg _ (LinearMap.ext fun v => Subtype.ext (hpow v.2))
  · rw [map_smul, LinearMap.trace_id, smul_eq_mul]

end Module

end FurtherTheory.GinzburgKazhdan.Generation
