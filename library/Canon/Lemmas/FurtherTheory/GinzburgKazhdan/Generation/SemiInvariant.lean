/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Twisted
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Inequality

/-!
# Lifting semi-invariant vectors

A vector of a locally finite module on which the parabolic subalgebra of `θ` acts by the dominant
weight `κ` lifts along every surjective map of locally finite modules to such a vector.

## Main results

* `gradedPart_weight_induction`: a graded part is spanned by weight vectors.
* `lie_eq_cartanForm_smul`: primitive vectors are semi-invariant.
* `exists_semiinvariant_lift`: the lift.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {θ : H} {κ : Dual K H}

/-- A graded part is spanned by the weight vectors in it. -/
theorem gradedPart_weight_induction {S : Set ℤ} {p : L → Prop}
    (h : ∀ χ : LieModule.Weight K H L, (∃ n ∈ S, χ θ = (n : ℤ)) →
      ∀ y ∈ rootSpace H (χ : H → K), p y) (h0 : p 0)
    (hadd : ∀ y z, p y → p z → p (y + z)) {y : L} (hy : y ∈ gradedPart (K := K) (θ : L) S) :
    p y := by
  have hE : ∀ (χ : LieModule.Weight K H L), ∀ y ∈ rootSpace H (χ : H → K),
      y ∈ (ad K L (θ : L)).eigenspace (χ θ) := fun χ y hy =>
    Module.End.mem_eigenspace_iff.2 (lie_eq_smul_of_mem_rootSpace hy θ)
  have key : ∀ c : K, (ad K L (θ : L)).eigenspace c ≤
      ⨆ (χ : LieModule.Weight K H L) (_ : χ θ = c), (rootSpace H (χ : H → K)).toSubmodule := by
    intro c x hx
    have htop : (⨆ (χ : LieModule.Weight K H L) (_ : χ θ = c),
        (rootSpace H (χ : H → K)).toSubmodule) ⊔
        (⨆ (χ : LieModule.Weight K H L) (_ : χ θ ≠ c),
          (rootSpace H (χ : H → K)).toSubmodule) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine weight_induction (H := H) (p := fun y => y ∈ _) (fun χ y hy => ?_) (zero_mem _)
        (fun y z => add_mem) y
      by_cases hc : χ θ = c
      · exact Submodule.mem_sup_left
          (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hc hy))
      · exact Submodule.mem_sup_right
          (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hc hy))
    obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := x))
    have hrE : r ∈ (ad K L (θ : L)).eigenspace c := by
      refine (iSup₂_le fun χ hχ y hy => ?_ : (⨆ (χ : LieModule.Weight K H L) (_ : χ θ = c),
        (rootSpace H (χ : H → K)).toSubmodule) ≤ _) hr
      exact hχ ▸ hE χ y hy
    have hsE : s ∈ ⨆ (d : K) (_ : d ≠ c), (ad K L (θ : L)).eigenspace d := by
      refine (iSup₂_le fun χ hχ y hy => ?_ : (⨆ (χ : LieModule.Weight K H L) (_ : χ θ ≠ c),
        (rootSpace H (χ : H → K)).toSubmodule) ≤ _) hs
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hχ (hE χ y hy))
    have hs0 : s = 0 := by
      have h1 : s ∈ (ad K L (θ : L)).eigenspace c := by
        have := sub_mem hx hrE
        rwa [add_sub_cancel_left] at this
      exact ((Module.End.eigenspaces_iSupIndep (ad K L (θ : L))) c).le_bot ⟨h1, hsE⟩
    rw [hs0, add_zero]
    exact hr
  refine Submodule.iSup_induction _ (motive := p) hy (fun n y hy => ?_) h0 hadd
  by_cases hn : n ∈ S
  swap
  · rw [iSup_neg hn, Submodule.mem_bot] at hy
    rwa [hy]
  rw [iSup_pos hn] at hy
  refine Submodule.iSup_induction _ (motive := p) (key _ hy) (fun χ y hy => ?_) h0 hadd
  by_cases hχ : χ θ = ((n : ℤ) : K)
  swap
  · rw [iSup_neg hχ, Submodule.mem_bot] at hy
    rwa [hy]
  rw [iSup_pos hχ] at hy
  exact h χ ⟨n, hn, hχ⟩ y hy

variable {A A' : Type*} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
  [AddCommGroup A'] [Module K A'] [LieRingModule L A'] [LieModule K L A']

/-- The part of a generalised eigenspace of the Casimir operator with weights in a set. -/
def casimirWeightPart (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (A : Type*) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A] (c : K)
    (W : Set (Dual K H)) : Submodule K A :=
  ⨆ μ ∈ W, (casimirEnd H A).maxGenEigenspace c ⊓ weightPart H A μ

/-- In a generalised eigenspace of the Casimir operator a vector whose weight lies in a set stable
under the addition of positive roots gives a primitive vector with weight in the set. -/
theorem exists_primitive_of_mem (hA : IsLocallyFinite b θ A) {W : Set (Dual K H)}
    (hW : ∀ μ ∈ W, ∀ α : H.root, b.IsPos α → μ + (rootSystem H).root α ∈ W) {c : K} {a : A}
    (ha0 : a ≠ 0) (hc : a ∈ (casimirEnd H A).maxGenEigenspace c) {μ : Dual K H} (hμ : μ ∈ W)
    (ha : a ∈ weightPart H A μ) :
    ∃ μ ∈ W, casimirValue b μ = c ∧
      ∀ α : H.root, (rootSystem H).root α θ = 0 → b.IsPos α → ∃ n : ℕ, μ (coroot α.1) = n := by
  have hle : ∀ μ ∈ W, (casimirEnd H A).maxGenEigenspace c ⊓ weightPart H A μ ≤
      casimirWeightPart H A c W := fun μ hμ => le_iSup₂_of_le μ hμ le_rfl
  refine exists_primitive hA (X := casimirWeightPart H A c W) ?_ ?_ ?_ ?_
  · rintro x ⟨α, hα, hx⟩ a ha
    have hmap : casimirWeightPart H A c W ≤
        (casimirWeightPart H A c W).comap (toEnd K L A x) := by
      refine iSup₂_le fun μ hμ a ha => hle _ (hW μ hμ α hα)
        ⟨lie_mem_maxGenEigenspace x ha.1, mem_weightPart.2 fun h => ?_⟩
      rw [add_comm]
      exact exists_weight_lie hx (mem_weightPart.1 ha.2) h
    exact hmap ha
  · exact iSup₂_le fun μ hμ => le_iSup₂_of_le μ hμ (le_inf (hle μ hμ) inf_le_right)
  · exact fun h => ha0 ((Submodule.mem_bot K).1 (h ▸ hle μ hμ ⟨hc, ha⟩))
  · exact iSup₂_le fun μ _ => inf_le_left

/-- In the generalised eigenspace of the Casimir operator for a dominant weight the vectors of
that weight are primitive. -/
theorem lie_eq_zero_of_mem_maxGenEigenspace (hκ : IsDominantWeight H b κ)
    (hA : IsLocallyFinite b θ A) {a : A} (ha : a ∈ weightPart H A κ)
    (hc : a ∈ (casimirEnd H A).maxGenEigenspace (casimirValue b κ)) {α : H.root} (hα : b.IsPos α)
    {x : L} (hx : x ∈ rootSpace H (α.1 : H → K)) : ⁅x, a⁆ = 0 := by
  by_contra hne
  let W : Set (Dual K H) := {μ | ∃ n : H.root → ℕ, (∃ i ∈ b.support, n i ≠ 0) ∧
    μ = κ + ∑ i ∈ b.support, n i • (rootSystem H).root i}
  have hadd : ∀ (α : H.root), b.IsPos α → ∀ n : H.root → ℕ,
      κ + ∑ i ∈ b.support, n i • (rootSystem H).root i + (rootSystem H).root α ∈ W := by
    intro α hα n
    obtain ⟨m, hm⟩ := exists_root_eq_sum_nat hα
    refine ⟨n + m, ?_, ?_⟩
    · by_contra! h0
      have : (rootSystem H).root α = 0 := by
        rw [hm]
        exact Finset.sum_eq_zero fun i hi => by
          have := h0 i hi
          rw [Pi.add_apply] at this
          rw [show m i = 0 by omega, zero_smul]
      exact (rootSystem H).ne_zero α this
    · rw [hm, add_assoc, ← Finset.sum_add_distrib]
      simp only [Pi.add_apply, add_smul]
  obtain ⟨μ, ⟨n, hn, rfl⟩, hμ, -⟩ := exists_primitive_of_mem hA (W := W)
    (by rintro _ ⟨n, -, rfl⟩ α hα; exact hadd α hα n) hne
    (lie_mem_maxGenEigenspace x hc)
    (μ := κ + (rootSystem H).root α) (by simpa using hadd α hα 0)
    (mem_weightPart.2 fun h => by
      rw [add_comm]
      exact exists_weight_lie hx (mem_weightPart.1 ha) h)
  obtain ⟨q, -, hq, hq0⟩ := exists_casimirValue_add b hκ n
  rw [hμ] at hq
  have : (q : K) = 0 := by linear_combination -hq
  exact (hq0 hn).ne' (by exact_mod_cast this)

theorem mem_parabolic_of_mem_rootSpace {χ : LieModule.Weight K H L} (hχ : ∃ n : ℕ, χ θ = n) {y : L}
    (hy : y ∈ rootSpace H (χ : H → K)) : y ∈ parabolic (K := K) (θ : L) := by
  obtain ⟨n, hn⟩ := hχ
  refine Submodule.mem_iSup_of_mem (n : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_nonneg n) ?_)
  rw [Module.End.mem_eigenspace_iff, Int.cast_natCast, ← hn]
  exact lie_eq_smul_of_mem_rootSpace hy θ

/-- A weight that vanishes at the simple coroots whose roots vanish at `θ` is orthogonal to every
root that vanishes there. -/
theorem apply_cartanEquivDual_symm_eq_zero
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → κ (coroot i.1) = 0)
    {α : H.root} (hα : b.IsPos α) (h0 : (rootSystem H).root α θ = 0) :
    κ ((cartanEquivDual H).symm ((rootSystem H).root α)) = 0 := by
  obtain ⟨n, hn⟩ := exists_root_eq_sum_nat hα
  choose! m hm using hθ
  have hsum : ∑ i ∈ b.support, n i * m i = 0 := by
    have h : ((∑ i ∈ b.support, n i * m i : ℕ) : K) = 0 := by
      rw [← h0, hn, LinearMap.sum_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i hi => by
        rw [LinearMap.smul_apply, hm i hi, nsmul_eq_mul, Nat.cast_mul]
    exact_mod_cast h
  rw [hn, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_nsmul, map_nsmul]
  rcases Nat.mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 hsum i hi) with h | h
  · rw [h, zero_smul]
  · have hnz : i.1.IsNonZero := (Finset.mem_filter.1 i.2).2
    have h1 := hθκ i hi (by rw [hm i hi, h, Nat.cast_zero])
    rw [coroot, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left (by norm_num)
    rw [show κ ((cartanEquivDual H).symm ((rootSystem H).root i)) = 0 from
      (mul_eq_zero.1 h2).resolve_left (inv_ne_zero (root_apply_cartanEquivDual_symm_ne_zero hnz)),
      smul_zero]

/-- A primitive vector of weight orthogonal to a positive root is killed by the root vectors of the
opposite root. -/
theorem lie_eq_zero_of_root_apply_eq_zero (hA : IsLocallyFinite b θ A) {a : A}
    (ha : a ∈ weightPart H A κ) {α : H.root}
    (hprim : ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, a⁆ = 0) (h0 : (rootSystem H).root α θ = 0)
    (hκ : κ ((cartanEquivDual H).symm ((rootSystem H).root α)) = 0) {f : L}
    (hf : f ∈ rootSpace H (((rootSystem H).reflectionPerm α α).1 : H → K)) : ⁅f, a⁆ = 0 := by
  by_contra hne
  obtain ⟨e, f', t, he, hf'⟩ := exists_sl2_of_root α
  have hneg : (rootSystem H).root ((rootSystem H).reflectionPerm α α) θ = 0 := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, LinearMap.neg_apply,
      h0, neg_zero]
  obtain ⟨k, hk⟩ := exists_mem_killedBy_of_isLocallyFinite hA
    (Set.mem_insert_of_mem _ ⟨_, hneg, f', hf', rfl⟩) ⁅f, a⁆
  have hnz : α.1.IsNonZero := (Finset.mem_filter.1 α.2).2
  have hcor : κ (coroot α.1) = 0 := by
    rw [coroot, map_nsmul, map_smul]
    rw [show κ ((cartanEquivDual H).symm α.1.toLinear) = 0 from hκ, smul_zero, smul_zero]
  have hwt : ⁅((coroot α.1 : H) : L), ⁅f, a⁆⁆ = (-2 : K) • ⁅f, a⁆ := by
    have h := congrFun (coe_reflectionPerm_self α) (coroot α.1)
    rw [Pi.neg_apply, LieAlgebra.IsKilling.root_apply_coroot hnz] at h
    rw [exists_weight_lie hf (mem_weightPart.1 ha), LinearMap.add_apply, hcor, add_zero,
      LieModule.Weight.toLinear_apply, h]
  have hef : ⁅e, ⁅f, a⁆⁆ = 0 := by
    rw [coe_reflectionPerm_self] at hf
    rw [leibniz_lie, hprim e he, lie_zero, add_zero,
      lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf, smul_lie,
      mem_weightPart.1 ha]
    rw [show κ ((cartanEquivDual H).symm α.1.toLinear) = 0 from hκ, zero_smul, smul_zero]
  obtain ⟨n, hn⟩ := exists_nat_of_killedBy t hne hwt hef hk
  have : ((n + 2 : ℕ) : K) = 0 := by push_cast; rw [← hn]; ring
  have := Nat.cast_eq_zero.1 this
  omega

/-- A primitive vector of weight `κ` is semi-invariant under the parabolic subalgebra of `θ` if `κ`
vanishes at the simple coroots whose roots vanish at `θ`. -/
theorem lie_eq_cartanForm_smul (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → κ (coroot i.1) = 0)
    (hA : IsLocallyFinite b θ A) {a : A} (hw : a ∈ weightPart H A κ)
    (hprim : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, a⁆ = 0) {z : L}
    (hz : z ∈ parabolic (K := K) (θ : L)) : ⁅z, a⁆ = cartanForm κ z • a := by
  refine gradedPart_weight_induction (θ := θ) (p := fun z => ⁅z, a⁆ = cartanForm κ z • a) ?_
    (by rw [zero_lie, map_zero, zero_smul])
    (fun y z hy hz => by rw [add_lie, map_add, add_smul, hy, hz]) hz
  rintro χ ⟨n, hn, hχn⟩ y hy
  by_cases hχ : χ.IsZero
  · obtain ⟨y, rfl⟩ : ∃ y' : H, (y' : L) = y := by
      have h0 : y ∈ rootSpace H (0 : H → K) := by rwa [hχ.eq] at hy
      rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq] at h0
      exact ⟨⟨y, h0⟩, rfl⟩
    rw [cartanForm_coe, mem_weightPart.1 hw]
  let α : H.root := ⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ⟩⟩
  have hy' : y ∈ rootSpace H (α.1 : H → K) := hy
  rw [cartanForm_of_mem_rootSpace κ hy', zero_smul]
  let := (rootSystem H).indexNeg
  rcases RootPairing.Base.IsPos.or_neg b α with hα | hα
  · exact hprim α hα y hy'
  change b.IsPos ((rootSystem H).reflectionPerm α α) at hα
  obtain ⟨m, hm⟩ := exists_nat_root_apply hθ hα
  have hneg : (rootSystem H).root ((rootSystem H).reflectionPerm α α) θ = -(n : K) := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, LinearMap.neg_apply]
    exact congrArg Neg.neg hχn
  have hm0 : (m : ℤ) = -n := by
    have : ((m : ℤ) : K) = ((-n : ℤ) : K) := by push_cast; rw [← hm, hneg]
    exact_mod_cast this
  have hn' : (0 : ℤ) ≤ n := hn
  have hθ0 : (rootSystem H).root ((rootSystem H).reflectionPerm α α) θ = 0 := by
    rw [hm, show m = 0 by omega, Nat.cast_zero]
  refine lie_eq_zero_of_root_apply_eq_zero hA hw (hprim _ hα) hθ0
    (apply_cartanEquivDual_symm_eq_zero hθ hθκ hα hθ0) ?_
  have hrefl : (rootSystem H).reflectionPerm ((rootSystem H).reflectionPerm α α)
      ((rootSystem H).reflectionPerm α α) = α := by
    refine Subtype.ext (DFunLike.coe_injective ?_)
    rw [coe_reflectionPerm_self, coe_reflectionPerm_self, neg_neg]
  rwa [hrefl]

/-- **Semi-invariant vectors lift.** -/
theorem exists_semiinvariant_lift [IsAlgClosed K] (hκ : IsDominantWeight H b κ)
    (hθ : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → κ (coroot i.1) = 0)
    (hA : IsLocallyFinite b θ A) {π : A →ₗ[K] A'} (hπ : ∀ (y : L) a, π ⁅y, a⁆ = ⁅y, π a⁆)
    (hs : Function.Surjective π) {a' : A'}
    (ha' : ∀ z ∈ parabolic (K := K) (θ : L), ⁅z, a'⁆ = cartanForm κ z • a') :
    ∃ a, π a = a' ∧ ∀ z ∈ parabolic (K := K) (θ : L), ⁅z, a⁆ = cartanForm κ z • a := by
  have hA' := hA.of_surjective hπ hs
  -- `a'` is primitive of weight `κ`
  have hw' : a' ∈ weightPart H A' κ := mem_weightPart.2 fun h => by
    rw [ha' _ (coe_mem_parabolic h), cartanForm_coe]
  have hc' : a' ∈ (casimirEnd H A').maxGenEigenspace (casimirValue b κ) := by
    refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2
      (casimirEnd_of_primitive b (mem_weightPart.1 hw') fun α hα x hx => ?_))
    rw [ha' x (mem_parabolic_of_mem_rootSpace (exists_nat_root_apply hθ hα) hx),
      cartanForm_of_mem_rootSpace κ hx, zero_smul]
  -- a lift of weight `κ` in the generalised eigenspace
  obtain ⟨a₀, ha₀⟩ := hs a'
  set a₁ := component (iSupIndep_weightPart H A) (iSup_weightPart hA) κ a₀
  have hπ₁ : π a₁ = a' := by
    rw [map_component _ _ (iSupIndep_weightPart H A') (iSup_weightPart hA')
      (fun μ a ha => mem_weightPart.2 fun h => by rw [← hπ, mem_weightPart.1 ha, map_smul]), ha₀,
      component_of_mem _ _ hw']
  have hw₁ : a₁ ∈ weightPart H A κ := component_mem _ _ _ _
  set a := casimirComponent hA (casimirValue b κ) a₁
  have hπa : π a = a' := by
    rw [map_casimirComponent hA hA' hπ, hπ₁, casimirComponent_of_mem hA' hc']
  have hc : a ∈ (casimirEnd H A).maxGenEigenspace (casimirValue b κ) := casimirComponent_mem _ _ _
  have hw : a ∈ weightPart H A κ := mem_weightPart.2 fun h => by
    rw [lie_casimirComponent, mem_weightPart.1 hw₁, map_smul]
  have hprim : ∀ α : H.root, b.IsPos α → ∀ x ∈ rootSpace H (α.1 : H → K), ⁅x, a⁆ = 0 :=
    fun α hα x hx => lie_eq_zero_of_mem_maxGenEigenspace hκ hA hw hc hα hx
  exact ⟨a, hπa, fun z => lie_eq_cartanForm_smul hθ hθκ hA hw hprim⟩

end FurtherTheory.GinzburgKazhdan.Generation
