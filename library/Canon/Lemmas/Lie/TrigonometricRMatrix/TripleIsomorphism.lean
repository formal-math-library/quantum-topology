import Canon.Lemmas.Lie.TrigonometricRMatrix.ExtendedLabels
import Canon.Lemmas.Lie.TrigonometricRMatrix.RootFamilyEquiv

/-!
# The isomorphism of a triple on the extended diagram

A triple on the labels of the extended diagram has exactly one isomorphism with the prescribed
values on root vectors of the labels. It carries the root space of a root of `Δ₁` to that of its
image, so the image is again a root. The tensors formed from it do not depend on the choice of
normalised root vectors.

## Main results

* `LieAlgebra.BelavinDrinfeld.existsUnique_isTripleIsomorphism`: the isomorphism.
* `LieAlgebra.BelavinDrinfeld.IsTripleIsomorphism.map_rootSpace`: its action on root spaces.
* `LieAlgebra.BelavinDrinfeld.IsTripleIsomorphism.exists_maps`: images of source roots.
* `LieAlgebra.BelavinDrinfeld.trigonometricRMatrix_eq_of_isNormalisedRootVectors`: independence
  of the root vectors.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)}
  {E F : Option b.support → g}

section Existence

variable (hθ)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
include hθ hEF

/-- A triple has exactly one isomorphism with the prescribed values. -/
theorem existsUnique_isTripleIsomorphism (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) :
    ∃! ϑ, IsTripleIsomorphism T E F ϑ := by
  obtain ⟨ϑ, h, hu⟩ := existsUnique_lieEquiv_of_form (labelIndex b θ)
    (root_labelIndex (hθ := hθ)) hB hB_symm hB_inv E F hEF T.map
    (linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source)
    (linearIndependent_extendedSimpleRoot hθ T.exists_notMem_target)
    (fun _ _ h ↦ sub_extendedSimpleRoot_notMem_range hθ h) T.form_map
  exact ⟨ϑ, ⟨hB, hB_inv, hEF, h⟩, fun ϑ' h' ↦ hu ϑ' h'.2.2.2⟩

end Existence

/-- A root that is a combination with natural coefficients of a family of roots is one of them or
stays such a combination, and a root, after one of them is taken away. -/
theorem exists_sub_mem_range {κ : Type*} [Fintype κ] [DecidableEq κ] (u : κ → H.root) (β : H.root)
    (c : κ → ℕ) (hc : (rootSystem H).root β = ∑ i, c i • (rootSystem H).root (u i)) :
    ∃ i, c i ≠ 0 ∧ (β = u i ∨ ∃ β' : H.root,
      (rootSystem H).root β' = (rootSystem H).root β - (rootSystem H).root (u i) ∧
      (rootSystem H).root β' = ∑ j, (c - Pi.single i 1 : κ → ℕ) j • (rootSystem H).root (u j) ∧
      ∑ j, (c - Pi.single i 1 : κ → ℕ) j < ∑ j, c j) := by
  obtain ⟨i, hi, hpos⟩ : ∃ i, c i ≠ 0 ∧ 0 < (rootSystem H).pairingIn ℤ (u i) β := by
    by_contra! h
    have h2 := congrArg ((rootSystem H).coroot' β) hc
    rw [RootPairing.root_coroot'_eq_pairing, RootPairing.pairing_same, map_sum] at h2
    have hsum : (∑ i, (c i : ℤ) * (rootSystem H).pairingIn ℤ (u i) β) = 2 := by
      apply Int.cast_injective (α := ℂ)
      push_cast
      rw [h2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_nsmul, RootPairing.root_coroot'_eq_pairing, nsmul_eq_mul]
      exact congrArg ((c i : ℂ) * ·) ((rootSystem H).algebraMap_pairingIn ℤ _ _)
    have hle : ∑ i, (c i : ℤ) * (rootSystem H).pairingIn ℤ (u i) β ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        by_cases hi : c i = 0
        · simp [hi]
        · exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h i hi)
    linarith
  refine ⟨i, hi, or_iff_not_imp_left.mpr fun hne ↦ ?_⟩
  obtain ⟨k, hk⟩ := (rootSystem H).root_sub_root_mem_of_pairingIn_pos hpos (Ne.symm hne)
  refine ⟨(rootSystem H).reflectionPerm k k, ?_, ?_, ?_⟩
  · rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hk, neg_sub]
  · rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hk, neg_sub, hc,
      sub_eq_iff_eq_add]
    rw [← show ∑ j, (Pi.single i 1 : κ → ℕ) j • (rootSystem H).root (u j) =
      (rootSystem H).root (u i) by simp [Pi.single_apply], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul, Pi.sub_apply]
    congr 1
    rcases eq_or_ne j i with rfl | hj
    · simp; omega
    · simp [hj]
  · refine Finset.sum_lt_sum (fun j _ ↦ Nat.sub_le _ _) ⟨i, Finset.mem_univ i, ?_⟩
    simp only [Pi.sub_apply, Pi.single_eq_same]
    omega

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] [H.IsCartanSubalgebra] in
/-- An isomorphism of subalgebras carries a multiple of a bracket to that of the images. -/
theorem exists_map_mem_rootSpace_add [LieRing.IsNilpotent H] {L₁ L₂ : LieSubalgebra ℂ g}
    (ϑ : L₁ ≃ₗ⁅ℂ⁆ L₂) {v w : g} (hv : v ∈ L₁) (hw : w ∈ L₁) {y₁ y₂ : H → ℂ}
    (hv' : (ϑ ⟨v, hv⟩ : g) ∈ rootSpace H y₁) (hw' : (ϑ ⟨w, hw⟩ : g) ∈ rootSpace H y₂) (a k : ℂ)
    {z : g} (hz : k • ⁅v, a • w⁆ = z) :
    ∃ hz' : z ∈ L₁, (ϑ ⟨z, hz'⟩ : g) ∈ rootSpace H (y₁ + y₂) := by
  subst hz
  refine ⟨L₁.smul_mem k (L₁.lie_mem hv (L₁.smul_mem a hw)), ?_⟩
  rw [show (⟨k • ⁅v, a • w⁆, L₁.smul_mem k (L₁.lie_mem hv (L₁.smul_mem a hw))⟩ : L₁) =
    k • ⁅(⟨v, hv⟩ : L₁), a • (⟨w, hw⟩ : L₁)⁆ from rfl, map_smul, LieEquiv.map_lie, map_smul]
  exact Submodule.smul_mem _ k
    (lie_mem_genWeightSpace_of_mem_genWeightSpace hv' (Submodule.smul_mem _ a hw'))

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] in
theorem sum_add_single_smul {κ M : Type*} [Fintype κ] [DecidableEq κ] [AddCommMonoid M]
    (c : κ → ℕ) (γ : κ) (f : κ → M) :
    ∑ δ, (c + Pi.single γ 1 : κ → ℕ) δ • f δ = (∑ δ, c δ • f δ) + f γ := by
  simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]

/-- An isomorphism that is right on root vectors of independent roots is right on the root spaces
of their combinations with natural coefficients. -/
theorem map_rootSpace_of_generators {L₁ L₂ : LieSubalgebra ℂ g} (ϑ : L₁ ≃ₗ⁅ℂ⁆ L₂) {κ : Type*}
    [Fintype κ] (u : κ → H.root) (u' : κ → Dual ℂ H)
    (hli : LinearIndependent ℂ fun i ↦ (rootSystem H).root (u i)) (x : κ → g)
    (hx : ∀ i, x i ∈ rootSpace H (u i).1) (hx0 : ∀ i, x i ≠ 0)
    (hϑ : ∀ i, ∃ h : x i ∈ L₁, (ϑ ⟨x i, h⟩ : g) ∈ rootSpace H (u' i : H → ℂ))
    (β : H.root) (c : κ → ℕ) (hc : (rootSystem H).root β = ∑ i, c i • (rootSystem H).root (u i))
    {z : g} (hz : z ∈ rootSpace H β.1) :
    ∃ hz' : z ∈ L₁, (ϑ ⟨z, hz'⟩ : g) ∈ rootSpace H ((∑ i, c i • u' i : Dual ℂ H) : H → ℂ) := by
  classical
  induction hn : ∑ i, c i using Nat.strong_induction_on generalizing β c z with
  | _ n ih =>
    subst hn
    obtain ⟨i, hi, h⟩ := exists_sub_mem_range u β c hc
    obtain ⟨hxi, hxϑ⟩ := hϑ i
    rcases h with rfl | ⟨β', hβ', hcβ', hlt⟩
    · obtain rfl : c = Pi.single i 1 := by
        have hs := hli.fintypeLinearCombination_injective
          (a₁ := fun j ↦ (c j : ℂ)) (a₂ := fun j ↦ ((Pi.single i 1 : κ → ℕ) j : ℂ)) (by
            simp only [Fintype.linearCombination_apply, Nat.cast_smul_eq_nsmul, ← hc]
            simp [Pi.single_apply])
        exact funext fun j ↦ Nat.cast_injective (congrFun hs j)
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _) (hx i) (hx0 i) hz
      refine ⟨L₁.smul_mem a hxi, ?_⟩
      rw [show (⟨a • x i, L₁.smul_mem a hxi⟩ : L₁) = a • ⟨x i, hxi⟩ from rfl, map_smul,
        SetLike.val_smul]
      refine Submodule.smul_mem _ a ?_
      simpa [Pi.single_apply] using hxϑ
    · have hadd : (β.1 : H → ℂ) = β'.1 + (u i).1 := by
        funext t
        have := LinearMap.congr_fun hβ' t
        simp only [LinearMap.sub_apply] at this
        exact (eq_add_of_sub_eq this.symm)
      obtain ⟨v, hv, w, hw, hvw⟩ :=
        exists_lie_ne_zero_of_add (H.isNonZero_coe_root β') (β := (u i).1) hadd
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _) (hx i) (hx0 i) hw
      obtain ⟨hv', hvϑ⟩ := ih _ hlt β' _ hcβ' hv rfl
      have hmem : ⁅v, a • x i⁆ ∈ rootSpace H β.1 := by
        rw [hadd]
        exact lie_mem_genWeightSpace_of_mem_genWeightSpace hv hw
      obtain ⟨k, hk⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) hmem hvw hz
      obtain ⟨hzS, hzϑ⟩ := exists_map_mem_rootSpace_add ϑ hv' hxi hvϑ hxϑ a k hk
      refine ⟨hzS, ?_⟩
      rw [show c = (c - Pi.single i 1 : κ → ℕ) + Pi.single i 1 by
        funext j; rcases eq_or_ne j i with rfl | hj <;> simp [*]; omega, sum_add_single_smul]
      exact hzϑ

namespace IsTripleIsomorphism

variable (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
  (hϑ : IsTripleIsomorphism T E F ϑ)
include hEF hϑ hθ

/-- The isomorphism carries the root space of a combination of labels to that of the same
combination of their images. -/
theorem map_rootSpace (β : H.root) (c : T.source → ℕ)
    (hc : (rootSystem H).root β = ∑ γ, c γ • extendedSimpleRoot b θ hθ γ) {z : g}
    (hz : z ∈ rootSpace H β.1) :
    ∃ hz' : z ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source, (ϑ ⟨z, hz'⟩ : g) ∈
      rootSpace H ((∑ γ, c γ • extendedSimpleRoot b θ hθ (T.map γ) : Dual ℂ H) : H → ℂ) := by
  refine map_rootSpace_of_generators ϑ (fun γ : T.source ↦ labelIndex b θ γ) _ ?_ (fun γ ↦ E γ)
    (fun γ ↦ mem_rootSpace_idx (labelIndex b θ) root_labelIndex (hEF γ).1)
    (fun γ e ↦ by simpa [e] using (hEF γ).2.2) (fun γ ↦ ?_) β c ?_ hz
  · simpa only [root_labelIndex (hθ := hθ)] using
      linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source
  · obtain ⟨⟨hE, hϑE⟩, -⟩ := hϑ.2.2.2 γ
    exact ⟨hE, by rw [hϑE]; exact (hEF (T.map γ)).1⟩
  · simpa only [root_labelIndex (hθ := hθ)] using hc

/-- A root of `Δ₁` is mapped to a root. -/
theorem exists_maps {x : Dual ℂ H}
    (hx : IsSourceRoot hθ T.source x) : ∃ β : H.root, T.Maps x ((rootSystem H).root β) := by
  classical
  obtain ⟨⟨β, rfl⟩, c, hc⟩ := hx
  obtain ⟨z, hz, hz0⟩ := β.1.exists_ne_zero
  obtain ⟨hz', hy⟩ := map_rootSpace hEF hϑ β c hc hz
  set y : Dual ℂ H := ∑ γ, c γ • extendedSimpleRoot b θ hθ (T.map γ) with hydef
  have hne : (ϑ ⟨z, hz'⟩ : g) ≠ 0 := fun e ↦ hz0 (congrArg Subtype.val
    (ϑ.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext e)))
  let χ : Weight ℂ H g := ⟨(y : H → ℂ), fun hb ↦ hne (by
    rwa [rootSpace, hb, LieSubmodule.mem_bot] at hy)⟩
  have hy0 : y ≠ 0 := by
    intro h
    have hli : LinearIndependent ℂ fun γ : T.source ↦ extendedSimpleRoot b θ hθ (T.map γ) :=
      (linearIndependent_extendedSimpleRoot hθ T.exists_notMem_target).comp _ T.map.injective
    have h0 := Fintype.linearIndependent_iff.mp hli (fun γ ↦ (c γ : ℂ))
      (by simpa only [Nat.cast_smul_eq_nsmul] using h)
    refine (rootSystem H).ne_zero β (hc.trans (Finset.sum_eq_zero fun γ _ ↦ ?_))
    rw [Nat.cast_eq_zero.mp (h0 γ), zero_smul]
  have hχ : χ.IsNonZero := fun e ↦ hy0 (DFunLike.coe_injective e)
  refine ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, fun γ ↦ (c γ : ℤ), ?_, ?_⟩
  · rw [hc]; simp
  · refine DFunLike.coe_injective ?_
    simp only [natCast_zsmul]
    rfl

end IsTripleIsomorphism

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] [H.IsCartanSubalgebra] in
theorem iterateOn_zero {L₁ L₂ : LieSubalgebra ℂ g} (ϑ : L₁ ≃ₗ⁅ℂ⁆ L₂) (k : ℕ) :
    iterateOn ϑ k 0 = 0 := by
  refine Function.iterate_fixed ?_ k
  rw [dif_pos (zero_mem L₁), show (⟨0, zero_mem L₁⟩ : L₁) = 0 from rfl, map_zero,
    ZeroMemClass.coe_zero]

omit [FiniteDimensional ℂ g] [IsSimple ℂ g] [H.IsCartanSubalgebra] in
theorem iterateOn_smul {L₁ L₂ : LieSubalgebra ℂ g} (ϑ : L₁ ≃ₗ⁅ℂ⁆ L₂) (k : ℕ) (a : ℂ) (x : g) :
    iterateOn ϑ k (a • x) = a • iterateOn ϑ k x := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_smul, zero_smul, iterateOn_zero]
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [iterateOn, Function.iterate_succ_apply] at ih ⊢
    by_cases hx : x ∈ L₁
    · rw [dif_pos hx, dif_pos (L₁.smul_mem a hx), ← ih]
      congr 1
      exact congrArg Subtype.val (map_smul ϑ a ⟨x, hx⟩)
    · have hax : a • x ∉ L₁ := fun h ↦ hx (by
        simpa [smul_smul, inv_mul_cancel₀ ha] using L₁.smul_mem a⁻¹ h)
      rw [dif_neg hx, dif_neg hax, ← ih, smul_zero]

/-- The tensor of a triple is the same for all normalised root vectors. -/
theorem trigonometricRMatrix_eq_of_isNormalisedRootVectors
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) {e e' : Dual ℂ H → g}
    (he : IsNormalisedRootVectors B H e) (he' : IsNormalisedRootVectors B H e')
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H) :
    trigonometricRMatrix T e ϑ r₀ = trigonometricRMatrix T e' ϑ r₀ := by
  classical
  have hkey : ∀ β : H.root, ∃ a a' : ℂ, a * a' = 1 ∧
      e' ((rootSystem H).root β) = a • e ((rootSystem H).root β) ∧
      e' (-(rootSystem H).root β) = a' • e (-(rootSystem H).root β) := by
    intro β
    have hneg : -(rootSystem H).root β =
        (rootSystem H).root ((rootSystem H).reflectionPerm β β) := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    obtain ⟨h1, h2⟩ := he β
    obtain ⟨h1', h2'⟩ := he' β
    obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) h1
      (fun h ↦ by rw [h, map_zero, LinearMap.zero_apply] at h2; exact zero_ne_one h2) h1'
    rw [hneg] at h2 h2' ⊢
    obtain ⟨a', ha'⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
      (he ((rootSystem H).reflectionPerm β β)).1 (fun h ↦ by
        rw [h, map_zero] at h2; exact zero_ne_one h2)
      (he' ((rootSystem H).reflectionPerm β β)).1
    refine ⟨a, a', ?_, ha.symm, ha'.symm⟩
    rw [← ha, ← ha'] at h2'
    simp only [map_smul, LinearMap.smul_apply, h2, smul_eq_mul] at h2'
    simpa [mul_comm] using h2'
  have hcas : ∀ (h : ℕ) (j : ZMod h), coxeterCasimir B b e h j = coxeterCasimir B b e' h j := by
    intro h j
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun β _ ↦ ?_)
    obtain ⟨a, a', haa, ha, ha'⟩ := hkey β
    rw [ha, ha', TensorProduct.smul_tmul_smul, haa, one_smul]
  funext u
  simp only [trigonometricRMatrix, hcas]
  congr 1
  refine finsum_mem_congr rfl fun p hp ↦ ?_
  obtain ⟨-, ⟨β, hβ⟩, -⟩ := hp
  obtain ⟨a, a', haa, ha, ha'⟩ := hkey β
  rw [hβ, ha, ha', iterateOn_smul, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
    mul_comm a' a, haa, one_smul, one_smul]

end LieAlgebra.BelavinDrinfeld

end
