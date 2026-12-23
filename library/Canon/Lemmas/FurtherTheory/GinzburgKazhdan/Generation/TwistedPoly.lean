/-
The Casimir operator on twisted images of polynomials.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Inequality
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.PolyAction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Twisted

/-!
# Twisted images of polynomials

Let a linear map from the homogeneous polynomials on a parabolic subalgebra, or on the span of the
positive root vectors, to a locally finite module be equivariant for the subalgebra up to a dominant
weight `κ`.  Its image contains a primitive vector, whose weight is `κ` plus a sum of the weights of
the variables, so the eigenvalue of the Casimir operator is at least its value at `κ`.

## Main results

* `exists_pos_of_isTwisted_poly`: for the positive root vectors.
* `exists_nonneg_of_isTwisted_poly`: for a parabolic subalgebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling MvPolynomial

namespace FurtherTheory.GinzburgKazhdan.Generation

/-- A vector with a natural eigenvalue lies in the parabolic subalgebra. -/
theorem mem_parabolic_of_lie_eq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {θ z : L}
    {m : ℕ} (h : ⁅θ, z⁆ = (m : K) • z) : z ∈ parabolic (K := K) θ :=
  Submodule.mem_iSup_of_mem (m : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_nonneg m)
    (End.mem_eigenspace_iff.2 (by rwa [Int.cast_natCast])))

section Monomial

variable {K L J : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J] [DecidableEq J]
  {x : J → L} {ξ : J → Dual K L} (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)

include hξ in
/-- An element with the variables as eigenvectors has the monomials as eigenvectors. -/
theorem polyDerivation_monomial {z : L} {a : J → K} (hz : ∀ j, ⁅z, x j⁆ = a j • x j) (s : J →₀ ℕ)
    (c : K) : polyDerivation x ξ z (monomial s c) = (∑ j, s j * a j) • monomial s c := by
  have hX (j : J) : linearForm ξ (x j) = X j := by simp [linearForm, hξ]
  rw [polyDerivation_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hz, linearForm_smul, hX, smul_mul_assoc, X_mul_pderiv_monomial, mul_comm, mul_smul,
    Nat.cast_smul_eq_nsmul]

end Monomial

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (rootSystem H).Base} {κ : Dual K H} {θ : H} {A : Type*} [AddCommGroup A] [Module K A]
  [LieRingModule L A] [LieModule K L A] {J : Type*} [Fintype J] [DecidableEq J] {x : J → L}
  {ξ : J → Dual K L}

/-- The Casimir operator has an eigenvalue of a weight of the polynomials on a twisted image that
lies in one generalised eigenspace. -/
theorem exists_casimirValue_eq_of_isTwisted (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hθ : ∀ α, b.IsPos α → ∃ m : ℕ, (rootSystem H).root α θ = m) {β : J → Dual K H}
    (hβ : ∀ j (h : H), ⁅(h : L), x j⁆ = β j h • x j) (hA : IsLocallyFinite b θ A) {n : ℕ}
    {φ : Poly K J n →ₗ[K] A} (hφ : IsTwisted θ κ (polyAction x ξ n) φ) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) (h0 : φ ≠ 0) :
    ∃ s : J → ℕ, ∑ j, s j = n ∧ casimirValue b (κ + ∑ j, s j • β j) = c ∧
      ∀ α : H.root, (rootSystem H).root α θ = 0 → b.IsPos α →
        ∃ m : ℕ, (κ + ∑ j, s j • β j) (coroot α.1) = m := by
  have hpar {α : H.root} {m : ℕ} (hm : (rootSystem H).root α θ = m) {z : L}
      (hz : z ∈ rootSpace H (α.1 : H → K)) : z ∈ parabolic (K := K) (θ : L) :=
    mem_parabolic_of_lie_eq (m := m)
      ((lie_eq_smul_of_mem_rootSpace hz θ).trans (congrArg (· • z) hm))
  have hX : ∀ z ∈ positiveVectors b, ∀ a ∈ LinearMap.range φ, ⁅z, a⁆ ∈ LinearMap.range φ := by
    rintro z ⟨α, hα, hz⟩ _ ⟨q, rfl⟩
    obtain ⟨m, hm⟩ := hθ α hα
    rw [hφ z (hpar hm hz), cartanForm_of_mem_rootSpace κ hz, zero_smul, add_zero]
    exact LinearMap.mem_range_self φ _
  have hθ0 (h : H) : (h : L) ∈ parabolic (K := K) (θ : L) := mem_parabolic_of_lie_eq (m := 0) (by
    rw [Nat.cast_zero, zero_smul]
    exact congrArg Subtype.val (LieModule.IsTrivial.trivial θ h))
  have hwt (q : Poly K J n) (s : J →₀ ℕ) {d : K} (hq : q.1 = monomial s d) :
      φ q ∈ weightPart H A (κ + ∑ j, s j • β j) := mem_weightPart.2 fun h ↦ by
    have h1 : polyAction x ξ n (h : L) q = (∑ j, (s j : K) * β j h) • q := Subtype.ext (by
      change polyDerivation x ξ (h : L) q.1 = (∑ j, (s j : K) * β j h) • q.1
      rw [hq, polyDerivation_monomial hξ fun j ↦ hβ j h])
    rw [hφ h (hθ0 h), h1, cartanForm_coe, map_smul, ← add_smul, add_comm]
    simp [LinearMap.sum_apply]
  have hW : LinearMap.range φ ≤ ⨆ μ ∈ {μ | ∃ s : J → ℕ, ∑ j, s j = n ∧ κ + ∑ j, s j • β j = μ},
      LinearMap.range φ ⊓ weightPart H A μ := by
    rintro _ ⟨q, rfl⟩
    have hdeg (s : (q : MvPolynomial J K).support) : s.1.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact q.2 (mem_support_iff.1 s.2)
    have hq : q = ∑ s ∈ (q : MvPolynomial J K).support.attach, (⟨monomial s.1 (coeff s.1 q.1),
        isHomogeneous_monomial _ (hdeg s)⟩ : Poly K J n) := Subtype.ext (by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_attach _ fun s ↦ monomial s (coeff s q.1)]
      exact q.1.as_sum)
    rw [hq, map_sum]
    exact sum_mem fun s _ ↦ Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
      ⟨s.1, (Finsupp.degree_eq_sum s.1).symm.trans (hdeg s), rfl⟩
      ⟨LinearMap.mem_range_self φ _, hwt _ s.1 rfl⟩)
  obtain ⟨_, ⟨s, hs, rfl⟩, h1, h2⟩ := exists_primitive hA hX hW
    (fun h ↦ h0 (LinearMap.range_eq_bot.1 h)) hc
  exact ⟨s, hs, h1, h2⟩

/-- **Polynomials on the positive root vectors.**  The eigenvalue of the Casimir operator on a
twisted image of polynomials of positive degree is greater than the value at the weight. -/
theorem exists_pos_of_isTwisted_poly (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hx : ∀ j, ∃ α : H.root, b.IsPos α ∧ x j ∈ rootSpace H (α.1 : H → K))
    (hκ : IsDominantWeight H b κ) (hA : IsLocallyFinite b (principalElement b) A) {n : ℕ}
    {φ : Poly K J (n + 1) →ₗ[K] A}
    (hφ : IsTwisted (principalElement b) κ (polyAction x ξ (n + 1)) φ) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) (h0 : φ ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ c = casimirValue b κ + q := by
  choose α hα hx using hx
  obtain ⟨s, hs, rfl, -⟩ := exists_casimirValue_eq_of_isTwisted hξ (fun β hβ ↦
    ⟨(b.height β).toNat, by
      rw [root_principalElement, ← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hβ)]⟩)
    (β := fun j ↦ (rootSystem H).root (α j))
    (fun j h ↦ lie_eq_smul_of_mem_rootSpace (hx j) h) hA hφ hc h0
  choose f hf using fun j ↦ exists_root_eq_sum_nat (hα j)
  obtain ⟨q, -, hq, hq0⟩ := exists_casimirValue_add b hκ fun i ↦ ∑ j, s j * f j i
  refine ⟨q, hq0 ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, s j ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero
      (hs.trans_ne n.succ_ne_zero)
    by_contra! h
    refine (rootSystem H).ne_zero (α j) ((hf j).trans (Finset.sum_eq_zero fun i hi ↦ ?_))
    rw [(mul_eq_zero.1 (Finset.sum_eq_zero_iff.1 (h i hi) j (Finset.mem_univ j))).resolve_left hj,
      zero_smul]
  · rw [← hq]
    congr 2
    simp_rw [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hf, Finset.smul_sum]

/-- **Polynomials on a parabolic subalgebra.**  The eigenvalue of the Casimir operator on a twisted
image of polynomials is at least the value at the weight. -/
theorem exists_nonneg_of_isTwisted_poly (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hθ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ∨ (rootSystem H).root i θ = 1)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → κ (coroot i.1) = 0)
    (hx : ∀ j, (∃ h : H, x j = h) ∨
      ∃ α : H.root, (∃ m : ℕ, (rootSystem H).root α θ = m) ∧ x j ∈ rootSpace H (α.1 : H → K))
    (hκ : IsDominantWeight H b κ) (hA : IsLocallyFinite b θ A) {n : ℕ}
    {φ : Poly K J (n + 1) →ₗ[K] A} (hφ : IsTwisted θ κ (polyAction x ξ (n + 1)) φ) {c : K}
    (hc : LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c) (h0 : φ ≠ 0) :
    ∃ q : ℚ, 0 ≤ q ∧ c = casimirValue b κ + q := by
  obtain ⟨g, hg⟩ : ∃ g : H.root → ℕ, ∀ i ∈ b.support, (rootSystem H).root i θ = g i := by
    choose! g hg using fun i hi ↦ (hθ i hi).elim (fun h ↦ ⟨0, by rw [h, Nat.cast_zero]⟩)
      fun h ↦ (⟨1, by rw [h, Nat.cast_one]⟩ : ∃ m : ℕ, (rootSystem H).root i θ = m)
    exact ⟨g, hg⟩
  have hsumg (f : H.root → ℕ) : (∑ i ∈ b.support, f i • (rootSystem H).root i) θ =
      (∑ i ∈ b.support, f i * g i : ℕ) := by
    rw [LinearMap.sum_apply, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [LinearMap.smul_apply, hg i hi, nsmul_eq_mul, Nat.cast_mul]
  have hpos (α : H.root) (hα : b.IsPos α) : ∃ m : ℕ, (rootSystem H).root α θ = m := by
    obtain ⟨f, hf⟩ := exists_root_eq_sum_nat hα
    exact ⟨_, hf ▸ hsumg f⟩
  -- the weights of the variables
  have hβ (j : J) : ∃ f : H.root → ℤ,
      (∀ h : H, ⁅(h : L), x j⁆ = (∑ i ∈ b.support, f i • (rootSystem H).root i) h • x j) ∧
        ∀ i ∈ b.support, (rootSystem H).root i θ = 1 → 0 ≤ f i := by
    obtain ⟨y, hy⟩ | ⟨α, ⟨m, hm⟩, hα⟩ := hx j
    · refine ⟨0, fun h ↦ ?_, fun _ _ _ ↦ le_rfl⟩
      simpa [hy] using congrArg Subtype.val (LieModule.IsTrivial.trivial h y)
    · obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg α
      · refine ⟨fun i ↦ f i, fun h ↦ ?_, fun i _ _ ↦ Int.natCast_nonneg _⟩
        simp only [natCast_zsmul]
        exact hf ▸ lie_eq_smul_of_mem_rootSpace hα h
      · refine ⟨fun i ↦ -f i, fun h ↦ ?_, fun i hi hi1 ↦ ?_⟩
        · simp only [neg_smul, natCast_zsmul, Finset.sum_neg_distrib]
          exact hf ▸ lie_eq_smul_of_mem_rootSpace hα h
        · rw [hf, LinearMap.neg_apply, hsumg, neg_eq_iff_add_eq_zero, ← Nat.cast_add,
            Nat.cast_eq_zero, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff] at hm
          have h1 : g i = 1 := by exact_mod_cast (hg i hi).symm.trans hi1
          have h2 := hm.1 i hi
          rw [h1, mul_one] at h2
          simp [h2]
  choose f hf hf0 using hβ
  obtain ⟨s, -, rfl, hs⟩ := exists_casimirValue_eq_of_isTwisted hξ hpos hf hA hφ hc h0
  have hsum : ∑ j, s j • ∑ i ∈ b.support, f j i • (rootSystem H).root i =
      ∑ i ∈ b.support, (∑ j, s j * f j i) • (rootSystem H).root i := by
    simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum, natCast_zsmul]
    exact Finset.sum_comm
  rw [hsum] at hs ⊢
  have hm := nonneg_of_forall_apply_coroot b (fun i ↦ ∑ j, s j * f j i) fun i hi hi0 ↦ by
    have h0 := (hθ i hi).resolve_right fun h1 ↦ hi0.not_ge
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Int.natCast_nonneg _) (hf0 j i hi h1))
    obtain ⟨m, hm⟩ := hs i h0 (RootPairing.Base.isPos_of_mem_support hi)
    rw [LinearMap.add_apply, hθκ i hi h0, zero_add] at hm
    exact ⟨m, hm⟩
  obtain ⟨q, hq, hκq, -⟩ := exists_casimirValue_add b hκ fun i ↦ (∑ j, s j * f j i).toNat
  refine ⟨q, hq, ?_⟩
  rw [← hκq]
  congr 2
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hm i hi)]

end FurtherTheory.GinzburgKazhdan.Generation
