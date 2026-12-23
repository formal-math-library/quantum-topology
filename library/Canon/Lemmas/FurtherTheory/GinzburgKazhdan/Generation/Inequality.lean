import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Parabolic
import Canon.Lemmas.Lie.WeylVectorShift

/-!
# Inequalities for the values of the Casimir element

The Killing form makes the rational combinations of the roots of a semisimple Lie algebra a
Euclidean space.  The value `(μ, μ + 2ρ)` of the Casimir element at a dominant weight grows when
positive roots are added, and does not grow when distinct positive roots are subtracted.

## Main definitions

* `dualForm`: the form on the dual of the Cartan subalgebra.

## Main results

* `exists_casimirValue_add`, `exists_casimirValue_sub`: the inequalities.
* `nonneg_of_forall_apply_coroot`: a combination of simple roots that is dominant at the simple
  roots with negative coefficients has no negative coefficients.
-/

noncomputable section

open LieModule Module LieAlgebra LieAlgebra.IsKilling

namespace FurtherTheory.GinzburgKazhdan.Generation

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section Form

/-- The form on the dual of the Cartan subalgebra given by the Killing form. -/
def dualForm : LinearMap.BilinForm K (Dual K H) :=
  LinearMap.id.compl₂ (cartanEquivDual H).symm.toLinearMap

omit [CharZero K] [IsTriangularizable K H L] in
/-- The form in terms of the element that represents a linear form. -/
theorem dualForm_apply (μ ν : Dual K H) : dualForm μ ν = μ ((cartanEquivDual H).symm ν) :=
  rfl

/-- The form is the sum of the products of the values at the roots. -/
theorem dualForm_eq_sum (μ ν : Dual K H) : dualForm μ ν =
    ∑ α : H.root, dualForm ((rootSystem H).root α) μ * dualForm ((rootSystem H).root α) ν := by
  have h1 : dualForm μ ν = ((killingForm K L).restrict H.toSubmodule)
      ((cartanEquivDual H).symm μ) ((cartanEquivDual H).symm ν) := by
    conv_lhs => rw [dualForm_apply, ← (cartanEquivDual H).apply_symm_apply μ]
    rw [cartanEquivDual_apply_apply]
    rfl
  rw [h1, show (killingForm K L).restrict H.toSubmodule = _ from restrict_killingForm_eq_sum,
    ← Finset.sum_coe_sort, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ rfl

/-- The form is symmetric. -/
theorem dualForm_comm (μ ν : Dual K H) : dualForm μ ν = dualForm ν μ := by
  rw [dualForm_eq_sum, dualForm_eq_sum ν]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The value of a root at a coroot is an integer. -/
theorem root_apply_coroot (α β : H.root) :
    (rootSystem H).root α (coroot β.1) = ((rootSystem H).pairingIn ℤ α β : K) := by
  rw [← eq_intCast (algebraMap ℤ K), RootPairing.algebraMap_pairingIn]
  rfl

/-- The products with a root are positive multiples of the values at the coroot. -/
theorem exists_forall_dualForm_root (α : H.root) :
    ∃ c : ℚ, 0 < c ∧ ∀ μ, dualForm μ ((rootSystem H).root α) = c * μ (coroot α.1) := by
  set a := dualForm ((rootSystem H).root α) ((rootSystem H).root α)
  have ha : a ≠ 0 := root_apply_cartanEquivDual_symm_ne_zero (Finset.mem_filter.1 α.2).2
  have hcor : coroot α.1 = (2 * a⁻¹) • (cartanEquivDual H).symm ((rootSystem H).root α) := by
    rw [mul_smul, two_smul, ← two_nsmul]
    rfl
  have h1 : ∀ μ, dualForm μ ((rootSystem H).root α) = a / 2 * μ (coroot α.1) := fun μ ↦ by
    rw [hcor, map_smul, smul_eq_mul, dualForm_apply]
    field_simp
  let n : ℕ := ∑ β : H.root, ((rootSystem H).pairingIn ℤ β α).natAbs ^ 2
  have hn : 0 < n := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨α, Finset.mem_univ _, by rw [RootPairing.pairingIn_same]; norm_num⟩
  have h2 : a = a ^ 2 / 4 * n := by
    have h3 := dualForm_eq_sum ((rootSystem H).root α) ((rootSystem H).root α)
    refine h3.trans ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [h1, root_apply_coroot, Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq,
      Int.cast_pow]
    ring
  refine ⟨2 / n, by positivity, fun μ ↦ ?_⟩
  rw [h1]
  congr 1
  have h4 : a * n = 4 := mul_left_cancel₀ ha (by linear_combination (-4 : K) * h2)
  have hn' : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  push_cast
  field_simp
  linear_combination h4

/-- The form is positive definite on the root lattice. -/
theorem exists_dualForm_self (m : H.root → ℤ) (s : Finset H.root) :
    ∃ q : ℚ, 0 ≤ q ∧ dualForm (∑ i ∈ s, m i • (rootSystem H).root i)
      (∑ i ∈ s, m i • (rootSystem H).root i) = (q : K) ∧
        (q = 0 → ∑ i ∈ s, m i • (rootSystem H).root i = 0) := by
  set ν := ∑ i ∈ s, m i • (rootSystem H).root i with hν
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  let g : H.root → ℚ := fun γ ↦ ∑ i ∈ s, m i * (c i * (rootSystem H).pairingIn ℤ γ i)
  have hg : ∀ γ, dualForm ((rootSystem H).root γ) ν = g γ := fun γ ↦ by
    rw [hν, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hcμ, root_apply_coroot]
    push_cast
    rw [zsmul_eq_mul]
  refine ⟨∑ γ, g γ ^ 2, Finset.sum_nonneg fun γ _ ↦ sq_nonneg _, ?_, fun h ↦ ?_⟩
  · rw [dualForm_eq_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hg, Rat.cast_pow, sq]
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun γ _ ↦ sq_nonneg _] at h
    refine (cartanEquivDual H).symm.map_eq_zero_iff.1
      ((forall_dual_apply_eq_zero_iff K _).1 fun μ ↦ ?_)
    rw [← dualForm_apply, dualForm_eq_sum]
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    rw [hg, pow_eq_zero_iff two_ne_zero |>.1 (h γ (Finset.mem_univ _)), Rat.cast_zero, mul_zero]

end Form

variable (b : (rootSystem H).Base)

/-- The value of the Casimir element in terms of the form and of the half-sum of the positive
roots. -/
theorem casimirValue_eq (μ : Dual K H) :
    casimirValue b μ = dualForm μ μ + 2 * dualForm μ (halfSumPos H b) := by
  rw [halfSumPos, map_smul, smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero, map_sum]
  rfl

/-- The value of the half-sum of the positive roots at a simple coroot. -/
theorem halfSumPos_apply_coroot {i : H.root} (hi : i ∈ b.support) :
    halfSumPos H b (coroot i.1) = 1 := by
  have h : (rootSystem H).reflection i (halfSumPos H b) =
    halfSumPos H b - (rootSystem H).root i := ofIdx_smul_halfSumPos H b hi
  rw [RootPairing.reflection_apply, sub_right_inj] at h
  exact (smul_left_injective K ((rootSystem H).ne_zero i)) (h.trans (one_smul K _).symm)

/-- The value of the Casimir element after a translation. -/
theorem casimirValue_add (μ ν : Dual K H) : casimirValue b (μ + ν) =
    casimirValue b μ + (2 * dualForm μ ν + dualForm ν ν + 2 * dualForm (halfSumPos H b) ν) := by
  rw [casimirValue_eq, casimirValue_eq, dualForm_comm (halfSumPos H b)]
  simp only [map_add, LinearMap.add_apply]
  rw [dualForm_comm ν μ]
  ring

variable {κ : Dual K H}

/-- The value of the Casimir element at a dominant weight grows when simple roots are added. -/
theorem exists_casimirValue_add (hκ : IsDominantWeight H b κ) (n : H.root → ℕ) :
    ∃ q : ℚ, 0 ≤ q ∧ casimirValue b (κ + ∑ i ∈ b.support, n i • (rootSystem H).root i) =
      casimirValue b κ + q ∧ ((∃ i ∈ b.support, n i ≠ 0) → 0 < q) := by
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  choose! k hk using hκ
  obtain ⟨q, hq, hβ, -⟩ := exists_dualForm_self (fun i ↦ (n i : ℤ)) b.support
  simp only [natCast_zsmul] at hβ
  have hρ : dualForm (halfSumPos H b) (∑ i ∈ b.support, n i • (rootSystem H).root i) =
      (∑ i ∈ b.support, n i * c i : ℚ) := by
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_nsmul, hcμ, halfSumPos_apply_coroot b hi]
    push_cast
    rw [nsmul_eq_mul, mul_one]
  have hκβ : dualForm κ (∑ i ∈ b.support, n i • (rootSystem H).root i) =
      (∑ i ∈ b.support, n i * (c i * k i) : ℚ) := by
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_nsmul, hcμ, hk i (RootPairing.Base.isPos_of_mem_support hi)]
    push_cast
    rw [nsmul_eq_mul]
  have h1 : 0 ≤ ∑ i ∈ b.support, (n i * (c i * k i) : ℚ) :=
    Finset.sum_nonneg fun i _ ↦ by have := hc i; positivity
  have h2 : 0 ≤ ∑ i ∈ b.support, (n i * c i : ℚ) :=
    Finset.sum_nonneg fun i _ ↦ by have := hc i; positivity
  refine ⟨2 * (∑ i ∈ b.support, n i * (c i * k i) : ℚ) + q + 2 * (∑ i ∈ b.support, n i * c i : ℚ),
    by positivity, ?_, fun ⟨i, hi, hi0⟩ ↦ ?_⟩
  · rw [casimirValue_add, hβ, hρ, hκβ]
    push_cast
    ring
  · have h3 : 0 < ∑ i ∈ b.support, (n i * c i : ℚ) :=
      Finset.sum_pos' (fun i _ ↦ by have := hc i; positivity)
        ⟨i, hi, by have := hc i; positivity⟩
    linarith

/-- A combination of simple roots that is dominant at the simple roots with negative coefficients
has no negative coefficients. -/
theorem nonneg_of_forall_apply_coroot (m : H.root → ℤ)
    (hm : ∀ i ∈ b.support, m i < 0 →
      ∃ n : ℕ, (∑ j ∈ b.support, m j • (rootSystem H).root j) (coroot i.1) = n) :
    ∀ i ∈ b.support, 0 ≤ m i := by
  classical
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  choose! n hn using hm
  let s := b.support.filter fun i ↦ m i < 0
  have hs : ∀ i ∈ s, i ∈ b.support ∧ m i < 0 := fun i ↦ Finset.mem_filter.1
  obtain ⟨q, hq, hν, hν0⟩ := exists_dualForm_self m s
  set ν := ∑ i ∈ s, m i • (rootSystem H).root i with hνdef
  have hroot : ∀ j, dualForm ((rootSystem H).root j) ν =
      (∑ i ∈ s, m i * (c i * (rootSystem H).pairingIn ℤ j i) : ℚ) := fun j ↦ by
    rw [hνdef, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, hcμ, root_apply_coroot]
    push_cast
    rw [zsmul_eq_mul]
  have h1 : dualForm (∑ j ∈ b.support, m j • (rootSystem H).root j) ν =
      (∑ i ∈ s, m i * (c i * n i) : ℚ) := by
    rw [hνdef, map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_zsmul, hcμ, hn i (hs i hi).1 (hs i hi).2]
    push_cast
    rw [zsmul_eq_mul]
  clear_value ν
  have h2 : dualForm (∑ j ∈ b.support, m j • (rootSystem H).root j) ν = q +
      (∑ j ∈ b.support with ¬ m j < 0, m j *
        ∑ i ∈ s, m i * (c i * (rootSystem H).pairingIn ℤ j i) : ℚ) := by
    rw [← Finset.sum_filter_add_sum_filter_not b.support fun i ↦ m i < 0, map_add,
      LinearMap.add_apply, ← hνdef, hν, map_sum, LinearMap.sum_apply, Rat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul, LinearMap.smul_apply, hroot, zsmul_eq_mul]
    push_cast
    rfl
  rw [h1, ← Rat.cast_add, Rat.cast_inj] at h2
  have h3 : ∑ i ∈ s, (m i * (c i * n i) : ℚ) ≤ 0 := Finset.sum_nonpos fun i hi ↦ by
    have := hc i
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (hs i hi).2.le) (by positivity)
  have h4 : 0 ≤ (∑ j ∈ b.support with ¬ m j < 0, m j *
      ∑ i ∈ s, m i * (c i * (rootSystem H).pairingIn ℤ j i) : ℚ) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    obtain ⟨hj, hmj⟩ := Finset.mem_filter.1 hj
    refine mul_nonneg (by exact_mod_cast not_lt.1 hmj) (Finset.sum_nonneg fun i hi ↦ ?_)
    have hji : j ≠ i := by
      rintro rfl
      exact hmj (hs j hi).2
    have h5 := b.pairingIn_le_zero_of_ne hji hj (hs i hi).1
    refine mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast (hs i hi).2.le)
      (mul_nonpos_of_nonneg_of_nonpos (hc i).le (by exact_mod_cast h5))
  have h6 := hν0 (by linarith)
  intro i hi
  by_contra! hmi
  have hind : LinearIndepOn K (rootSystem H).root (s : Set H.root) :=
    b.linearIndepOn_root.mono fun i hi ↦ (hs i hi).1
  have h7 := linearIndepOn_finset_iff.1 hind (fun i ↦ (m i : K)) (by
    simpa only [Int.cast_smul_eq_zsmul] using hνdef.symm.trans h6) i (Finset.mem_filter.2 ⟨hi, hmi⟩)
  exact hmi.ne (by exact_mod_cast h7)

/-- A simple reflection, shifted so that it fixes the origin up to the half-sum of the positive
roots, moves the sum of distinct positive roots to a sum of distinct positive roots. -/
theorem exists_sum_root_eq {A : Finset H.root} (hA : ∀ α ∈ A, b.IsPos α) {i : H.root}
    (hi : i ∈ b.support) :
    ∃ A' : Finset H.root, (∀ α ∈ A', b.IsPos α) ∧ ∑ α ∈ A', (rootSystem H).root α =
      ∑ α ∈ A, (rootSystem H).root α +
        (1 - (∑ α ∈ A, (rootSystem H).root α) (coroot i.1)) • (rootSystem H).root i := by
  classical
  let s := (rootSystem H).reflectionPerm i
  have hs : ∀ B : Finset H.root, ∑ α ∈ B.map s.toEmbedding, (rootSystem H).root α =
      ∑ α ∈ B, (rootSystem H).root α -
        (∑ α ∈ B, (rootSystem H).root α) (coroot i.1) • (rootSystem H).root i := fun B ↦ by
    rw [Finset.sum_map, LinearMap.sum_apply, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    exact ((rootSystem H).root_reflectionPerm i α).trans ((rootSystem H).reflection_apply i _)
  have hpos : ∀ α ∈ (A.erase i).map s.toEmbedding, b.IsPos α := fun α hα ↦ by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_map.1 hα
    exact (hA β (Finset.mem_of_mem_erase hβ)).reflectionPerm hi (Finset.ne_of_mem_erase hβ)
  have h2 : (rootSystem H).root i (coroot i.1) = 2 := (rootSystem H).root_coroot_two i
  by_cases hiA : i ∈ A
  · refine ⟨(A.erase i).map s.toEmbedding, hpos, ?_⟩
    rw [hs, ← Finset.add_sum_erase A _ hiA, LinearMap.add_apply, h2]
    module
  · have hi' : i ∉ A.map s.toEmbedding := fun h ↦ by
      obtain ⟨β, hβ, h⟩ := Finset.mem_map.1 h
      have h3 : b.IsPos (s i) := by
        convert hA β hβ
        rw [← h]
        exact (rootSystem H).reflectionPerm_self i β
      let := (rootSystem H).indexNeg
      exact (RootPairing.Base.IsPos.neg_iff_not b i).1 h3 (RootPairing.Base.isPos_of_mem_support hi)
    rw [Finset.erase_eq_of_notMem hiA] at hpos
    refine ⟨Finset.cons i (A.map s.toEmbedding) hi', fun α hα ↦ ?_, ?_⟩
    · obtain rfl | hα := Finset.mem_cons.1 hα
      exacts [RootPairing.Base.isPos_of_mem_support hi, hpos α hα]
    · rw [Finset.sum_cons, hs]
      module

variable {b} in
/-- A positive root is a combination of simple roots with natural coefficients. -/
theorem exists_root_eq_sum_nat {α : H.root} (hα : b.IsPos α) :
    ∃ f : H.root → ℕ, (rootSystem H).root α = ∑ j ∈ b.support, f j • (rootSystem H).root j := by
  obtain ⟨f, -, h | h⟩ := b.exists_root_eq_sum_nat_or_neg α
  · exact ⟨f, h⟩
  · have h1 : (rootSystem H).root α = ∑ j ∈ b.support, (-(f j : ℤ)) • (rootSystem H).root j := by
      rw [h, ← Finset.sum_neg_distrib]
      simp
    rw [RootPairing.Base.isPos_iff, b.height_eq_sum h1, Finset.sum_neg_distrib] at hα
    have h2 : 0 ≤ ∑ j ∈ b.support, (f j : ℤ) := Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _
    omega

/-- Half the sum of the positive roots does not become longer when distinct positive roots are
subtracted. -/
theorem exists_dualForm_sum_root {A : Finset H.root} (hA : ∀ α ∈ A, b.IsPos α) :
    ∃ q : ℚ, 0 ≤ q ∧ 2 * dualForm (halfSumPos H b) (∑ α ∈ A, (rootSystem H).root α) -
      dualForm (∑ α ∈ A, (rootSystem H).root α) (∑ α ∈ A, (rootSystem H).root α) = (q : K) := by
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑ α ∈ A, b.height α = N :=
    ⟨_, (Int.toNat_of_nonneg (Finset.sum_nonneg fun α hα ↦ (hA α hα).le)).symm⟩
  induction N using Nat.strongRecOn generalizing A with
  | ind N ih =>
    obtain ⟨m, hint⟩ : ∃ m : H.root → ℤ, ∀ i,
        (∑ α ∈ A, (rootSystem H).root α) (coroot i.1) = m i := by
      refine ⟨fun i ↦ ∑ α ∈ A, (rootSystem H).pairingIn ℤ α i, fun i ↦ ?_⟩
      rw [LinearMap.sum_apply, Int.cast_sum]
      exact Finset.sum_congr rfl fun α _ ↦ root_apply_coroot α i
    by_cases hm : ∀ i ∈ b.support, m i ≤ 2
    · choose! f hf using fun α (hα : α ∈ A) ↦ exists_root_eq_sum_nat (hA α hα)
      have h1 : ∀ i ∈ b.support,
          dualForm ((2 : K) • halfSumPos H b - ∑ α ∈ A, (rootSystem H).root α)
            ((rootSystem H).root i) = (c i * (2 - m i) : ℚ) := fun i hi ↦ by
        rw [hcμ, LinearMap.sub_apply, LinearMap.smul_apply, halfSumPos_apply_coroot b hi, hint]
        push_cast
        rw [smul_eq_mul, mul_one]
      refine ⟨∑ α ∈ A, ∑ i ∈ b.support, f α i * (c i * (2 - m i)), Finset.sum_nonneg fun α _ ↦
        Finset.sum_nonneg fun i hi ↦ mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc i).le ?_), ?_⟩
      · rw [sub_nonneg]
        exact_mod_cast hm i hi
      · rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, ← LinearMap.sub_apply, ← map_sub,
          map_sum, Rat.cast_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [hf α hα, map_sum, Rat.cast_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_nsmul, h1 i hi, nsmul_eq_mul]
        push_cast
        rfl
    · push Not at hm
      obtain ⟨i, hi, hmi⟩ := hm
      obtain ⟨A', hA', hsum⟩ := exists_sum_root_eq b hA hi
      rw [hint] at hsum
      have hheight : ∑ α ∈ A', b.height α = N + (1 - m i) := by
        have h1 := LinearMap.congr_fun hsum (sumPosCoroot H b)
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply,
          root_apply_sum_coroot, RootPairing.Base.height_one_of_mem_support hi,
          Finset.sum_congr rfl fun α _ ↦ root_apply_sum_coroot b α,
          Finset.sum_congr (s₁ := A) rfl fun α _ ↦ root_apply_sum_coroot b α, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Int.cast_sum, ← Int.cast_sum, hN] at h1
        have h2 : (2 : K) * ((∑ α ∈ A', b.height α : ℤ) : K) = 2 * ((N + (1 - m i) : ℤ) : K) := by
          rw [h1]
          push_cast
          rw [smul_eq_mul]
          ring
        exact_mod_cast mul_left_cancel₀ two_ne_zero h2
      have hpos : 0 ≤ ∑ α ∈ A', b.height α := Finset.sum_nonneg fun α hα ↦ (hA' α hα).le
      obtain ⟨q, hq, h⟩ := ih (∑ α ∈ A', b.height α).toNat (by omega) hA'
        (Int.toNat_of_nonneg hpos).symm
      refine ⟨q, hq, ?_⟩
      rw [← h, hsum]
      have h2 : (rootSystem H).root i (coroot i.1) = 2 := (rootSystem H).root_coroot_two i
      have h3 := hcμ i (halfSumPos H b)
      have h4 := hcμ i (∑ α ∈ A, (rootSystem H).root α)
      have h5 := hcμ i ((rootSystem H).root i)
      rw [halfSumPos_apply_coroot b hi] at h3
      rw [hint] at h4
      rw [h2] at h5
      generalize ∑ α ∈ A, (rootSystem H).root α = σ at *
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [dualForm_comm ((rootSystem H).root i) σ, h3, h4, h5]
      ring

/-- The value of the Casimir element at a dominant weight does not grow when distinct positive roots
are subtracted. -/
theorem exists_casimirValue_sub (hκ : IsDominantWeight H b κ) {A : Finset H.root}
    (hA : ∀ α ∈ A, b.IsPos α) :
    ∃ q : ℚ, 0 ≤ q ∧ casimirValue b (κ - ∑ α ∈ A, (rootSystem H).root α) =
      casimirValue b κ - q ∧ ((∃ α ∈ A, κ (coroot α.1) ≠ 0) → 0 < q) := by
  choose c hc hcμ using exists_forall_dualForm_root (H := H)
  choose! k hk using hκ
  obtain ⟨q, hq, h⟩ := exists_dualForm_sum_root b hA
  have h1 : dualForm κ (∑ α ∈ A, (rootSystem H).root α) = (∑ α ∈ A, c α * k α : ℚ) := by
    rw [map_sum, Rat.cast_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hcμ, hk α (hA α hα)]
    push_cast
    rfl
  have h2 : ∀ α, 0 ≤ c α * k α := fun α ↦ mul_nonneg (hc α).le (Nat.cast_nonneg _)
  refine ⟨2 * ∑ α ∈ A, c α * k α + q,
    add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun α _ ↦ h2 α)) hq, ?_,
    fun ⟨α, hα, hα0⟩ ↦ ?_⟩
  · rw [sub_eq_add_neg, casimirValue_add]
    simp only [map_neg, LinearMap.neg_apply]
    push_cast at h1 ⊢
    linear_combination (-2 : K) * h1 - h
  · have h3 : 0 < ∑ α ∈ A, c α * k α := Finset.sum_pos' (fun α _ ↦ h2 α) ⟨α, hα, by
      have := hc α
      have : k α ≠ 0 := fun h0 ↦ hα0 (by rw [hk α (hA α hα), h0, Nat.cast_zero])
      positivity⟩
    linarith

end FurtherTheory.GinzburgKazhdan.Generation
