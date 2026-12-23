/-
The special unitary groups are compact, simple and simply connected.
-/
import Canon.Gauge.SimpleGroup
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Gauge.SpecialUnitaryConnected

/-!
# The special unitary groups are compact, simple and simply connected

The Lie algebra `su(n)`, `n ≥ 2`, has no ideal other than zero and itself: the complex span
`I + i I` of a non-zero ideal `I` is an ideal of the traceless matrices, so it contains a matrix
unit off the diagonal, hence all of them, hence every traceless matrix; and `su(n)` meets `i su(n)`
in zero alone.

## Main results

* `Gauge.isCompactSimplyConnectedSimple_specialUnitaryGroup`: `SU(n)`, `n ≥ 2`, is a compact,
  simple, simply connected group.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Gauge

section Traceless

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A subspace of traceless matrices closed under brackets with traceless matrices, and not zero,
contains every traceless matrix. -/
theorem mem_of_traceless_ideal {C : Submodule ℂ (Matrix n n ℂ)}
    (hC : ∀ Y : Matrix n n ℂ, Y.trace = 0 → ∀ X ∈ C, Y * X - X * Y ∈ C)
    {X₀ : Matrix n n ℂ} (h₀ : X₀ ∈ C) (htr : X₀.trace = 0) (hne : X₀ ≠ 0)
    {Y : Matrix n n ℂ} (hY : Y.trace = 0) : Y ∈ C := by
  have hbr : ∀ i j, i ≠ j → ∀ X ∈ C,
      Matrix.single i j (1 : ℂ) * X - X * Matrix.single i j (1 : ℂ) ∈ C :=
    fun i j h => hC _ (trace_single_eq_of_ne i j 1 h)
  -- one matrix unit off the diagonal
  obtain ⟨i, j, hij, hE⟩ : ∃ i j, i ≠ j ∧ Matrix.single i j (1 : ℂ) ∈ C := by
    by_cases hoff : ∃ i j, i ≠ j ∧ X₀ j i ≠ 0
    · obtain ⟨i, j, hij, hX⟩ := hoff
      refine ⟨i, j, hij, ?_⟩
      have h := C.smul_mem (-2 * X₀ j i)⁻¹ (hbr i j hij _ (hbr i j hij _ h₀))
      convert h using 1
      have hsq : Matrix.single i j (1 : ℂ) * Matrix.single i j (1 : ℂ) = 0 :=
        Matrix.single_mul_single_of_ne _ _ _ _ hij.symm _
      have hmid : Matrix.single i j (1 : ℂ) * X₀ * Matrix.single i j (1 : ℂ) =
          X₀ j i • Matrix.single i j (1 : ℂ) := by
        rw [single_mul_mul_single]
        simp
      simp only [mul_sub, sub_mul, ← mul_assoc, hsq, zero_mul]
      rw [show X₀ * Matrix.single i j (1 : ℂ) * Matrix.single i j (1 : ℂ) = 0 by
        rw [mul_assoc, hsq, mul_zero], hmid]
      match_scalars
      field_simp
      ring
    · simp only [not_exists, not_and, not_not] at hoff
      obtain ⟨i, j, hij⟩ : ∃ i j, X₀ i i ≠ X₀ j j := by
        by_contra! h
        apply hne
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · have hs : X₀.trace = (Fintype.card n : ℂ) * X₀ a a := by
            simp only [Matrix.trace, Matrix.diag]
            rw [Finset.sum_congr rfl fun c _ => h c a]
            simp
          rw [htr, eq_comm, mul_eq_zero] at hs
          rcases hs with hs | hs
          · exact absurd (Nat.cast_eq_zero.1 hs) (Fintype.card_pos_iff.2 ⟨a⟩).ne'
          · simpa using hs
        · simpa using hoff b a hab.symm
      have hne' : i ≠ j := fun h => hij (h ▸ rfl)
      refine ⟨i, j, hne', ?_⟩
      have h := C.smul_mem (X₀ j j - X₀ i i)⁻¹ (hbr i j hne' _ h₀)
      convert h using 1
      have hd : X₀ = diagonal fun a => X₀ a a := by
        ext a b
        rcases eq_or_ne a b with rfl | hab
        · simp
        · rw [diagonal_apply_ne _ hab, hoff b a hab.symm]
      ext a b
      nth_rewrite 3 4 [hd]
      rw [Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, single_apply, smul_eq_mul]
      split_ifs with hab
      · obtain ⟨rfl, rfl⟩ := hab
        rw [one_mul, mul_one, inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hij))]
      · simp
  -- all matrix units off the diagonal
  have hrow : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Matrix.single a b (1 : ℂ) ∈ C →
      Matrix.single a c (1 : ℂ) ∈ C := fun a b c _ hac hbc h => by
    simpa [single_mul_single_of_ne, hac.symm] using C.neg_mem (hbr b c hbc _ h)
  have hswap : ∀ a b, a ≠ b → Matrix.single a b (1 : ℂ) ∈ C →
      Matrix.single b a (1 : ℂ) ∈ C := fun a b hab h => by
    have h2 := C.smul_mem (-2 : ℂ)⁻¹ (hbr b a hab.symm _ (hbr b a hab.symm _ h))
    convert h2 using 1
    simp [mul_sub, sub_mul, single_mul_single_of_ne, hab]
    match_scalars
    norm_num
  have hcol : ∀ a b c, a ≠ b → c ≠ b → a ≠ c → Matrix.single a b (1 : ℂ) ∈ C →
      Matrix.single c b (1 : ℂ) ∈ C := fun a b c hab hcb hac h =>
    hswap b c hcb.symm (hrow b a c hab.symm hcb.symm hac (hswap a b hab h))
  have hall : ∀ a b, a ≠ b → Matrix.single a b (1 : ℂ) ∈ C := fun a b hab => by
    rcases eq_or_ne a j with rfl | haj
    · rcases eq_or_ne b i with rfl | hbi
      · exact hswap _ _ hij hE
      · exact hcol i b a hbi.symm hab hij (hrow i a b hij hbi.symm hab hE)
    · have h1 : Matrix.single a j (1 : ℂ) ∈ C := by
        rcases eq_or_ne i a with rfl | hia
        · exact hE
        · exact hcol i j a hij haj hia hE
      rcases eq_or_ne j b with rfl | hjb
      · exact h1
      · exact hrow a j b haj hab hjb h1
  have hdiag : ∀ a b, Matrix.single a a (1 : ℂ) - Matrix.single b b 1 ∈ C := fun a b => by
    rcases eq_or_ne a b with rfl | hab
    · simp
    · simpa [single_mul_single_same] using hbr a b hab _ (hall b a hab.symm)
  rw [matrix_eq_sum_single Y]
  have hsplit : ∑ a, ∑ b, Matrix.single a b (Y a b) =
      ∑ a, ((∑ b, if a = b then 0 else Y a b • Matrix.single a b (1 : ℂ)) +
        Y a a • (Matrix.single a a (1 : ℂ) - Matrix.single i i 1)) := by
    simp only [Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show ∑ a, Y a a = 0 from hY, zero_smul, sub_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ (fun b => if a = b then 0 else Y a b • Matrix.single a b (1 : ℂ))
        (Finset.mem_univ a), if_pos rfl, zero_add, smul_single, smul_eq_mul, mul_one, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [(Finset.ne_of_mem_erase hb).symm]
  rw [hsplit]
  refine C.sum_mem fun a _ => C.add_mem (C.sum_mem fun b _ => ?_) (C.smul_mem _ (hdiag a i))
  split_ifs with h
  · exact C.zero_mem
  · exact C.smul_mem _ (hall a b h)

end Traceless

variable {n : ℕ}

/-- The Lie algebra of `SU(n)` has no ideal other than zero and itself. -/
theorem eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup
    (I : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hI : (I : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆ lieAlgebra (specialUnitaryGroup (Fin n) ℂ))
    (hbr : ∀ X ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ), ∀ Y ∈ I, X * Y - Y * X ∈ I) :
    I = ⊥ ∨
      (I : Set (Matrix (Fin n) (Fin n) ℂ)) = lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := by
  refine or_iff_not_imp_left.2 fun hne => Set.Subset.antisymm hI fun Y hY => ?_
  obtain ⟨X₀, hX₀, hX₀ne⟩ := I.exists_mem_ne_zero_of_ne_bot hne
  have hL : ∀ {X}, X ∈ I → Xᴴ = -X ∧ X.trace = 0 := fun hX =>
    (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hI hX)
  -- the complex span `I + i I`
  let C : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {Z | ∃ a ∈ I, ∃ b ∈ I, Z = a + Complex.I • b}
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
        exact ⟨a + c, I.add_mem ha hc, b + d, I.add_mem hb hd, by rw [smul_add]; abel⟩
      zero_mem' := ⟨0, I.zero_mem, 0, I.zero_mem, by simp⟩
      smul_mem' := by
        rintro z _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨z.re • a - z.im • b, I.sub_mem (I.smul_mem _ ha) (I.smul_mem _ hb),
          z.im • a + z.re • b, I.add_mem (I.smul_mem _ ha) (I.smul_mem _ hb), ?_⟩
        ext i j
        simp [Complex.ext_iff]
        constructor <;> ring }
  have hC : ∀ W : Matrix (Fin n) (Fin n) ℂ, W.trace = 0 → ∀ X ∈ C, W * X - X * W ∈ C := by
    rintro W hW _ ⟨a, ha, b, hb, rfl⟩
    set A : Matrix (Fin n) (Fin n) ℂ := (2 : ℂ)⁻¹ • (W - Wᴴ) with hA
    set B : Matrix (Fin n) (Fin n) ℂ := -(Complex.I / 2) • (W + Wᴴ) with hB
    have hWt : Wᴴ.trace = 0 := by rw [trace_conjTranspose, hW, star_zero]
    have hAL : A ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, by simp [hA, trace_smul, trace_sub, hW, hWt]⟩
      rw [hA, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      simp [smul_sub]
    have hBL : B ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ) := by
      rw [mem_lieAlgebra_specialUnitaryGroup_iff]
      refine ⟨?_, by simp [hB, trace_smul, trace_add, hW, hWt]⟩
      rw [hB, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      simp [add_comm W, ← neg_smul, neg_div]
      abel
    have hWAB : W = A + Complex.I • B := by
      ext i j
      simp [hA, hB]
      ring_nf
      simp [Complex.I_sq]
      ring
    refine ⟨(A * a - a * A) - (B * b - b * B), I.sub_mem (hbr A hAL a ha) (hbr B hBL b hb),
      (B * a - a * B) + (A * b - b * A), I.add_mem (hbr B hBL a ha) (hbr A hAL b hb), ?_⟩
    rw [hWAB]
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
      Complex.I_mul_I, neg_one_smul, smul_sub]
    abel
  obtain ⟨a, ha, b, hb, hab⟩ := mem_of_traceless_ideal hC (X₀ := X₀)
    ⟨X₀, hX₀, 0, I.zero_mem, by simp⟩ (hL hX₀).2 hX₀ne
    ((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).2
  have h1 := congrArg conjTranspose hab
  rw [((mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY).1, conjTranspose_add, conjTranspose_smul,
    (hL ha).1, (hL hb).1, hab] at h1
  have h2 : (2 * Complex.I) • b = 0 := by
    have h3 := congrArg (fun Z => -Z) h1
    simp only [neg_neg, neg_add_rev, smul_neg, Complex.star_def, Complex.conj_I, neg_smul] at h3
    rw [mul_smul, two_smul]
    linear_combination (norm := abel) h3
  obtain rfl : b = 0 := (smul_eq_zero.1 h2).resolve_left (by simp)
  rw [smul_zero, add_zero] at hab
  exact hab ▸ ha

/-- For `n ≥ 2` the Lie algebra of `SU(n)` is not abelian. -/
theorem exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup (hn : 2 ≤ n) :
    ∃ X ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ),
      ∃ Y ∈ lieAlgebra (specialUnitaryGroup (Fin n) ℂ), X * Y ≠ Y * X := by
  set i : Fin n := ⟨0, by omega⟩
  set j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  refine ⟨Matrix.single i j 1 - Matrix.single j i 1,
    (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨by simp, by simp [hij, hij.symm]⟩,
    Complex.I • (Matrix.single i j 1 + Matrix.single j i 1),
    (mem_lieAlgebra_specialUnitaryGroup_iff _).2
      ⟨by
        ext a b
        simp [single_apply, and_comm]
        split_ifs <;> simp [*] at *, by simp [hij, hij.symm]⟩, fun h => ?_⟩
  have := congrFun (congrFun h i) i
  simp [mul_add, add_mul, mul_sub, sub_mul, single_mul_single_of_ne, hij, hij.symm,
    Complex.ext_iff] at this
  norm_num at this

/-- **`SU(n)`, for `n ≥ 2`, is a compact, simple, simply connected group.** -/
theorem isCompactSimplyConnectedSimple_specialUnitaryGroup (hn : 2 ≤ n) :
    IsCompactSimplyConnectedSimple (specialUnitaryGroup (Fin n) ℂ) where
  isUnit g hg := (Matrix.isUnit_iff_isUnit_det g).2
    ((mem_specialUnitaryGroup_iff.1 hg).2 ▸ isUnit_one)
  isCompact := isCompact_specialUnitaryGroup n
  simplyConnectedSpace := simplyConnectedSpace_specialUnitaryGroup n
  exists_mul_ne_mul := exists_mul_ne_mul_lieAlgebra_specialUnitaryGroup hn
  eq_bot_or_eq_of_ideal := eq_bot_or_eq_of_ideal_lieAlgebra_specialUnitaryGroup

end Gauge
