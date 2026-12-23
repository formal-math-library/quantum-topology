import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.TranslateBound
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.RankBound
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Frobenius–Perron dimensions below two

In a fusion category over `ℂ` the multiplicities of the simple objects in the products with an
object `X` give a symmetric integer matrix on two copies of the simple classes, with the
Frobenius–Perron dimensions as a positive eigenvector of eigenvalue `FPdim X`.  When that number
is less than `2`, Kronecker's theorem makes it `2 cos (π / n)`.

* `FurtherTheory.UnitaryDim.exists_eq_two_cos_of_symmetric`: the Perron root of a symmetric
  non-negative integer matrix, if it lies in `[1, 2)`, is `2 cos (π / n)` with `3 ≤ n`.
* `FurtherTheory.UnitaryDim.FPdim_mem_values`: a non-zero object of a fusion category over `ℂ` has
  Frobenius–Perron dimension `2 cos (π / n)` with `3 ≤ n`, or at least `2`.
-/

universe v u

open CategoryTheory MonoidalCategory Polynomial

namespace FurtherTheory.UnitaryDim

section Matrices

/-- A multiple of `π / n` which is no multiple of `π` has cosine of modulus at most
`cos (π / n)`. -/
theorem abs_cos_pi_mul_div_le {n k : ℕ} (hk : ¬ n ∣ k) (hn : 0 < n) :
    |Real.cos (Real.pi * k / n)| ≤ Real.cos (Real.pi / n) := by
  set r := k % n with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hk (Nat.dvd_of_mod_eq_zero h)
  have hrn : r < n := Nat.mod_lt _ hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hp := Real.pi_pos
  have e : Real.pi * k / n = Real.pi * r / n + (k / n : ℕ) * Real.pi := by
    have h : (k : ℝ) = r + n * (k / n : ℕ) := by exact_mod_cast (Nat.mod_add_div k n).symm
    rw [h]
    field_simp
  rw [e, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have h2 : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  constructor
  · rw [← Real.cos_pi_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · have : 0 ≤ Real.pi / n := by positivity
      linarith
    · rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn']
      nlinarith
  · refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ hn']
      nlinarith
    · exact div_le_div_of_nonneg_right (by nlinarith) hn'.le

/-- The root of unity `exp (2 π i j / N)` plus its inverse is `2 cos (2 π j / N)`. -/
theorem exp_add_inv (N j : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (j / N)) +
        (Complex.exp (2 * Real.pi * Complex.I * (j / N)))⁻¹ =
      ((2 * Real.cos (2 * Real.pi * j / N) : ℝ) : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat,
    Complex.two_cos]
  push_cast
  congr 2 <;> ring

/-- If a polynomial over `ℤ` vanishes at `z + z⁻¹` for a primitive `N`th root of unity `z`, it does
so for every primitive `N`th root of unity. -/
theorem aeval_add_inv_eq_zero {H : ℤ[X]} {N : ℕ} (hN : 0 < N) {z w : ℂ}
    (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w N) (h : aeval (z + z⁻¹) H = 0) :
    aeval (w + w⁻¹) H = 0 := by
  have hint : IsIntegral ℚ z := (hz.isIntegral hN).tower_top
  let K := IntermediateField.adjoin ℚ {z}
  let g : K := IntermediateField.AdjoinSimple.gen ℚ z
  have hroot : w ∈ (minpoly ℚ z).aroots ℂ := by
    rw [← cyclotomic_eq_minpoly_rat hz hN, mem_aroots]
    refine ⟨cyclotomic_ne_zero N ℚ, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hw.isRoot_cyclotomic hN
  let σ : K →ₐ[ℚ] ℂ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨w, hroot⟩
  have hσ : σ g = w :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨w, hroot⟩
  have hg : aeval (g + g⁻¹) H = 0 := Subtype.val_injective <| by
    rw [show ((aeval (g + g⁻¹) H : K) : ℂ) = aeval ((g + g⁻¹ : K) : ℂ) H from
      (aeval_algHom_apply (K.val.restrictScalars ℤ) _ H).symm]
    simp [g, K, h]
  rw [← hσ, ← map_inv₀, ← map_add]
  exact (aeval_algHom_apply (σ.restrictScalars ℤ) _ H).trans (by rw [hg, map_zero])

/-- **Kronecker's values of a Perron root.** If a symmetric matrix of natural numbers has a
positive eigenvector whose eigenvalue `d` lies in `[1, 2)`, then `d = 2 cos (π / n)` with
`3 ≤ n`. -/
theorem exists_eq_two_cos_of_symmetric {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (B : Matrix ι ι ℕ) (hB : B.IsSymm) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) {d : ℝ}
    (hd : ∀ i, ∑ j, (B i j : ℝ) * δ j = d * δ i) (h1 : 1 ≤ d) (h2 : d < 2) :
    ∃ n : ℕ, 3 ≤ n ∧ d = 2 * Real.cos (Real.pi / n) := by
  classical
  let A : Matrix ι ι ℤ := B.map (Nat.castRingHom ℤ)
  let R : Matrix ι ι ℝ := A.map (Int.castRingHom ℝ)
  have hR : R.IsHermitian := by
    ext i j
    simp [R, A, hB.apply i j]
  set H : ℤ[X] := A.charpoly with hH
  have hHR : H.map (Int.castRingHom ℝ) = R.charpoly := (Matrix.charpoly_map A _).symm
  have hev : ∀ x : ℝ, aeval (x : ℂ) H = ((R.charpoly.eval x : ℝ) : ℂ) := by
    intro x
    rw [← hHR, eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact aeval_algebraMap_apply ℂ x H
  -- every root is real and of modulus at most `d`
  have hroots : ∀ w : ℂ, aeval w H = 0 → ∃ l : ℝ, (l : ℂ) = w ∧ |l| ≤ d := by
    intro w hw
    have e : aeval w H = ∏ i, (w - (hR.eigenvalues i : ℂ)) := by
      have : H.map (algebraMap ℤ ℂ) = R.charpoly.map Complex.ofRealHom := by
        rw [← hHR, Polynomial.map_map]
        congr 1
      rw [aeval_def, eval₂_eq_eval_map, this, hR.charpoly_eq, Polynomial.map_prod, eval_prod]
      simp
    rw [e, Finset.prod_eq_zero_iff] at hw
    obtain ⟨i, -, hi⟩ := hw
    refine ⟨hR.eigenvalues i, (sub_eq_zero.1 hi).symm, ?_⟩
    set v : ι → ℝ := ⇑(hR.eigenvectorBasis i) with hv
    have hve : ∀ a, ∑ b, (B a b : ℝ) * v b = hR.eigenvalues i * v a := fun a => by
      have h := congrFun (hR.mulVec_eigenvectorBasis i) a
      simpa [R, A, Matrix.mulVec, dotProduct, hv] using h
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun b => |v b| / δ b)
      Finset.univ_nonempty
    have hva : 0 < |v a| := by
      refine lt_of_le_of_ne (abs_nonneg _) fun h0 => hR.eigenvectorBasis.orthonormal.ne_zero i ?_
      ext b
      have hb := ha b (Finset.mem_univ b)
      rw [← h0, zero_div, div_le_iff₀ (hδ b), zero_mul] at hb
      exact abs_eq_zero.1 (le_antisymm hb (abs_nonneg _))
    refine le_of_mul_le_mul_right ?_ hva
    calc |hR.eigenvalues i| * |v a| = |∑ b, (B a b : ℝ) * v b| := by rw [hve, abs_mul]
      _ ≤ ∑ b, (B a b : ℝ) * |v b| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
        rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ b, |v a| / δ a * ((B a b : ℝ) * δ b) := Finset.sum_le_sum fun b _ => by
        have hb := ha b (Finset.mem_univ b)
        rw [div_le_iff₀ (hδ b)] at hb
        calc (B a b : ℝ) * |v b| ≤ (B a b : ℝ) * (|v a| / δ a * δ b) :=
              mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
          _ = _ := by ring
      _ = d * |v a| := by
        rw [← Finset.mul_sum, hd]
        field_simp [(hδ a).ne']
  -- `d` is a root
  have hdroot : aeval (d : ℂ) H = 0 := by
    rw [hev, Matrix.eval_charpoly, Complex.ofReal_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨δ, fun h => (hδ (Classical.arbitrary ι)).ne' (congrFun h _), funext fun a => ?_⟩
    have h := hd a
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply,
      Matrix.mulVec_diagonal, sub_eq_zero]
    simpa [R, A, Matrix.mulVec, dotProduct] using h.symm
  obtain ⟨N, z, hN, hz, hzd⟩ := SmallIndexSubfactors.Translates.exists_add_inv_eq
    (A.charpoly_monic) hdroot fun w hw => by
      obtain ⟨l, rfl, hl⟩ := hroots w hw
      rw [abs_le] at hl
      exact ⟨Complex.ofReal_im l, by rw [Complex.ofReal_re]; linarith,
        by rw [Complex.ofReal_re]; linarith⟩
  have hNne : N ≠ 0 := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hNne
  obtain ⟨k, hkN, hk, hkz⟩ := (Complex.isPrimitiveRoot_iff z N hNne).1 hz
  have hdk : d = 2 * Real.cos (2 * Real.pi * k / N) := by
    apply Complex.ofReal_injective
    rw [← hzd, ← hkz, exp_add_inv]
  -- the other primitive roots give other roots, none of which exceeds `d`
  have hmax : ∀ j : ℕ, j < N → j.Coprime N → |2 * Real.cos (2 * Real.pi * j / N)| ≤ d := by
    intro j hj hjN
    obtain ⟨l, hl, hld⟩ := hroots _ (aeval_add_inv_eq_zero (Nat.pos_of_ne_zero hNne) hz
      ((Complex.isPrimitiveRoot_iff _ N hNne).2 ⟨j, hj, hjN, rfl⟩) (by rw [hzd]; exact hdroot))
    rw [exp_add_inv] at hl
    rwa [← Complex.ofReal_injective hl]
  suffices H' : ∃ n : ℕ, 2 ≤ n ∧ d = 2 * Real.cos (Real.pi / n) by
    obtain ⟨n, hn, he⟩ := H'
    refine ⟨n, ?_, he⟩
    by_contra h
    obtain rfl : n = 2 := by omega
    rw [Nat.cast_ofNat, Real.cos_pi_div_two] at he
    linarith
  rcases Nat.even_or_odd N with ⟨n, hn⟩ | ⟨n, hn⟩
  · subst hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hnk : ¬ n ∣ k := fun h => by
      have := Nat.Coprime.coprime_dvd_left h (Nat.Coprime.coprime_dvd_right (⟨2, by ring⟩) hk)
      rw [Nat.coprime_self] at this
      omega
    refine ⟨n, by omega, le_antisymm ?_ ?_⟩
    · rw [hdk, show 2 * Real.pi * k / ((n + n : ℕ) : ℝ) = Real.pi * k / n by
        push_cast; field_simp; ring]
      linarith [abs_cos_pi_mul_div_le hnk (by omega),
        le_abs_self (Real.cos (Real.pi * k / n))]
    · refine le_trans ?_ ((le_abs_self _).trans
        (hmax 1 (by omega) (Nat.coprime_one_left _)))
      rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((n + n : ℕ) : ℝ) = Real.pi / n by
        push_cast; field_simp; ring]
  · subst hn
    have hnk : ¬ 2 * n + 1 ∣ 2 * k := fun h => by
      have h' : Nat.Coprime (2 * n + 1) 2 := by simp
      have := Nat.Coprime.coprime_dvd_left (h'.dvd_of_dvd_mul_left h) hk
      rw [Nat.coprime_self] at this
      omega
    refine ⟨2 * n + 1, by omega, le_antisymm ?_ ?_⟩
    · rw [hdk, show 2 * Real.pi * k / ((2 * n + 1 : ℕ) : ℝ) =
        Real.pi * ((2 * k : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ) by push_cast; ring]
      linarith [abs_cos_pi_mul_div_le hnk (by omega),
        le_abs_self (Real.cos (Real.pi * ((2 * k : ℕ) : ℝ) / ((2 * n + 1 : ℕ) : ℝ)))]
    · have hco : Nat.Coprime n (2 * n + 1) := by simp
      refine le_trans ?_ (hmax n (by omega) hco)
      have e : 2 * Real.pi * n / ((2 * n + 1 : ℕ) : ℝ) =
          Real.pi - Real.pi / ((2 * n + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [e, Real.cos_pi_sub, mul_neg, abs_neg]
      exact le_abs_self _

end Matrices

section Fusion

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

/-- **The values of the dimension.** A non-zero object of a fusion category over `ℂ` has
Frobenius–Perron dimension `2 cos (π / n)` with `3 ≤ n`, or at least `2`. -/
theorem FPdim_mem_values (X : C) (hX : ¬ Limits.IsZero X) :
    (∃ n : ℕ, 3 ≤ n ∧ FPdim X = 2 * Real.cos (Real.pi / n)) ∨ 2 ≤ FPdim X := by
  classical
  refine or_iff_not_imp_right.2 fun h2 => ?_
  rw [not_le] at h2
  let _ := IsMultitensor.rigidCategory ℂ C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit ℂ C⟩
  have hY : FPdim (ᘁX) = FPdim X :=
    (GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ (ᘁX) X).symm
  let A : Matrix (SimpleClass C) (SimpleClass C) ℕ :=
    fun i j => Module.finrank ℂ (j.out ⟶ i.out ⊗ X)
  refine exists_eq_two_cos_of_symmetric (Matrix.fromBlocks 0 A A.transpose 0)
    (Matrix.isSymm_fromBlocks_iff.2 ⟨Matrix.isSymm_zero, rfl, rfl, Matrix.isSymm_zero⟩)
    (Sum.elim (fun i => FPdim i.out) fun i => FPdim i.out)
    (fun i => ?_) (fun i => ?_) (FrobeniusPerron.one_le_FPdim ℂ X hX) h2
  · cases i <;> exact lt_of_lt_of_le one_pos
      (FrobeniusPerron.one_le_FPdim ℂ _ (Simple.not_isZero _))
  · rcases i with i | i
    · have h := FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ (i.out ⊗ X)
      rw [FrobeniusPerron.FPdim_tensor ℂ] at h
      simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inl,
        Sum.elim_inr]
      simp only [A]
      rw [← h, mul_comm]
    · have h := FrobeniusPerron.FPdim_eq_sum_finrank_mul ℂ (i.out ⊗ ᘁX)
      rw [FrobeniusPerron.FPdim_tensor ℂ, hY] at h
      simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, Sum.elim_inl,
        Sum.elim_inr, Matrix.transpose_apply]
      simp only [A]
      rw [mul_comm (FPdim X), h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [finrank_hom_tensor_eq_finrank_hom_tensor_dual ℂ j.out X (ᘁX) i.out]

end Fusion

end FurtherTheory.UnitaryDim
