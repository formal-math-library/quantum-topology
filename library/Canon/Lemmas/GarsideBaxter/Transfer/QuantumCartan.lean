/-
The determinant of the quantum Cartan matrix of a simple Lie algebra.
-/
import Canon.Lemmas.QuantumAffine.WeightStrings
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Lemmas.RootSystem.Matsumoto
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.TripleBond
import Canon.QuantumGroup.QuantumAffineTransferMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The quantum Cartan matrix is invertible off the roots of unity

Let `C` be a simple Cartan datum with coprime symmetrisers, `M = C(v)` its quantum Cartan matrix and
`p_i = v^{d_i}`.  The quantum reflections `T_i = 1 - p_i M E_{ii}` satisfy the braid relations, so
the square `P` of the product over a longest word commutes with all of them.  The matrix `P` is
then diagonal and, the diagram being connected, a scalar `λ`; its determinant is a nonzero power
of `v`, so `λ ≠ 1` off the roots of unity.  As `P - 1` is a left multiple of `M`, the determinant
of `M` is not zero.

## Main declarations

* `GarsideBaxter.Transfer.d_eq_one_of_cartan_lt_neg_one`: the short node of a multiple bond has
  symmetriser `1`.
* `GarsideBaxter.Transfer.quantumReflection`: the matrices `T_i`.
* `GarsideBaxter.Transfer.det_quantumCartanMatrix_ne_zero`.
-/

open Matrix QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- With coprime symmetrisers the short node of a multiple bond has symmetriser `1`. -/
theorem d_eq_one_of_cartan_lt_neg_one (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) {i j : I} (h : C.cartan i j < -1) : C.d i = 1 := by
  have hij : i ≠ j := by rintro rfl; rw [C.cartan_diag] at h; norm_num at h
  have hlt := hC.cartan_mul_cartan_lt_four hij
  have hji : C.cartan j i = -1 := by
    have h0 := C.cartan_nonpos j i hij.symm
    have h1 : C.cartan j i ≠ 0 := fun h0 => by
      rw [C.cartan_eq_zero_symm h0] at h; norm_num at h
    by_contra hne
    have : C.cartan j i ≤ -2 := by omega
    nlinarith
  obtain ⟨n, hn, hn2⟩ : ∃ n : ℕ, C.cartan i j = -(n : ℤ) ∧ 2 ≤ n :=
    ⟨(-C.cartan i j).toNat, by omega, by omega⟩
  have hdj : C.d j = n * C.d i := by
    have hs := C.symm i j
    rw [hn, hji] at hs
    have : (C.d j : ℤ) = n * C.d i := by linarith
    exact_mod_cast this
  refine Nat.dvd_one.1 (hgcd ▸ Finset.dvd_gcd fun k _ => ?_)
  obtain ⟨r, hr, h' | h'⟩ := hC.exists_d_eq_mul hind i k
  · exact ⟨r, by rw [h', mul_comm]⟩
  · have hk := C.d_pos k
    obtain ⟨s, hs, hs' | hs'⟩ := hC.exists_d_eq_mul hind j k <;>
      rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl <;>
      first
        | exact ⟨1, by omega⟩
        | (rw [hdj, h'] at hs'; exfalso; nlinarith)

variable (C)

/-- The quantum reflection `T_i = 1 - v^{d_i} C(v) E_{ii}`. -/
noncomputable def quantumReflection (v : ℂˣ) (i : I) : Matrix I I ℂ :=
  1 - ((v : ℂ) ^ C.d i) • (quantumCartanMatrix C v * Matrix.single i i 1)

variable {C} {v : ℂˣ}

omit [Fintype I] in
/-- The diagonal of the quantum Cartan matrix. -/
theorem quantumCartanMatrix_self (i : I) :
    quantumCartanMatrix C v i i = (v : ℂ) ^ C.d i + ((v : ℂ) ^ C.d i)⁻¹ := by
  simp [quantumCartanMatrix, qInt_two]

omit [Fintype I] in
/-- The entries off the diagonal of the quantum Cartan matrix. -/
theorem quantumCartanMatrix_of_ne {i j : I} (h : i ≠ j) :
    quantumCartanMatrix C v i j = qInt v (C.cartan i j) := if_neg h

/-- The action of a quantum reflection on a column. -/
theorem quantumReflection_mulVec (i : I) (x : I → ℂ) :
    quantumReflection C v i *ᵥ x =
      x - ((v : ℂ) ^ C.d i * x i) • fun k => quantumCartanMatrix C v k i := by
  rw [quantumReflection, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  congr 1
  funext k
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
    (fun l _ hl => by simp [hl]) (by simp), Matrix.mul_single_apply_same, mul_one,
    mul_comm]

section Braid

variable (hd : ∀ i j, C.cartan i j < -1 → C.d i = 1)
include hd

/-- The braid relation of two quantum reflections, the second node being the short one. -/
theorem quantumReflection_braid_aux {i j : I} (hij : i ≠ j)
    (h : C.cartan i j = 0 ∨ C.cartan i j = -1) (hp : C.cartan i j * C.cartan j i < 4) :
    ((CoxeterSystem.braidWord C.coxeterMatrix i j).map (quantumReflection C v)).prod =
      ((CoxeterSystem.braidWord C.coxeterMatrix j i).map (quantumReflection C v)).prod := by
  have hv : (v : ℂ) ≠ 0 := v.ne_zero
  have hii := quantumCartanMatrix_self (C := C) (v := v) i
  have hjj := quantumCartanMatrix_self (C := C) (v := v) j
  have hMij := quantumCartanMatrix_of_ne (C := C) (v := v) hij
  have hMji := quantumCartanMatrix_of_ne (C := C) (v := v) hij.symm
  have hsymm := C.symm i j
  have hle := C.cartan_nonpos j i hij.symm
  have hm : C.coxeterMatrix j i = C.coxeterMatrix i j := C.coxeterMatrix.symmetric j i
  refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
  simp only [Matrix.toLin'_apply, CoxeterSystem.braidWord, hm]
  funext k
  rcases h with h | h
  · have h' := C.cartan_eq_zero_symm h
    rw [h, qInt_zero] at hMij
    rw [h', qInt_zero] at hMji
    have hM : C.coxeterMatrix i j = 2 := by
      rcases C.coxeterMatrix_cases hij hp with H | H | H | H <;> simp_all
    simp only [hM, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← Matrix.mulVec_mulVec, quantumReflection_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hMij, hMji]
    ring
  · rw [h, qInt_neg_one] at hMij
    obtain ⟨n, hn, hn1, hn3⟩ : ∃ n : ℕ, C.cartan j i = -(n : ℤ) ∧ 1 ≤ n ∧ n ≤ 3 := by
      have : C.cartan j i ≠ 0 := fun h0 => by
        rw [C.cartan_eq_zero_symm h0] at h; norm_num at h
      rw [h] at hp
      exact ⟨(-C.cartan j i).toNat, by omega, by omega, by omega⟩
    rw [hn, qInt_neg, qInt_natCast] at hMji
    rw [h, hn] at hsymm
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
    · have hdij : C.d i = C.d j := by omega
      have hM : C.coxeterMatrix i j = 3 := by
        rcases C.coxeterMatrix_cases hij hp with H | H | H | H <;> simp_all
      simp only [hM, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← Matrix.mulVec_mulVec, quantumReflection_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hii, hjj, hMij, hMji, hdij]
      simp [zpow_neg]
      field_simp
      ring
    · have hj : C.d j = 1 := hd j i (by omega)
      have hi : C.d i = 2 := by omega
      have hM : C.coxeterMatrix i j = 4 := by
        rcases C.coxeterMatrix_cases hij hp with H | H | H | H <;> simp_all
      simp only [hM, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← Matrix.mulVec_mulVec, quantumReflection_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hii, hjj, hMij, hMji, hi, hj]
      simp [Finset.sum_range_succ, zpow_neg]
      field_simp
      ring
    · have hj : C.d j = 1 := hd j i (by omega)
      have hi : C.d i = 3 := by omega
      have hM : C.coxeterMatrix i j = 6 := by
        rcases C.coxeterMatrix_cases hij hp with H | H | H | H <;> simp_all
      simp only [hM, CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
        List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        ← Matrix.mulVec_mulVec, quantumReflection_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, hii, hjj, hMij, hMji, hi, hj]
      simp [Finset.sum_range_succ, zpow_neg]
      field_simp
      ring

/-- The quantum reflections satisfy the braid relations. -/
theorem quantumReflection_braidRelationsHold (hC : C.IsFiniteType) :
    C.coxeterMatrix.BraidRelationsHold (quantumReflection C v) := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · rfl
  have hp := hC.cartan_mul_cartan_lt_four hij
  by_cases h : C.cartan i j = 0 ∨ C.cartan i j = -1
  · exact quantumReflection_braid_aux hd hij h hp
  · refine (quantumReflection_braid_aux hd hij.symm (.inr ?_) (by rwa [mul_comm])).symm
    push Not at h
    have h0 := C.cartan_nonpos i j hij
    have h1 := C.cartan_nonpos j i hij.symm
    have h2 : C.cartan j i ≠ 0 := fun h2 => h.1 (C.cartan_eq_zero_symm h2)
    by_contra hne
    nlinarith [show C.cartan i j ≤ -2 by omega, show C.cartan j i ≤ -2 by omega]

end Braid

/-- The determinant of a quantum reflection. -/
theorem det_quantumReflection (i : I) :
    (quantumReflection C v i).det = -((v : ℂ) ^ C.d i) ^ 2 := by
  have h : quantumReflection C v i = 1 + Matrix.replicateCol Unit
      (fun k => -((v : ℂ) ^ C.d i * quantumCartanMatrix C v k i)) *
        Matrix.replicateRow Unit (Pi.single i (1 : ℂ)) := by
    ext k l
    rcases eq_or_ne l i with rfl | hl
    · simp [quantumReflection, Matrix.mul_apply (M := Matrix.replicateCol Unit _),
        sub_eq_add_neg]
    · simp [quantumReflection, Matrix.mul_apply (M := Matrix.replicateCol Unit _), hl]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [single_dotProduct, one_mul, quantumCartanMatrix_self]
  field_simp
  ring

/-- The determinant of a product of quantum reflections. -/
theorem det_prod_quantumReflection (w : List I) :
    (w.map (quantumReflection C v)).prod.det =
      (-1) ^ w.length * (v : ℂ) ^ (2 * (w.map C.d).sum) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.det_mul, ih, det_quantumReflection, List.map_cons,
      List.sum_cons, List.length_cons]
    ring

/-- A product of quantum reflections differs from `1` by a left multiple of the quantum Cartan
matrix. -/
theorem exists_prod_quantumReflection_eq (w : List I) :
    ∃ N, (w.map (quantumReflection C v)).prod = 1 + quantumCartanMatrix C v * N := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons i w ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + -((v : ℂ) ^ C.d i) • Matrix.single i i 1 *
      (1 + quantumCartanMatrix C v * N), ?_⟩
    rw [List.map_cons, List.prod_cons, hN, quantumReflection]
    simp only [mul_add, sub_mul, neg_smul, neg_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    module

/-- Off the roots of unity the quantum Cartan matrix of a simple Lie algebra is invertible. -/
theorem det_quantumCartanMatrix_ne_zero (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hv : ¬ IsOfFinOrder v) :
    (quantumCartanMatrix C v).det ≠ 0 := by
  set M := quantumCartanMatrix C v with hMdef
  set T : I → Matrix I I ℂ := quantumReflection C v with hT
  have hlt : ∀ a b, a ≠ b → C.cartan a b * C.cartan b a < 4 := fun _ _ h =>
    hC.cartan_mul_cartan_lt_four h
  have hB : C.coxeterMatrix.BraidRelationsHold T :=
    quantumReflection_braidRelationsHold (fun i j => d_eq_one_of_cartan_lt_neg_one hC hind hgcd) hC
  obtain ⟨w, hw⟩ := C.exists_isLongestWord_iff.2 hC
  obtain ⟨σ, hσ⟩ := CartanDatum.IsLongestWord.exists_opposition C hw
  have hinv := CartanDatum.IsLongestWord.opposition_involutive hσ hw
  set P : Matrix I I ℂ := (w.map T).prod with hP
  have hPeq : ∀ {x}, C.IsLongestWord x → (x.map T).prod = P := fun {x} hx =>
    CartanDatum.prod_map_eq_of_isReducedWord hlt hB hx.1 hw.1
      (CartanDatum.IsLongestWord.wordProd_eq C hx hw)
  -- conjugation by the product over a longest word permutes the reflections
  have hconj : ∀ i, T i * P = P * T (σ i) := by
    intro i
    obtain ⟨w', hw'⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
    obtain ⟨j, hj, hjα⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_concat C hw'
    have hji : σ j = i := by
      have h1 := hσ j
      rw [← CartanDatum.IsLongestWord.wordProd_eq C hw' hw, CartanDatum.wordProd_cons,
        AddMonoidHom.comp_apply, hjα, CartanDatum.rootLatticeReflection_single_self,
        Finsupp.single_neg, neg_inj] at h1
      exact (Finsupp.single_left_injective one_ne_zero h1).symm
    have hσi : σ i = j := by rw [← hji, hinv]
    have h2 := hPeq hw'
    have h3 := hPeq hj
    rw [List.map_cons, List.prod_cons] at h2
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h3
    rw [hσi]
    calc T i * P = T i * ((w'.map T).prod * T j) := by rw [h3]
      _ = P * T j := by rw [← mul_assoc, h2]
  have hcomm : ∀ i, T i * (P * P) = P * P * T i := fun i => by
    rw [← mul_assoc, hconj, mul_assoc, hconj, hinv, ← mul_assoc]
  -- hence its square commutes with the projections to the columns of `M`
  have hcol : ∀ i, M * Matrix.single i i 1 * (P * P) = P * P * (M * Matrix.single i i 1) := by
    intro i
    have h := hcomm i
    simp only [hT, quantumReflection, sub_mul, mul_sub, one_mul, mul_one, sub_right_inj,
      smul_mul_assoc, mul_smul_comm] at h
    exact smul_right_injective _ (pow_ne_zero _ v.ne_zero) h
  have hentry : ∀ i k l, M k i * (P * P) i l = if l = i then (P * P * M) k i else 0 := by
    intro i k l
    have h := congrFun (congrFun (hcol i) k) l
    rw [← Matrix.mul_assoc (P * P)] at h
    by_cases hl : l = i
    · subst hl
      simpa [Matrix.mul_apply, Matrix.single, ite_and, Finset.mul_sum, Finset.sum_mul] using h
    · rw [if_neg hl]
      simpa [Matrix.mul_apply, Matrix.single, ite_and, hl, Ne.symm hl, Finset.mul_sum,
        Finset.sum_mul] using h
  have hMdiag : ∀ i, M i i ≠ 0 := fun i => by
    rw [hMdef, quantumCartanMatrix, if_pos rfl]
    refine _root_.QuantumAffine.qInt_ne_zero (fun h => hv ?_) two_ne_zero
    exact h.of_pow (C.d_pos i).ne'
  have hoffdiag : ∀ i l, l ≠ i → (P * P) i l = 0 := fun i l hl =>
    (mul_eq_zero.1 (by rw [hentry, if_neg hl])).resolve_left (hMdiag i)
  have hlink : ∀ i k, M k i ≠ 0 → (P * P) i i = (P * P) k k := by
    intro i k hki
    have h := hentry i k i
    have h' : (P * P * M) k i = (P * P) k k * M k i := by
      rw [Matrix.mul_apply (M := P * P)]
      exact Finset.sum_eq_single k (fun b _ hb => by rw [hoffdiag k b hb, zero_mul]) (by simp)
    rw [if_pos rfl, h', mul_comm] at h
    exact mul_right_cancel₀ hki h
  obtain ⟨i₀⟩ := hind.1
  classical
  have hconst : ∀ k, (P * P) k k = (P * P) i₀ i₀ := by
    have hS := hind.2 (Finset.univ.filter fun k => (P * P) k k = (P * P) i₀ i₀)
      ⟨i₀, by simp⟩ (by
        intro i hi k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
        by_contra hik
        have hne : k ≠ i := by rintro rfl; exact hk hi
        refine hk ((hlink i k ?_).symm.trans hi)
        rw [hMdef, quantumCartanMatrix_of_ne hne]
        exact _root_.QuantumAffine.qInt_ne_zero hv fun h => hik (C.cartan_eq_zero_symm h))
    intro k
    have hk := Finset.mem_univ k
    rw [← hS] at hk
    exact (Finset.mem_filter.1 hk).2
  have hscalar : P * P = (P * P) i₀ i₀ • (1 : Matrix I I ℂ) := by
    ext k l
    rcases eq_or_ne l k with rfl | hl
    · simp [hconst]
    · simp [hoffdiag k l hl, Ne.symm hl]
  -- the scalar is not `1`, by the determinant
  have hdet : (P * P).det = (v : ℂ) ^ (4 * (w.map C.d).sum) := by
    rw [Matrix.det_mul, hP, hT, det_prod_quantumReflection, mul_mul_mul_comm, ← pow_add,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    congr 1
    omega
  obtain ⟨N, hN⟩ := exists_prod_quantumReflection_eq (C := C) (v := v) (w ++ w)
  rw [List.map_append, List.prod_append, ← hT, ← hP, ← hMdef, hscalar] at hN
  intro hM0
  by_cases h1 : (P * P) i₀ i₀ = 1
  · rw [hscalar, h1, one_smul, Matrix.det_one] at hdet
    refine hv (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * (w.map C.d).sum, ?_,
      Units.ext (by rw [Units.val_pow_eq_pow_val, ← hdet, Units.val_one])⟩)
    have hmem : C.d i₀ ∈ w.map C.d :=
      List.mem_map_of_mem (CartanDatum.IsLongestWord.mem C hw i₀)
    have := List.single_le_sum (fun x _ => Nat.zero_le x) _ hmem
    have := C.d_pos i₀
    omega
  · have h2 : M * N = ((P * P) i₀ i₀ - 1) • (1 : Matrix I I ℂ) := by
      rw [sub_smul, one_smul, hN, add_sub_cancel_left]
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, hM0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h3
    exact pow_ne_zero _ (sub_ne_zero.2 h1) h3.symm

end GarsideBaxter.Transfer
