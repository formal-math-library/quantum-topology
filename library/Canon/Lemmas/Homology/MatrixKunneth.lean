/-
The Künneth formula for differentials given by matrices over a field.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The Künneth formula for square-zero matrices

Over a field every square-zero matrix `M` has a contraction onto its homology: matrices `p`, `i`,
`k` with `i * M = 0`, `M * p = 0`, `i * p = 1` and `p * i = 1 - M * k - k * M`.  Contractions of
`A` and `B` give one of `A ⊗ 1 + ε ⊗ B` for a sign `ε` that anticommutes with `A`, so the
dimension of the homology is multiplicative.

## Main results

* `MatrixKunneth.finrank_homology_kronecker`: two factors.
* `MatrixKunneth.finrank_homology_pi`: a finite family of factors.
-/

open scoped Kronecker

namespace MatrixKunneth

open Matrix
open LinearMap (ker range)

variable {K : Type*} [Field K] {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype η] [DecidableEq η]

/-- A contraction onto `η` computes the dimension of the homology. -/
theorem finrank_homology_of_contraction (M : Matrix ι ι K) (i : Matrix η ι K) (p : Matrix ι η K)
    (k : Matrix ι ι K) (hi : i * M = 0) (hp : M * p = 0) (hip : i * p = 1)
    (hk : p * i = 1 - M * k - k * M) :
    Module.finrank K (ker M.vecMulLinear ⧸ (range M.vecMulLinear).submoduleOf (ker M.vecMulLinear))
      = Fintype.card η := by
  let f : ker M.vecMulLinear →ₗ[K] (η → K) := p.vecMulLinear ∘ₗ (ker M.vecMulLinear).subtype
  have hsurj : Function.Surjective f := fun u =>
    ⟨⟨u ᵥ* i, by simp [vecMul_vecMul, hi]⟩, by
      change (u ᵥ* i) ᵥ* p = u
      rw [vecMul_vecMul, hip, vecMul_one]⟩
  have hker : LinearMap.ker f = (range M.vecMulLinear).submoduleOf (ker M.vecMulLinear) := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, LinearMap.mem_range, Matrix.vecMulLinear_apply, f,
      LinearMap.coe_comp, Function.comp_apply] at hv ⊢
    constructor
    · intro h
      have h1 := congrArg (v ᵥ* ·) hk
      simp only [← vecMul_vecMul, h, zero_vecMul, vecMul_sub, vecMul_one, hv, sub_zero] at h1
      exact ⟨v ᵥ* k, (sub_eq_zero.1 h1.symm).symm⟩
    · rintro ⟨w, rfl⟩
      rw [vecMul_vecMul, hp, vecMul_zero]
  rw [← (Submodule.quotEquivOfEq _ _ hker).finrank_eq,
    (f.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_pi]

/-- Over a field a square-zero matrix has a contraction onto its homology. -/
theorem exists_contraction (M : Matrix ι ι K) (hM : M * M = 0) :
    ∃ (h : ℕ) (i : Matrix (Fin h) ι K) (p : Matrix ι (Fin h) K) (k : Matrix ι ι K),
      i * M = 0 ∧ M * p = 0 ∧ i * p = 1 ∧ p * i = 1 - M * k - k * M := by
  set d := M.vecMulLinear with hd
  have hdd : ∀ v, d (d v) = 0 := fun v => by
    rw [hd, vecMulLinear_apply, vecMulLinear_apply, vecMul_vecMul, hM, vecMul_zero]
  let S := (range d).submoduleOf (ker d)
  obtain ⟨b⟩ : Nonempty ((ker d ⧸ S) ≃ₗ[K] (Fin (Module.finrank K (ker d ⧸ S)) → K)) :=
    ⟨(Module.finBasis K _).equivFun⟩
  obtain ⟨σ, hσ⟩ := S.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective S))
  obtain ⟨t, ht⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨k₀, hk₀⟩ := LinearMap.exists_extend t
  have ht' : ∀ v, d (k₀ (d v)) = d v := fun v => by
    have h1 := LinearMap.congr_fun hk₀ ⟨d v, LinearMap.mem_range_self d v⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun ht ⟨d v, LinearMap.mem_range_self d v⟩)
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at h1
    rw [h1]
    exact h2
  -- the projection onto the cycles, the projection onto the homology, and the inclusion
  let z : (ι → K) →ₗ[K] ker d := (LinearMap.id - k₀ ∘ₗ d).codRestrict (ker d) fun v => by
    simp [ht']
  let P : (ι → K) →ₗ[K] (Fin (Module.finrank K (ker d ⧸ S)) → K) :=
    b.toLinearMap ∘ₗ S.mkQ ∘ₗ z
  let I : (Fin (Module.finrank K (ker d ⧸ S)) → K) →ₗ[K] (ι → K) :=
    (ker d).subtype ∘ₗ σ ∘ₗ b.symm.toLinearMap
  have hI : ∀ u, d (I u) = 0 := fun u => (σ (b.symm u)).2
  have hP : ∀ v, P (d v) = 0 := fun v => by
    have : z (d v) ∈ S := ⟨v, by simp [z, hdd]⟩
    simp [P, (Submodule.Quotient.mk_eq_zero S).2 this]
  have hPI : ∀ u, P (I u) = u := fun u => by
    have h1 : z (I u) = σ (b.symm u) := Subtype.ext (by simp [z, I])
    have h2 : S.mkQ (σ (b.symm u)) = b.symm u := LinearMap.congr_fun hσ _
    simp only [P, LinearMap.coe_comp, Function.comp_apply, h1, h2, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  -- the homotopy
  let J : (ι → K) →ₗ[K] (ι → K) := LinearMap.id - I ∘ₗ P
  let k₁ : (ι → K) →ₗ[K] (ι → K) := k₀ ∘ₗ (LinearMap.id - k₀ ∘ₗ d) ∘ₗ J
  have hJ : ∀ v, d (k₁ v) + k₁ (d v) = J v := fun v => by
    have e1 : d (J v) = d v := by simp [J, hI]
    have e2 : J (d v) = d v := by simp [J, hP]
    have hPJ : P (J v) = 0 := by simp [J, hPI]
    have hrange : z (J v) ∈ S := by
      rw [← Submodule.Quotient.mk_eq_zero]
      simpa [P] using hPJ
    obtain ⟨w, hw⟩ := hrange
    have hw' : d w = J v - k₀ (d (J v)) := hw
    have e3 : k₁ (d v) = k₀ (d v) := by simp [k₁, e2, hdd]
    have e4 : d (k₁ v) = J v - k₀ (d v) := by
      have : k₁ v = k₀ (J v - k₀ (d (J v))) := by simp [k₁]
      rw [this, ← hw', ht', hw', e1]
    rw [e3, e4, sub_add_cancel]
  have hMd : M = LinearMap.toMatrixRight' d :=
    (LinearMap.toMatrixRight'.apply_symm_apply M).symm
  refine ⟨_, LinearMap.toMatrixRight' I, LinearMap.toMatrixRight' P,
    LinearMap.toMatrixRight' k₁, ?_, ?_, ?_, ?_⟩
  · rw [hMd, ← LinearMap.toMatrixRight'_comp, show d ∘ₗ I = 0 from LinearMap.ext hI, map_zero]
  · rw [hMd, ← LinearMap.toMatrixRight'_comp, show P ∘ₗ d = 0 from LinearMap.ext hP, map_zero]
  · rw [← LinearMap.toMatrixRight'_comp, show P ∘ₗ I = LinearMap.id from LinearMap.ext hPI,
      LinearMap.toMatrixRight'_id]
  · rw [hMd, ← LinearMap.toMatrixRight'_id, ← LinearMap.toMatrixRight'_comp,
      ← LinearMap.toMatrixRight'_comp, ← LinearMap.toMatrixRight'_comp, ← map_sub, ← map_sub]
    refine congrArg _ (LinearMap.ext fun v => ?_)
    have h1 : d (k₁ v) + k₁ (d v) = v - I (P v) := hJ v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [sub_sub, add_comm (k₁ _), h1, sub_sub_cancel]

/-- **The Künneth formula for two factors.**  If the sign `ε` squares to one and anticommutes with
`A`, the homology of `A ⊗ 1 + ε ⊗ B` has the product of the dimensions. -/
theorem finrank_homology_kronecker (A ε : Matrix ι ι K) (B : Matrix κ κ K) (hA : A * A = 0)
    (hB : B * B = 0) (hε : ε * ε = 1) (hεA : ε * A = -(A * ε)) :
    Module.finrank K (ker (A ⊗ₖ (1 : Matrix κ κ K) + ε ⊗ₖ B).vecMulLinear ⧸
        (range (A ⊗ₖ (1 : Matrix κ κ K) + ε ⊗ₖ B).vecMulLinear).submoduleOf
          (ker (A ⊗ₖ (1 : Matrix κ κ K) + ε ⊗ₖ B).vecMulLinear)) =
      Module.finrank K (ker A.vecMulLinear ⧸
          (range A.vecMulLinear).submoduleOf (ker A.vecMulLinear)) *
        Module.finrank K (ker B.vecMulLinear ⧸
          (range B.vecMulLinear).submoduleOf (ker B.vecMulLinear)) := by
  obtain ⟨h₁, i, p, k, hi, hp, hip, hk⟩ := exists_contraction A hA
  obtain ⟨h₂, j, q, l, hj, hq, hjq, hl⟩ := exists_contraction B hB
  have e1 := finrank_homology_of_contraction A i p k hi hp hip hk
  have e2 := finrank_homology_of_contraction B j q l hj hq hjq hl
  have hBq : B * (q * j) = 0 := by rw [← Matrix.mul_assoc, hq, Matrix.zero_mul]
  have hqB : q * j * B = 0 := by rw [Matrix.mul_assoc, hj, Matrix.mul_zero]
  rw [e1, e2, ← Fintype.card_prod]
  refine finrank_homology_of_contraction _ (i ⊗ₖ j) (p ⊗ₖ q)
    (k ⊗ₖ (q * j) + ε ⊗ₖ l) ?_ ?_ ?_ ?_
  · simp [Matrix.mul_add, ← mul_kronecker_mul, hi, hj]
  · simp [Matrix.add_mul, ← mul_kronecker_mul, hp, hq]
  · simp [← mul_kronecker_mul, hip, hjq]
  · simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hBq, hqB, kronecker_zero, hε, hεA, add_zero]
    rw [hk, hl]
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, kronecker_apply, Matrix.neg_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy] <;> ring

/-- The dimension of the homology does not change when the index type is renamed. -/
theorem finrank_homology_submatrix (e : κ ≃ ι) (M : Matrix ι ι K) (hM : M * M = 0) :
    Module.finrank K (ker (M.submatrix e e).vecMulLinear ⧸
        (range (M.submatrix e e).vecMulLinear).submoduleOf (ker (M.submatrix e e).vecMulLinear)) =
      Module.finrank K (ker M.vecMulLinear ⧸
        (range M.vecMulLinear).submoduleOf (ker M.vecMulLinear)) := by
  obtain ⟨h, i, p, k, hi, hp, hip, hk⟩ := exists_contraction M hM
  rw [finrank_homology_of_contraction M i p k hi hp hip hk]
  refine finrank_homology_of_contraction _ (i.submatrix id e) (p.submatrix e id)
    (k.submatrix e e) ?_ ?_ ?_ ?_
  · rw [submatrix_mul_equiv, hi, submatrix_zero]; rfl
  · rw [submatrix_mul_equiv, hp, submatrix_zero]; rfl
  · rw [submatrix_mul_equiv, hip, submatrix_id_id]
  · rw [← submatrix_mul _ _ _ id _ Function.bijective_id, hk, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_sub, submatrix_sub]
    simp only [Pi.sub_apply, submatrix_one_equiv]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η] in
/-- **The Künneth formula for a finite family.**  On the product of the index types let `M` act
on one factor at a time, by `A i` times the signs `σ j` of the factors before `i`, where every
`A i` changes the sign `σ i`.  Then `M` squares to zero and the dimension of its homology is the
product of those of the `A i`. -/
theorem finrank_homology_pi {n : ℕ} {G : Fin n → Type*} [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (G i)] (A : ∀ i, Matrix (G i) (G i) K) (σ : ∀ i, G i → K)
    (hA : ∀ i, A i * A i = 0) (hσ : ∀ i x, σ i x * σ i x = 1)
    (hσA : ∀ i x y, A i x y ≠ 0 → σ i y = -σ i x) (M : Matrix (∀ i, G i) (∀ i, G i) K)
    (hM : ∀ x y, M x y = ∑ i, (∏ j ∈ Finset.Iio i, σ j (x j)) *
      if (∀ j, j ≠ i → x j = y j) then A i (x i) (y i) else 0) :
    M * M = 0 ∧
      Module.finrank K (ker M.vecMulLinear ⧸
          (range M.vecMulLinear).submoduleOf (ker M.vecMulLinear)) =
        ∏ i, Module.finrank K (ker (A i).vecMulLinear ⧸
          (range (A i).vecMulLinear).submoduleOf (ker (A i).vecMulLinear)) := by
  induction n with
  | zero =>
    have h0 : M = 0 := Matrix.ext fun x y => by simp [hM]
    refine ⟨by simp [h0], ?_⟩
    rw [finrank_homology_of_contraction M (1 : Matrix (∀ i, G i) (∀ i, G i) K) 1 0 (by simp [h0])
      (by simp [h0]) (by simp) (by simp [h0])]
    simp
  | succ n ih =>
    let B : Matrix (∀ i : Fin n, G i.succ) (∀ i : Fin n, G i.succ) K := Matrix.of fun x y =>
      ∑ i, (∏ j ∈ Finset.Iio i, σ j.succ (x j)) *
        if (∀ j, j ≠ i → x j = y j) then A i.succ (x i) (y i) else 0
    obtain ⟨hBB, hB⟩ := ih (fun i => A i.succ) (fun i => σ i.succ) (fun i => hA _) (fun i => hσ _)
      (fun i => hσA _) B fun _ _ => rfl
    set E : Matrix (G 0) (G 0) K := diagonal (σ 0) with hE
    have hEE : E * E = 1 := by simp [hE, hσ]
    have hEA : E * A 0 = -(A 0 * E) := by
      refine Matrix.ext fun x y => ?_
      rw [hE, diagonal_mul, Matrix.neg_apply, mul_diagonal]
      by_cases h : A 0 x y = 0
      · simp [h]
      · rw [hσA 0 x y h]; ring
    have hsplit : M.submatrix (Fin.consEquiv G) (Fin.consEquiv G) =
        A 0 ⊗ₖ (1 : Matrix (∀ i : Fin n, G i.succ) _ K) + E ⊗ₖ B := by
      refine Matrix.ext fun x y => ?_
      obtain ⟨x₀, x⟩ := x
      obtain ⟨y₀, y⟩ := y
      rw [submatrix_apply, hM, Fin.sum_univ_succ, Matrix.add_apply, kronecker_apply,
        kronecker_apply, hE, diagonal_apply, one_apply]
      simp only [Fin.consEquiv_apply, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ne_eq,
        not_true_eq_false, IsEmpty.forall_iff, true_and, Fin.succ_ne_zero, not_false_eq_true,
        forall_true_left, Fin.succ_inj, (Fin.succ_ne_zero _).symm]
      congr 1
      · have h0 : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext; simp
        by_cases h : x = y <;> simp [h, h0, ← funext_iff]
      · simp only [B, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hIio : Finset.Iio i.succ = insert 0 ((Finset.Iio i).map (Fin.succEmb n)) := by
          ext j
          cases j using Fin.cases <;> simp
        rw [hIio, Finset.prod_insert (by simp), Finset.prod_map]
        simp only [Fin.coe_succEmb, Fin.cons_succ, Fin.cons_zero]
        by_cases h : x₀ = y₀
        · simp only [h, if_true, true_and]
          split_ifs <;> ring
        · simp [h]
    have hsq : (A 0 ⊗ₖ (1 : Matrix (∀ i : Fin n, G i.succ) _ K) + E ⊗ₖ B) *
        (A 0 ⊗ₖ (1 : Matrix (∀ i : Fin n, G i.succ) _ K) + E ⊗ₖ B) = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
        Matrix.mul_one, hA, hBB, hEA, zero_kronecker, kronecker_zero, add_zero, zero_add]
      ext ⟨x, y⟩ ⟨x', y'⟩
      simp
    have hMM : M * M = 0 := by
      have h := hsq
      rw [← hsplit, submatrix_mul_equiv] at h
      refine Matrix.ext fun x y => ?_
      obtain ⟨u, rfl⟩ := (Fin.consEquiv G).surjective x
      obtain ⟨v, rfl⟩ := (Fin.consEquiv G).surjective y
      exact congrFun₂ h u v
    refine ⟨hMM, ?_⟩
    rw [← finrank_homology_submatrix (Fin.consEquiv G) M hMM, hsplit,
      finrank_homology_kronecker _ E B (hA 0) hBB hEE hEA, hB, Fin.prod_univ_succ]

end MatrixKunneth
