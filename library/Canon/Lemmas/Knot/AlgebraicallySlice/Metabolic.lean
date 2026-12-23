/-
Seifert matrices with Alexander polynomial one have a metaboliser.
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Int.Basic

/-!
# A metaboliser from a trivial Alexander polynomial

Let `V` be an integer matrix of size `2g` with `det (t V - Vᵀ) = t ^ g`.  At `t = 0` this says
that `V` is singular, so a primitive vector `x` has `V x = 0`, and `det (V - Vᵀ) = 1` makes
`xᵀ V` a primitive functional `f` with `f x = 0`.  In a basis that starts with `x` and a vector
on which `f` is `1` the determinant of the pencil is `t` times that of the remaining block, and
induction gives a basis in which all entries with two even indices vanish: the vectors of even
index span a direct summand of rank `g` on which the form is zero.

## Main results

* `Matrix.exists_even_block_eq_zero`: the metaboliser from the polynomial identity.
* `Matrix.exists_isCompl_finrank_eq_of_even_block_eq_zero`: the metaboliser as a submodule.
* `Matrix.exists_metaboliser_of_laurent_det_eq_one`: the same from
  `det (t^{1/2} S - t^{-1/2} Sᵀ) = 1`, which also makes the size even.
-/

open Polynomial

namespace Matrix

/-- A vector on which a functional takes the value `1` starts an integer basis whose other
members are killed by the functional. -/
theorem exists_unimodular_of_dotProduct_eq_one {m : ℕ} (f y : Fin (m + 1) → ℤ)
    (h : f ⬝ᵥ y = 1) :
    ∃ P : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ, IsUnit P.det ∧ (fun i => P i 0) = y ∧
      f ᵥ* P = Pi.single 0 1 := by
  set F : (Fin (m + 1) → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ f with hF
  have hFa : ∀ v, F v = f ⬝ᵥ v := fun v => rfl
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (m + 1))) (LinearMap.ker F)
  have hli : ∀ c : ℤ, ∀ v ∈ LinearMap.ker F, c • y + v = 0 → c = 0 := by
    intro c v hv hcv
    have := congrArg F hcv
    rw [map_add, map_smul, LinearMap.mem_ker.1 hv, map_zero, add_zero, hFa, h, smul_eq_mul,
      mul_one] at this
    exact this
  have hsp : ∀ z : Fin (m + 1) → ℤ, ∃ c : ℤ, z + c • y ∈ LinearMap.ker F := fun z =>
    ⟨-(F z), by rw [LinearMap.mem_ker, map_add, map_smul, hFa y, h, smul_eq_mul, mul_one,
      add_neg_cancel]⟩
  let B : Module.Basis (Fin (k + 1)) ℤ (Fin (m + 1) → ℤ) := Module.Basis.mkFinCons y b hli hsp
  have hk : k = m := by
    have := Fintype.card_congr (B.indexEquiv (Pi.basisFun ℤ (Fin (m + 1))))
    simpa using this
  subst hk
  refine ⟨(Pi.basisFun ℤ (Fin (k + 1))).toMatrix B, ?_, ?_, ?_⟩
  · exact Matrix.isUnit_det_of_left_inverse
      (Module.Basis.toMatrix_mul_toMatrix_flip B (Pi.basisFun ℤ (Fin (k + 1))))
  · funext i
    simp [Module.Basis.toMatrix_apply, B, Module.Basis.coe_mkFinCons]
  · funext j
    change f ⬝ᵥ (fun i => (Pi.basisFun ℤ (Fin (k + 1))).toMatrix B i j) = _
    have hB : (fun i => (Pi.basisFun ℤ (Fin (k + 1))).toMatrix B i j) = B j := by
      funext i
      simp [Module.Basis.toMatrix_apply]
    rw [hB]
    induction j using Fin.cases with
    | zero => simp [B, Module.Basis.coe_mkFinCons, h]
    | succ j =>
      have := LinearMap.mem_ker.1 (b j).2
      simpa [B, Module.Basis.coe_mkFinCons, hFa] using this

/-- A nonzero integer vector is a multiple of a vector with a functional of value `1` on it. -/
theorem exists_primitive_of_mulVec_eq_zero {n : ℕ} (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : V.det = 0) : ∃ x u : Fin n → ℤ, V *ᵥ x = 0 ∧ u ⬝ᵥ x = 1 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hV
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  obtain ⟨x, hx, hgcd⟩ := Finset.extract_gcd v ⟨i, Finset.mem_univ i⟩
  have hd : Finset.univ.gcd v ≠ 0 := fun h =>
    hi (Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i))
  have hxv : v = (Finset.univ.gcd v) • x := funext fun j => hx j (Finset.mem_univ j)
  obtain ⟨u, hu⟩ := Finset.gcd_eq_sum_mul Finset.univ x
  refine ⟨x, u, ?_, ?_⟩
  · rw [hxv, Matrix.mulVec_smul, smul_eq_zero] at hv
    exact hv.resolve_left hd
  · simp only [dotProduct]
    rw [← hgcd, hu]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A change of basis transforms the pencil by congruence, so keeps its determinant. -/
theorem det_pencil_congr {n : Type*} [Fintype n] [DecidableEq n] (V P : Matrix n n ℤ)
    (hP : IsUnit P.det) :
    ((X : ℤ[X]) • (Pᵀ * V * P).map C - (Pᵀ * V * P)ᵀ.map C).det =
      ((X : ℤ[X]) • V.map C - Vᵀ.map C).det := by
  have h2 : P.det * P.det = 1 := by
    rcases Int.isUnit_iff.1 hP with h | h <;> simp [h]
  have e : (X : ℤ[X]) • (Pᵀ * V * P).map C - (Pᵀ * V * P)ᵀ.map C =
      Pᵀ.map C * ((X : ℤ[X]) • V.map C - Vᵀ.map C) * P.map C := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.transpose_map, Matrix.det_transpose,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det, mul_right_comm, ← map_mul, h2, map_one, one_mul]

/-- **The metaboliser.**  If `det (t V - Vᵀ) = t ^ g` for a matrix `V` of size `2g`, then in some
integer basis every entry of `V` with two even indices is zero. -/
theorem exists_even_block_eq_zero : ∀ (g : ℕ) (V : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
    ((X : ℤ[X]) • V.map C - Vᵀ.map C).det = X ^ g →
      ∃ P : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ, IsUnit P.det ∧
        ∀ i j, Even i.val → Even j.val → (Pᵀ * V * P) i j = 0 := by
  intro g
  induction g with
  | zero => exact fun V _ => ⟨1, by simp, fun i => i.elim0⟩
  | succ g ih =>
    intro V hV
    -- the value at zero: a primitive vector in the kernel
    have h0 : V.det = 0 := by
      have h := congrArg (evalRingHom (0 : ℤ)) hV
      rw [RingHom.map_det] at h
      have e : (evalRingHom (0 : ℤ)).mapMatrix ((X : ℤ[X]) • V.map C - Vᵀ.map C) = -Vᵀ := by
        ext i j
        simp
      rw [e, Matrix.det_neg, Matrix.det_transpose] at h
      simpa using h
    obtain ⟨x, u, hx, hu⟩ := exists_primitive_of_mulVec_eq_zero V h0
    obtain ⟨P₁, hP₁, hP₁x, -⟩ := exists_unimodular_of_dotProduct_eq_one u x hu
    set V₁ := P₁ᵀ * V * P₁ with hV₁
    have hcol : ∀ i, V₁ i 0 = 0 := by
      intro i
      have key : ∀ k, (V * P₁) k 0 = 0 := fun k => by
        rw [Matrix.mul_apply]
        have h' := congrFun hx k
        simpa [Matrix.mulVec, dotProduct, ← hP₁x] using h'
      rw [hV₁, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [key k, mul_zero]
    have hV₁det : ((X : ℤ[X]) • V₁.map C - V₁ᵀ.map C).det = X ^ (g + 1) := by
      rw [hV₁, det_pencil_congr V P₁ hP₁, hV]
    -- the value at one: the first row is primitive
    have hone : (V₁ - V₁ᵀ).det = 1 := by
      have h := congrArg (evalRingHom (1 : ℤ)) hV₁det
      rw [RingHom.map_det] at h
      have e : (evalRingHom (1 : ℤ)).mapMatrix ((X : ℤ[X]) • V₁.map C - V₁ᵀ.map C) =
          V₁ - V₁ᵀ := by
        ext i j
        simp
      rw [e] at h
      simpa using h
    have hrow : (fun j => V₁ 0 (Fin.succ j)) ⬝ᵥ (fun j => (V₁ - V₁ᵀ)⁻¹ (Fin.succ j) 0) = 1 := by
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv (V₁ - V₁ᵀ) (by simp [hone])) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
      simpa [dotProduct, hcol] using h
    obtain ⟨Q, hQ, -, hQf⟩ := exists_unimodular_of_dotProduct_eq_one _ _ hrow
    let P₂ : Matrix (Fin (2 * g + 1 + 1)) (Fin (2 * g + 1 + 1)) ℤ :=
      Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (Q i))
    have hP₂ : P₂.det = Q.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · have e : P₂.submatrix Fin.succ Fin.succ = Q := by
          ext i j
          simp [P₂]
        rw [Fin.succAbove_zero, e]
        simp [P₂]
      · intro j _
        simp [P₂]
    set V₂ := P₂ᵀ * V₁ * P₂ with hV₂
    have hV₂det : ((X : ℤ[X]) • V₂.map C - V₂ᵀ.map C).det = X ^ (g + 1) := by
      rw [hV₂, det_pencil_congr V₁ P₂ (hP₂.symm ▸ hQ), hV₁det]
    have hcol₂ : ∀ i, V₂ i 0 = 0 := by
      intro i
      rw [hV₂, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      induction k using Fin.cases with
      | zero =>
        rw [Matrix.mul_apply, Finset.sum_eq_zero fun l _ => by rw [hcol l, mul_zero], zero_mul]
      | succ k => simp [P₂]
    have hrow₂ : ∀ j : Fin (2 * g + 1), V₂ 0 j.succ = if j = 0 then 1 else 0 := by
      intro j
      have e : V₂ 0 j.succ = ((fun k => V₁ 0 (Fin.succ k)) ᵥ* Q) j := by
        rw [hV₂, Matrix.mul_apply, Fin.sum_univ_succ]
        simp [P₂, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ, hcol]
      rw [e, hQf, Pi.single_apply]
    -- the remaining block
    let W : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ := V₂.submatrix (·.succ.succ) (·.succ.succ)
    have hW : ((X : ℤ[X]) • W.map C - Wᵀ.map C).det = X ^ g := by
      have key : ((X : ℤ[X]) • V₂.map C - V₂ᵀ.map C).det =
          X * ((X : ℤ[X]) • W.map C - Wᵀ.map C).det := by
        rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.succ 0)]
        · rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
          · have e : ((((X : ℤ[X]) • V₂.map C - V₂ᵀ.map C).submatrix (Fin.succ 0).succAbove
                Fin.succ).submatrix Fin.succ (Fin.succAbove 0)) =
                (X : ℤ[X]) • W.map C - Wᵀ.map C := by
              ext i j
              simp [W]
            have h01 : V₂ 0 1 = 1 := by simpa using hrow₂ 0
            rw [e]
            simp [hcol₂, h01]
          · intro j _ hj
            simp [hcol₂, hrow₂, hj]
          · simp
        · intro i _ hi
          induction i using Fin.cases with
          | zero => simp [hcol₂]
          | succ i =>
            have : i ≠ 0 := fun h => hi (by rw [h])
            simp [hcol₂, hrow₂, this]
        · simp
      have h := key.symm.trans hV₂det
      rw [pow_succ'] at h
      exact mul_left_cancel₀ X_ne_zero h
    obtain ⟨R, hR, hRz⟩ := ih W hW
    let P₃ : Matrix (Fin (2 * g + 1 + 1)) (Fin (2 * g + 1 + 1)) ℤ :=
      Matrix.of (Fin.cons (Fin.cons 1 0) (Fin.cons (Fin.cons 0 (Fin.cons 1 0))
        fun i => Fin.cons 0 (Fin.cons 0 (R i))))
    have hP₃ : P₃.det = R.det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · rw [add_zero, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
        · simp [P₃]
          congr 1
        · intro j _
          simp [P₃]
      · intro j _
        simp [P₃]
    refine ⟨P₁ * P₂ * P₃, ?_, ?_⟩
    · rw [Matrix.det_mul, Matrix.det_mul, hP₂, hP₃]
      exact (hP₁.mul hQ).mul hR
    · intro i j hi hj
      have e : (P₁ * P₂ * P₃)ᵀ * V * (P₁ * P₂ * P₃) = P₃ᵀ * V₂ * P₃ := by
        simp [hV₂, hV₁, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [e, Matrix.mul_assoc]
      have hone' : ¬ Even (Fin.val (Fin.succ (0 : Fin (2 * g + 1)))) := by simp
      induction j using Fin.cases with
      | zero =>
        -- the first column vanishes
        have h : ∀ l, (V₂ * P₃) l 0 = 0 := fun l => by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun m _ => ?_
          induction m using Fin.cases with
          | zero => rw [hcol₂ l, zero_mul]
          | succ m =>
            induction m using Fin.cases with
            | zero => simp [P₃]
            | succ m => simp [P₃]
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ => by rw [h l, mul_zero]
      | succ j =>
        induction j using Fin.cases with
        | zero => exact absurd hj hone'
        | succ j =>
          induction i using Fin.cases with
          | zero =>
            -- the first row is supported at the second column
            have h : (V₂ * P₃) 0 j.succ.succ = 0 := by
              rw [Matrix.mul_apply, Fin.sum_univ_succ]
              simp [P₃, hrow₂]
            rw [Matrix.mul_apply, Fin.sum_univ_succ, h]
            simp [P₃, Fin.sum_univ_succ]
          | succ i =>
            induction i using Fin.cases with
            | zero => exact absurd hi hone'
            | succ i =>
              have hz := hRz i j (by simpa [parity_simps] using hi) (by simpa [parity_simps] using hj)
              rw [Matrix.mul_assoc, Matrix.mul_apply] at hz
              rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
              simpa [P₃, W, Matrix.mul_apply, Fin.sum_univ_succ] using hz

/-- If `det (T S - T⁻¹ Sᵀ) = 1` over the Laurent polynomials, with `T` standing for `t^{1/2}`,
then the size of `S` is even and `S` has a metaboliser. -/
theorem exists_metaboliser_of_laurent_det_eq_one {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ)
    (h : ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • S.map LaurentPolynomial.C -
      (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • Sᵀ.map LaurentPolynomial.C).det = 1) :
    Even r ∧ ∃ P : Matrix (Fin r) (Fin r) ℤ, IsUnit P.det ∧
      ∀ i j, Even i.val → Even j.val → (Pᵀ * S * P) i j = 0 := by
  -- clear the negative powers
  have hpoly : expand ℤ 2 ((X : ℤ[X]) • S.map C - Sᵀ.map C).det = X ^ r := by
    apply Polynomial.toLaurent_injective
    rw [AlgHom.map_det, RingHom.map_det, map_pow, toLaurent_X]
    have hsmul : ∀ M : Matrix (Fin r) (Fin r) (LaurentPolynomial ℤ),
        ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • M).det =
          (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ r * M.det := fun M => by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [← mul_one ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ^ r), ← h, ← hsmul]
    congr 1
    ext i j : 2
    simp [Matrix.map_apply, toLaurent_X, sq, mul_sub, ← mul_assoc, ← LaurentPolynomial.T_add]
  obtain ⟨g, hg⟩ : Even r := by
    by_contra hodd
    have h1 := congrArg (Polynomial.eval (-1 : ℤ)) hpoly
    have h2 := congrArg (Polynomial.eval (1 : ℤ)) hpoly
    rw [expand_eval, eval_pow, eval_X] at h1 h2
    norm_num [(Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h1 h2
    omega
  refine ⟨⟨g, hg⟩, ?_⟩
  obtain rfl : r = 2 * g := by omega
  refine exists_even_block_eq_zero g S ?_
  apply expand_injective (R := ℤ) two_pos
  rw [hpoly, map_pow, expand_X, ← pow_mul]

/-- The vectors of even index of a unimodular basis span a direct summand of rank `g` of `ℤ ^ 2g`;
if the entries of `Pᵀ S P` with two even indices vanish, the form of `S` is zero on it. -/
theorem exists_isCompl_finrank_eq_of_even_block_eq_zero {g : ℕ}
    (S P : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (hP : IsUnit P.det)
    (h : ∀ i j, Even i.val → Even j.val → (Pᵀ * S * P) i j = 0) :
    ∃ N N' : Submodule ℤ (Fin (2 * g) → ℤ), IsCompl N N' ∧ Module.finrank ℤ N = g ∧
      ∀ x ∈ N, ∀ y ∈ N, x ⬝ᵥ S *ᵥ y = 0 := by
  classical
  let b := (Pi.basisFun ℤ (Fin (2 * g))).map
    (P.toLinearEquiv (Pi.basisFun ℤ (Fin (2 * g))) hP)
  let e : Fin g → Fin (2 * g) := fun i => ⟨2 * i.val, by omega⟩
  have hb : ∀ i, b i = P.col i := fun i => by
    simp [b, Matrix.toLinearEquiv, Matrix.toLin_eq_toLin']
  have hli : LinearIndependent ℤ (b ∘ e) := b.linearIndependent.comp e
    fun i j hij => Fin.ext (by simpa [e] using hij)
  refine ⟨Submodule.span ℤ (b '' Set.range e), Submodule.span ℤ (b '' (Set.range e)ᶜ),
    ⟨b.linearIndependent.disjoint_span_image disjoint_compl_right, ?_⟩, ?_, ?_⟩
  · rw [codisjoint_iff, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self,
      Set.image_univ, b.span_eq]
  · rw [← Set.range_comp, finrank_span_eq_card hli, Fintype.card_fin]
  · intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hx
        obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hy
        rw [hb, hb, ← h (e i) (e j) (even_two_mul _) (even_two_mul _), Matrix.mul_assoc,
          Matrix.mul_apply]
        rfl
      | zero => simp
      | add a c _ _ ha hc => rw [mulVec_add, dotProduct_add, ha, hc, add_zero]
      | smul t a _ ha => rw [mulVec_smul, dotProduct_smul, ha, smul_zero]
    | zero => simp
    | add a c _ _ ha hc => rw [add_dotProduct, ha, hc, add_zero]
    | smul t a _ ha => rw [smul_dotProduct, ha, smul_zero]

end Matrix
