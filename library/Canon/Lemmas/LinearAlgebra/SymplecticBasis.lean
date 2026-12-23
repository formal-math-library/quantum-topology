/-
Symplectic bases of nondegenerate alternating forms and the square of the pair sum.
-/
import Canon.Lemmas.LinearAlgebra.SymplecticPairs
import Canon.Lemmas.Matrix.PairSum
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-!
# Symplectic bases

A nondegenerate alternating bilinear form on a finite dimensional vector space has a basis
`e 0, e 1, …` in which it is the standard form of consecutive pairs, `ω (e (2 k), e (2 k + 1)) = 1`.
Consequently the square of the pair sum of an invertible alternating matrix is a positive multiple
of its determinant.

## Main results

* `Matrix.pairsMatrix`: the matrix of consecutive pairs.
* `LinearMap.exists_symplectic_family`: existence of a symplectic basis.
* `Matrix.exists_transpose_mul_mul_eq_pairsMatrix`: the statement for matrices.
* `Matrix.pairSum_pairsMatrix_pos`: the pair sum of the matrix of consecutive pairs is positive.
* `Matrix.pairSum_sq_eq_det_mul`: `pairSum A ^ 2 = det A * pairSum (pairsMatrix n) ^ 2`.
-/

open Module Matrix Equiv Function

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The matrix with the entry `1` at `(2 k, 2 k + 1)`, the entry `-1` at `(2 k + 1, 2 k)` and `0`
elsewhere. -/
def pairsMatrix (R : Type*) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0

theorem pairsMatrix_apply {n : ℕ} (i j : Fin n) :
    pairsMatrix R n i j = if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
      else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0 := rfl

theorem pairsMatrix_swap {n : ℕ} (i j : Fin n) :
    pairsMatrix R n j i = -pairsMatrix R n i j := by
  simp only [pairsMatrix_apply]
  split_ifs <;> first | simp | omega

/-- In each row of the matrix of consecutive pairs only one entry is nonzero. -/
theorem pairsMatrix_ne_zero_unique {n : ℕ} {i j k : Fin n} (hj : pairsMatrix R n i j ≠ 0)
    (hk : pairsMatrix R n i k ≠ 0) : j = k := by
  simp only [pairsMatrix_apply] at hj hk
  split_ifs at hj hk <;>
    first
    | exact absurd rfl hj
    | exact absurd rfl hk
    | exact Fin.ext (by omega)

theorem pairsMatrix_mul_self_of_ne_zero {n : ℕ} {i j : Fin n}
    (h : pairsMatrix R n i j ≠ 0) : pairsMatrix R n i j * pairsMatrix R n i j = 1 := by
  simp only [pairsMatrix_apply] at h ⊢
  split_ifs at h ⊢ <;> first | exact absurd rfl h | simp

end Matrix

namespace LinearMap

variable {K : Type*} [Field K]

/-- A finite dimensional space with a nondegenerate alternating form has a symplectic basis. -/
theorem exists_symplectic_family {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ω : V →ₗ[K] V →ₗ[K] K) (halt : ∀ v, ω v v = 0)
    (hnd : ∀ v, (∀ w, ω v w = 0) → v = 0) :
    Even (finrank K V) ∧ ∃ b : Basis (Fin (finrank K V)) K V,
      ∀ i j, ω (b i) (b j) = Matrix.pairsMatrix K _ i j := by
  suffices H : ∀ n : ℕ, ∀ (W : Submodule K V), finrank K W = n →
      (∀ v ∈ W, (∀ w ∈ W, ω v w = 0) → v = 0) →
      Even n ∧ ∃ e : Fin n → V, (∀ i, e i ∈ W) ∧
        ∀ i j, ω (e i) (e j) = Matrix.pairsMatrix K n i j by
    obtain ⟨hev, e, -, he⟩ := H _ ⊤ (finrank_top K V)
      fun v _ h => hnd v fun w => h w Submodule.mem_top
    refine ⟨hev, ?_⟩
    have hli : LinearIndependent K e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      obtain ⟨j, hij⟩ : ∃ j, Matrix.pairsMatrix K (finrank K V) i j ≠ 0 := by
        obtain ⟨t, ht⟩ := hev
        rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h | h
        · exact ⟨⟨i + 1, by omega⟩, by simp [Matrix.pairsMatrix_apply, h]⟩
        · refine ⟨⟨i - 1, by omega⟩, ?_⟩
          rw [Matrix.pairsMatrix_apply, if_neg (by simp only [h]; simp),
            if_pos (by constructor <;> simp only <;> omega)]
          exact neg_ne_zero.2 one_ne_zero
      have h0 : ω (∑ k, c k • e k) (e j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        he] at h0
      rw [Finset.sum_eq_single i] at h0
      · exact (mul_eq_zero.1 h0).resolve_right hij
      · intro k _ hk
        rw [mul_eq_zero]
        refine Or.inr (not_not.1 fun hkj => hk ?_)
        refine Matrix.pairsMatrix_ne_zero_unique (R := K) (i := j) ?_ ?_
        · rwa [Matrix.pairsMatrix_swap, neg_ne_zero]
        · rwa [Matrix.pairsMatrix_swap, neg_ne_zero]
      · simp
    refine ⟨Basis.mk hli ?_, fun i j => by rw [Basis.coe_mk]; exact he i j⟩
    exact (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW hWnd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Even.zero, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have hW0 : W ≠ ⊥ := by
      rintro rfl
      simp at hW
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    obtain ⟨w₀, hw₀, hvw₀⟩ : ∃ w ∈ W, ω v w ≠ 0 := by
      by_contra! h
      exact hv0 (hWnd v hv h)
    set w : V := (ω v w₀)⁻¹ • w₀ with hwdef
    have hw : w ∈ W := W.smul_mem _ hw₀
    have hvw : ω v w = 1 := by simp [hwdef, hvw₀]
    have hanti : ∀ x y, ω x y = -ω y x := fun x y => by
      have h := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
    have hwv : ω w v = -1 := by rw [hanti, hvw]
    -- the orthogonal of the pair inside `W`
    set φ : W →ₗ[K] (Fin 2 → K) :=
      LinearMap.pi ![(ω v).comp W.subtype, (ω w).comp W.subtype] with hφ
    have hφ0 : ∀ x : W, φ x 0 = ω v x := fun x => rfl
    have hφ1 : ∀ x : W, φ x 1 = ω w x := fun x => rfl
    have hsurj : Surjective φ := fun z => ⟨z 0 • ⟨w, hw⟩ - z 1 • ⟨v, hv⟩, by
      funext k
      fin_cases k
      · simp [hφ0, hvw, halt]
      · simp [hφ1, hwv, halt]⟩
    set W' : Submodule K V := (LinearMap.ker φ).map W.subtype with hW'
    have hmem : ∀ x, x ∈ W' ↔ x ∈ W ∧ ω v x = 0 ∧ ω w x = 0 := by
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
        exact ⟨y.2, congrFun hy 0, congrFun hy 1⟩
      · rintro ⟨hx, h1, h2⟩
        refine ⟨⟨x, hx⟩, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        funext k
        fin_cases k
        · simpa [hφ0] using h1
        · simpa [hφ1] using h2
    have hdim : finrank K W' + 2 = n := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h
      rw [hW', Submodule.finrank_map_subtype_eq]
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨hev, e, heW, he⟩ := ih m (by omega) W' (by omega) fun x hx h => by
      obtain ⟨hxW, hxv, hxw⟩ := (hmem x).1 hx
      refine hWnd x hxW fun y hy => ?_
      have hy' : y - ω v y • w + ω w y • v ∈ W' := (hmem _).2
        ⟨W.add_mem (W.sub_mem hy (W.smul_mem _ hw)) (W.smul_mem _ hv),
          by simp [hvw, halt], by simp [hwv, halt]⟩
      have h1 := h _ hy'
      simpa [hanti x v, hanti x w, hxv, hxw] using h1
    refine ⟨(Nat.even_add).2 (iff_of_true hev (by decide)), Fin.cons v (Fin.cons w e), ?_, ?_⟩
    · intro i
      refine Fin.cases hv (fun k => ?_) i
      refine Fin.cases ?_ (fun l => ?_) k
      · simpa using hw
      · simpa using ((hmem _).1 (heW l)).1
    · have hev' : ∀ l, ω v (e l) = 0 := fun l => ((hmem _).1 (heW l)).2.1
      have hew' : ∀ l, ω w (e l) = 0 := fun l => ((hmem _).1 (heW l)).2.2
      have hshift : ∀ l l' : Fin m, Matrix.pairsMatrix K (m + 2) l.succ.succ l'.succ.succ =
          Matrix.pairsMatrix K m l l' := by
        intro l l'
        simp only [Matrix.pairsMatrix_apply, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      intro i j
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) i <;>
        refine Fin.cases ?_ (fun k' => Fin.cases ?_ (fun l' => ?_) k') j <;>
        simp [Matrix.pairsMatrix_apply, hvw, hwv, halt, hev', hew', he, hanti _ v, hanti _ w]
      all_goals split_ifs <;> first | rfl | omega

end LinearMap

namespace Matrix

/-- An invertible alternating matrix over a field is congruent to the matrix of consecutive
pairs. -/
theorem exists_transpose_mul_mul_eq_pairsMatrix {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hA : ∀ v, v ⬝ᵥ A *ᵥ v = 0) (hdet : A.det ≠ 0) :
    Even n ∧ ∃ P : Matrix (Fin n) (Fin n) K, Pᵀ * A * P = pairsMatrix K n ∧ P.det ≠ 0 := by
  let ω : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K := Matrix.toLinearMap₂' K A
  have hω : ∀ v w, ω v w = v ⬝ᵥ A *ᵥ w := fun v w => Matrix.toLinearMap₂'_apply' A v w
  obtain ⟨hev, b, hb⟩ := LinearMap.exists_symplectic_family ω (fun v => by rw [hω]; exact hA v)
    fun v h => by
      by_contra hv
      refine hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨v, hv, ?_⟩)
      funext i
      have := h (Pi.single i 1)
      rw [hω, dotProduct_mulVec] at this
      simpa using this
  have hn : finrank K (Fin n → K) = n := finrank_fin_fun K
  refine ⟨hn ▸ hev, Matrix.of fun r i => b (Fin.cast hn.symm i) r, ?_, ?_⟩
  · ext i j
    have h := hb (Fin.cast hn.symm i) (Fin.cast hn.symm j)
    rw [hω] at h
    have e : pairsMatrix K _ (Fin.cast hn.symm i) (Fin.cast hn.symm j) = pairsMatrix K n i j := by
      simp [pairsMatrix_apply]
    rw [← e, ← h]
    simp only [Matrix.mul_apply, dotProduct, mulVec, transpose_apply, of_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  · have hli := b.linearIndependent.comp _ (Fin.cast_injective hn.symm)
    intro h0
    rw [← Matrix.det_transpose] at h0
    obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    refine hc (funext (Fintype.linearIndependent_iff.1 hli c ?_))
    funext r
    have := congrFun hc0 r
    simpa [vecMul, dotProduct] using this

variable {n : ℕ}

/-- Every term of the pair sum of the matrix of consecutive pairs is `0` or `1`. -/
theorem term_pairsMatrix_nonneg (σ : Perm (Fin n)) (hn : Even n) :
    0 ≤ ((Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin (n / 2), pairsMatrix ℝ n (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) := by
  obtain ⟨m, hm⟩ := hn
  obtain rfl : n = 2 * m := by omega
  by_cases hz : ∏ i : Fin (2 * m / 2),
      pairsMatrix ℝ (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) = 0
  · rw [hz, mul_zero]
  set ε : Fin (2 * m / 2) → ℝ := fun i =>
    pairsMatrix ℝ (2 * m) (σ ⟨2 * i, by omega⟩) (σ ⟨2 * i + 1, by omega⟩) with hε
  have hne : ∀ i, ε i ≠ 0 := fun i h => hz (Finset.prod_eq_zero (Finset.mem_univ i) h)
  set d : Fin (2 * m) → ℝ := fun a =>
    if (a : ℕ) % 2 = 0 then 1 else ε ⟨a / 2, by omega⟩ with hd
  have hE : ∀ k : Fin (2 * m / 2), 2 * (k : ℕ) < 2 * m := fun k => by omega
  have hO : ∀ k : Fin (2 * m / 2), 2 * (k : ℕ) + 1 < 2 * m := fun k => by omega
  set T : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
    Matrix.of fun r a => if r = σ a then d a else 0 with hT
  have hTm : ∀ a b, (Tᵀ * pairsMatrix ℝ (2 * m) * T) a b =
      d a * pairsMatrix ℝ (2 * m) (σ a) (σ b) * d b := by
    intro a b
    simp [Matrix.mul_apply, hT, Finset.sum_ite_eq', ite_mul, mul_ite]
  have hpres : Tᵀ * pairsMatrix ℝ (2 * m) * T = pairsMatrix ℝ (2 * m) := by
    ext a b
    rw [hTm]
    rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha | ha
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m / 2), a = ⟨2 * i, hE i⟩ :=
        ⟨⟨a / 2, by omega⟩, Fin.ext (by simp only; omega)⟩
      by_cases hb : b = ⟨2 * i + 1, by omega⟩
      · subst hb
        have e1 : d ⟨2 * i + 1, by omega⟩ = ε i := by
          rw [hd]
          simp only
          rw [if_neg (by omega)]
          congr 1
          exact Fin.ext (by simp only; omega)
        rw [e1]
        simp only [hd, if_pos ha, one_mul]
        rw [pairsMatrix_mul_self_of_ne_zero (hne i), pairsMatrix_apply,
          if_pos ⟨ha, rfl⟩]
      · have h0 : pairsMatrix ℝ (2 * m) (σ ⟨2 * i, by omega⟩) (σ b) = 0 := not_not.1 fun h =>
          hb (σ.injective (pairsMatrix_ne_zero_unique h (hne i)))
        have h1 : pairsMatrix ℝ (2 * m) ⟨2 * i, by omega⟩ b = 0 := by
          rw [pairsMatrix_apply, if_neg, if_neg]
          · simp only; omega
          · rintro ⟨-, h⟩
            exact hb (Fin.ext h)
        rw [h0, h1, mul_zero, zero_mul]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * m / 2), a = ⟨2 * i + 1, hO i⟩ :=
        ⟨⟨a / 2, by omega⟩, Fin.ext (by simp only; omega)⟩
      by_cases hb : b = ⟨2 * i, by omega⟩
      · subst hb
        have e1 : d ⟨2 * i + 1, by omega⟩ = ε i := by
          rw [hd]
          simp only
          rw [if_neg (by omega)]
          congr 1
          exact Fin.ext (by simp only; omega)
        rw [e1]
        have h2 : (2 * (i : ℕ)) % 2 = 0 := by omega
        simp only [hd, if_pos h2, mul_one]
        have h3 : pairsMatrix ℝ (2 * m) ⟨2 * i + 1, hO i⟩ ⟨2 * i, hE i⟩ = -1 := by
          rw [pairsMatrix_apply, if_neg (by simp only; omega), if_pos ⟨h2, rfl⟩]
        rw [h3, pairsMatrix_swap (σ ⟨2 * i, hE i⟩), mul_neg,
          show pairsMatrix ℝ (2 * m) (σ ⟨2 * i, hE i⟩) (σ ⟨2 * i + 1, hO i⟩) = ε i from rfl,
          neg_inj]
        exact pairsMatrix_mul_self_of_ne_zero (hne i)
      · have h0 : pairsMatrix ℝ (2 * m) (σ ⟨2 * i + 1, by omega⟩) (σ b) = 0 := not_not.1 fun h =>
          hb (σ.injective (pairsMatrix_ne_zero_unique h (by
            rw [pairsMatrix_swap, neg_ne_zero]; exact hne i)))
        have h1 : pairsMatrix ℝ (2 * m) ⟨2 * i + 1, by omega⟩ b = 0 := by
          rw [pairsMatrix_apply, if_neg, if_neg]
          · rintro ⟨-, h⟩
            exact hb (Fin.ext (by simp only at h ⊢; omega))
          · simp only; omega
        rw [h0, h1, mul_zero, zero_mul]
  have hdetT : T.det = 1 := det_eq_one_of_transpose_mul_pairs_mul T hpres
  have hperm : T = Equiv.Perm.permMatrix ℝ σ.symm * Matrix.diagonal d := by
    ext r a
    rw [Matrix.mul_diagonal]
    simp only [hT, of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, ite_mul,
      one_mul, zero_mul]
  rw [hperm, det_mul, det_permutation, det_diagonal, Perm.sign_symm] at hdetT
  have hprod : ∏ a, d a = ∏ i, ε i := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun a : Fin (2 * m) => (a : ℕ) % 2 = 0,
      Finset.prod_eq_one (s := Finset.filter _ _) fun a ha => by
        simp [hd, (Finset.mem_filter.1 ha).2], one_mul]
    refine Finset.prod_nbij' (fun a => ⟨a / 2, by omega⟩)
      (fun i => ⟨2 * i + 1, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · simp
    · intro i _; simp
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Fin.ext (by simp only; omega)
    · intro i _; exact Fin.ext (by simp only; omega)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [hd, ha]
  rw [hprod] at hdetT
  show 0 ≤ _ * ∏ i, ε i
  rw [hdetT]
  exact zero_le_one

/-- The pair sum of the matrix of consecutive pairs of even size is positive. -/
theorem pairSum_pairsMatrix_pos (hn : Even n) : 0 < pairSum (pairsMatrix ℝ n) := by
  refine Finset.sum_pos' (fun σ _ => term_pairsMatrix_nonneg σ hn) ⟨1, Finset.mem_univ _, ?_⟩
  rw [Perm.sign_one, Finset.prod_eq_one fun i _ => by simp [pairsMatrix_apply]]
  simp

/-- The determinant of the matrix of consecutive pairs is `1`. -/
theorem det_pairsMatrix (m : ℕ) : (pairsMatrix ℝ (2 * m)).det = 1 :=
  det_eq_one_of_transpose_mul_pairs_mul _ (by
    show (pairsMatrix ℝ (2 * m))ᵀ * pairsMatrix ℝ (2 * m) * pairsMatrix ℝ (2 * m) =
      pairsMatrix ℝ (2 * m)
    have h : (pairsMatrix ℝ (2 * m))ᵀ * pairsMatrix ℝ (2 * m) = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      rcases eq_or_ne a b with rfl | hab
      · obtain ⟨c, hc⟩ : ∃ c, pairsMatrix ℝ (2 * m) c a ≠ 0 := by
          rcases Nat.mod_two_eq_zero_or_one (a : ℕ) with ha | ha
          · refine ⟨⟨a + 1, by omega⟩, ?_⟩
            rw [pairsMatrix_swap, neg_ne_zero, pairsMatrix_apply, if_pos ⟨ha, rfl⟩]
            exact one_ne_zero
          · refine ⟨⟨a - 1, by omega⟩, ?_⟩
            rw [pairsMatrix_apply, if_pos (by constructor <;> simp only <;> omega)]
            exact one_ne_zero
        rw [Finset.sum_eq_single c, transpose_apply, pairsMatrix_mul_self_of_ne_zero hc,
          one_apply_eq]
        · intro d _ hd
          refine mul_eq_zero_of_right _ (not_not.1 fun h => hd ?_)
          refine pairsMatrix_ne_zero_unique (R := ℝ) (i := a) ?_ ?_ <;>
            rw [pairsMatrix_swap, neg_ne_zero] <;> assumption
        · simp
      · rw [one_apply_ne hab]
        refine Finset.sum_eq_zero fun c _ => not_not.1 fun h => hab ?_
        obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
        exact pairsMatrix_ne_zero_unique h1 h2
    rw [h, Matrix.one_mul])

/-- The square of the pair sum of an invertible alternating real matrix is its determinant times
the square of the pair sum of the matrix of consecutive pairs. -/
theorem pairSum_sq_eq_det_mul (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ v, v ⬝ᵥ A *ᵥ v = 0)
    (hdet : A.det ≠ 0) : pairSum A ^ 2 = A.det * pairSum (pairsMatrix ℝ n) ^ 2 := by
  obtain ⟨hev, P, hP, hP0⟩ := exists_transpose_mul_mul_eq_pairsMatrix A hA hdet
  have h1 : pairSum (pairsMatrix ℝ n) = P.det * pairSum A := by
    rw [← hP, pairSum_transpose_mul_mul hev]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by obtain ⟨t, rfl⟩ := hev; omega⟩
  have h2 : P.det * A.det * P.det = 1 := by
    rw [← det_pairsMatrix m, ← hP, det_mul, det_mul, det_transpose]
  rw [h1]
  linear_combination (-(pairSum A) ^ 2) * h2

end Matrix
