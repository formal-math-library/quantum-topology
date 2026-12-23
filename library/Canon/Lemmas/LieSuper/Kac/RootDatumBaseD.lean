/-
Simple roots of the root data of `osp(2 | 2n)` and of `osp(2m | 2n)`.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumBase
import Canon.Lemmas.LieSuper.Kac.GramDet

/-!
# Bases of the root data of type `D`

A root datum whose roots are those of `osp(2m | 2n)` in coordinates
(`LieSuperalgebraB.SuperRootDatum.IsTypeD`) has a base (`LieSuperalgebraB.SuperRootDatum.IsBase`)
with the Gram matrix of the distinguished simple roots: `LieSuperalgebraB.gramC` for `m = 1`,
the case of `osp(2 | 2n)`, and `LieSuperalgebraB.gramD` for `m ≥ 2`.

## Main statements

* `LieSuperalgebraB.SuperRootDatum.IsTypeD.exists_isBase_one`: the base of `osp(2 | 2n)`.
* `LieSuperalgebraB.SuperRootDatum.IsTypeD.exists_isBase`: the base of `osp(2m | 2n)`, `m ≥ 2`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

variable {D : SuperRootDatum K V}

/-- A family of vectors whose Gram matrix is a non-zero multiple of an invertible matrix is
linearly independent. -/
theorem linearIndependent_of_gram {N : ℕ} {G : Matrix (Fin N) (Fin N) K} {s : K} (hs : s ≠ 0)
    (hG : G.det ≠ 0) {α : Fin N → V} (hgram : ∀ i j, D.form (α i) (α j) = s * G i j) :
    LinearIndependent K α := by
  refine linearIndependent_of_det_gram_ne_zero D.form ?_
  have h1 : (Matrix.of fun i j => D.form (α i) (α j)) = s • G := by
    ext i j
    rw [Matrix.of_apply, hgram, Matrix.smul_apply, smul_eq_mul]
  rw [h1, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hs) hG

variable [CharZero K] {m n : ℕ} {ε : Fin m → V} {δ : Fin n → V} {c : K}

/-- **The base of `osp(2 | 2n)`.**  A root datum with the roots of `osp(2 | 2n)`, `n ≥ 1`, has a
base with Gram matrix `gramC` whose first member is its only odd one. -/
theorem IsTypeD.exists_isBase_one {ε : Fin 1 → V} (h : D.IsTypeD 1 n ε δ c) (hn : 0 < n) :
    ∃ α : Fin (n + 1) → V, D.IsBase α (gramC K n) (parityAt (n + 1) 0) := by
  classical
  set D' : ZMod 2 → Set V := fun j => if j = 0 then D.even else D.odd with hD'
  have hD0 : D' 0 = D.even := if_pos rfl
  have hD1 : D' 1 = D.odd := if_neg (by decide)
  have hδε : ∀ k, D.form (δ k) (ε 0) = 0 := fun k => by rw [D.form_symm, h.form_ε_δ]
  have h0 : ∀ v, v ∈ D' 0 ↔
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
        ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k) := by
    intro v
    rw [hD0, h.mem_even_iff, exists_isSign_smul_add_smul_iff ε, exists_isSign_smul_add_smul_iff δ,
      exists_isSign_two_mul_smul_iff δ]
    constructor
    · rintro (⟨i, k, hik, -⟩ | h1)
      · exact absurd (Subsingleton.elim i k) hik
      · exact h1
    · exact Or.inr
  have h1 : ∀ v, v ∈ D' 1 ↔
      ∃ k, v = ε 0 + δ k ∨ v = ε 0 - δ k ∨ v = -ε 0 + δ k ∨ v = -ε 0 - δ k := by
    intro v
    rw [hD1, h.mem_odd_iff, exists_isSign_smul_add_smul_iff' ε δ, Fin.exists_fin_one]
  obtain ⟨α, hpar, hgram, hreach⟩ := exists_isReached_gramC n hn D.form c (ε 0) δ
    (by rw [h.form_ε, if_pos rfl]) h.form_δ (fun k => h.form_ε_δ 0 k) hδε D' h0 h1
  exact ⟨α, IsBase.of_isReached hD0 hD1 hpar h.ne_zero hgram
    (linearIndependent_of_gram h.ne_zero (det_gramC_ne_zero K hn) hgram) hreach⟩

/-- **The base of `osp(2m | 2n)`.**  A root datum with the roots of `osp(2m | 2n)`, `m ≥ 2`
and `n ≥ 1`, has a base with Gram matrix `gramD` whose member `n - 1` is its only odd one. -/
theorem IsTypeD.exists_isBase (h : D.IsTypeD m n ε δ c) (hm : 2 ≤ m) (hn : 0 < n) :
    ∃ α : Fin (n + m) → V, D.IsBase α (gramD K m n) (parityAt (n + m) (n - 1)) := by
  classical
  set D' : ZMod 2 → Set V := fun j => if j = 0 then D.even else D.odd with hD'
  have hD0 : D' 0 = D.even := if_pos rfl
  have hD1 : D' 1 = D.odd := if_neg (by decide)
  have hδε : ∀ k i, D.form (δ k) (ε i) = 0 := fun k i => by rw [D.form_symm, h.form_ε_δ]
  have h0 : ∀ v, v ∈ D' 0 ↔
      (∃ i j, i ≠ j ∧ (v = ε i + ε j ∨ v = ε i - ε j ∨ v = -ε i - ε j)) ∨
      (∃ k l, k ≠ l ∧ (v = δ k + δ l ∨ v = δ k - δ l ∨ v = -δ k - δ l)) ∨
        ∃ k, v = (2 : K) • δ k ∨ v = -((2 : K) • δ k) := by
    intro v
    rw [hD0, h.mem_even_iff]
    exact or_congr (exists_isSign_smul_add_smul_iff ε v)
      (or_congr (exists_isSign_smul_add_smul_iff δ v) (exists_isSign_two_mul_smul_iff δ v))
  have h1 : ∀ v, v ∈ D' 1 ↔
      ∃ i k, v = ε i + δ k ∨ v = ε i - δ k ∨ v = -ε i + δ k ∨ v = -ε i - δ k := by
    intro v
    rw [hD1, h.mem_odd_iff]
    exact exists_isSign_smul_add_smul_iff' ε δ v
  obtain ⟨α, hpar, hgram, hreach⟩ := exists_isReached_gramD m n hm hn D.form c ε δ
    h.form_ε h.form_δ h.form_ε_δ hδε D' h0 h1
  exact ⟨α, IsBase.of_isReached hD0 hD1 hpar h.ne_zero hgram
    (linearIndependent_of_gram h.ne_zero (det_gramD_ne_zero K hm hn) hgram) hreach⟩

end SuperRootDatum

end LieSuperalgebraB
