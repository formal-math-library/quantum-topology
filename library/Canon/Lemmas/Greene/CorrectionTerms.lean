/-
The changemaker obstruction from an interface of correction terms.
-/
import Canon.Lemmas.Greene.EmbeddingEquality
import Canon.Lemmas.Greene.ShortCharacteristic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Qify

/-!
# The changemaker obstruction from correction terms

Let `σ` be a primitive vector of norm `p` in the cubic lattice `ℤ^(n+1)` and let `w` be `n`
vectors orthogonal to it with Gram determinant `p`.  The characteristic covectors of the lattice
of `w` are the pairings with the vectors all of whose entries are odd, and the class of such a
covector is that of the pairing with `σ` modulo `2 p`.  If for `2 i ≤ p` the greatest shift
`(n - ξ G⁻¹ ξ) / 4` in the class of `p + 2 i` is `((2 i - p)² / p - 1) / 4 - 2 V i`, which is what
the surgery formula and sharpness say, then the least norm of a characteristic vector of the class
is `n + 1 + 8 V i`.  For decreasing `V` this makes `σ` a changemaker up to order and signs.

## Main results

* `Greene.exists_odd_dotProduct_eq`: characteristic covectors of `perp σ` extend.
* `Greene.dotProduct_gram_inv_mulVec`: the square of a restricted covector.
* `Greene.isLeast_norm_of_isGreatest_shift`: the least norm in a class.
* `Greene.exists_isChangemaker_of_correctionTerms`: the obstruction.
-/

open Finset Matrix

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- A characteristic covector of the complement of a primitive vector is the pairing with a
vector all of whose entries are odd. -/
theorem exists_odd_dotProduct_eq {a : Fin (n + 1) → ℤ} (ha : a ⬝ᵥ σ = 1)
    (ξ : perp σ →ₗ[ℤ] ℤ) (hξ : ∀ x, Even (ξ x + perpForm σ x x)) :
    ∃ c : Fin (n + 1) → ℤ, (∀ i, Odd (c i)) ∧ ∀ x : perp σ, c ⬝ᵥ (x : Fin (n + 1) → ℤ) = ξ x := by
  classical
  let e : Fin (n + 1) → perp σ := fun i =>
    ⟨Pi.single i 1 - σ i • a, by
      rw [mem_perp, sub_dotProduct, smul_dotProduct, ha]
      simp⟩
  refine ⟨fun i => ξ (e i) + (a ⬝ᵥ a) * σ i, fun i => ?_, fun x => ?_⟩
  · obtain ⟨k, hk⟩ := hξ (e i)
    obtain ⟨l, hl⟩ := Int.even_mul_succ_self (σ i)
    have he : perpForm σ (e i) (e i) = 1 - 2 * (σ i * a i) + σ i * σ i * (a ⬝ᵥ a) := by
      rw [perpForm_apply]
      simp only [e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        single_dotProduct, dotProduct_single, Pi.sub_apply, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul, one_mul, mul_one]
      ring
    rw [he] at hk
    refine ⟨k + σ i * a i - 1 - (a ⬝ᵥ a) * l + (a ⬝ᵥ a) * σ i, ?_⟩
    linear_combination hk - (a ⬝ᵥ a) * hl
  · have hx : (x : Fin (n + 1) → ℤ) ⬝ᵥ σ = 0 := x.2
    have hsum : ∑ i, (x : Fin (n + 1) → ℤ) i • e i = x := Subtype.ext <| by
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, e, smul_sub,
        sum_sub_distrib, smul_smul, ← sum_smul]
      rw [show ∑ i, (x : Fin (n + 1) → ℤ) i * σ i = 0 from hx, zero_smul, sub_zero]
      exact (pi_eq_sum_univ' (x : Fin (n + 1) → ℤ)).symm
    rw [dotProduct_comm]
    simp only [dotProduct, mul_add, sum_add_distrib]
    have h2 : ∑ i, (x : Fin (n + 1) → ℤ) i * ((a ⬝ᵥ a) * σ i) = 0 := by
      rw [sum_congr rfl fun i _ => show _ = (a ⬝ᵥ a) * ((x : Fin (n + 1) → ℤ) i * σ i) by ring,
        ← mul_sum, show ∑ i, (x : Fin (n + 1) → ℤ) i * σ i = 0 from hx, mul_zero]
    conv_rhs => rw [← hsum, map_sum]
    simp only [dotProduct] at h2
    simp [h2]

/-- The square, for the inverse Gram matrix, of the pairings of `c` with the vectors `w`. -/
noncomputable def restrictedSquare (w : Fin n → perp σ) (c : Fin (n + 1) → ℤ) : ℚ :=
  (fun j => ((c ⬝ᵥ (w j : Fin (n + 1) → ℤ) : ℤ) : ℚ)) ⬝ᵥ
    ((Matrix.of fun i j => perpForm σ (w i) (w j)).map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
      fun j => ((c ⬝ᵥ (w j : Fin (n + 1) → ℤ) : ℤ) : ℚ)

/-- The restricted square is the norm less the square of the component along `σ`. -/
theorem dotProduct_gram_inv_mulVec {w : Fin n → perp σ}
    (hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ) (hσ : σ ⬝ᵥ σ ≠ 0)
    (c : Fin (n + 1) → ℤ) :
    restrictedSquare w c =
      ((c ⬝ᵥ c : ℤ) : ℚ) - ((c ⬝ᵥ σ : ℤ) : ℚ) ^ 2 / ((σ ⬝ᵥ σ : ℤ) : ℚ) := by
  let v : Fin n → Fin (n + 1) → ℤ := fun i => w i
  have hv : ∀ i, v i ⬝ᵥ σ = 0 := fun i => (w i).2
  set G := ((Matrix.of fun i j => perpForm σ (w i) (w j)).map (Int.cast : ℤ → ℚ)) with hG
  have hcast : ∀ (A : Matrix (Fin n) (Fin n) ℤ), (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) :=
    fun A => (Int.cast_det A).symm
  have hGdet : IsUnit G.det := by
    rw [hG, hcast, hdet, isUnit_iff_ne_zero]
    exact_mod_cast hσ
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := (augmentedMatrix σ v).map Int.cast
  have hA : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    simp only [A, ← Int.cast_det, ne_eq, Int.cast_eq_zero]
    intro h
    have := det_augmentedMatrix_sq hv
    rw [h, show (Matrix.of fun i j => v i ⬝ᵥ v j).det = σ ⬝ᵥ σ from hdet] at this
    exact hσ (mul_self_eq_zero.1 (by linarith [this]))
  let cq : Fin (n + 1) → ℚ := fun i => c i
  let y := cq ᵥ* A⁻¹
  have hy : y ᵥ* A = cq := by simp [y, vecMul_vecMul, nonsing_inv_mul A hA]
  -- the pairings of `c` with the rows in terms of the coordinates
  have hr : ∀ l, cq ⬝ᵥ A l = ∑ m, y m * (A m ⬝ᵥ A l) := fun l => by
    conv_lhs => rw [← hy]
    simp only [dotProduct, vecMul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by ring
  have hA0 : ∀ j : Fin n, A 0 ⬝ᵥ A j.succ = 0 := fun j => by
    have h := hv j
    simp only [A, augmentedMatrix, dotProduct, Matrix.map_apply, of_apply,
      Fin.cons_zero, Fin.cons_succ] at h ⊢
    rw [← Int.cast_zero, ← h]
    push_cast
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hA00 : A 0 ⬝ᵥ A 0 = ((σ ⬝ᵥ σ : ℤ) : ℚ) := by
    simp [A, augmentedMatrix, dotProduct]
  have hAG : ∀ i j : Fin n, A i.succ ⬝ᵥ A j.succ = G i j := fun i j => by
    simp [A, G, augmentedMatrix, dotProduct, perpForm_apply, v]
  have hs : ((c ⬝ᵥ σ : ℤ) : ℚ) = y 0 * ((σ ⬝ᵥ σ : ℤ) : ℚ) := by
    have h := hr 0
    rw [Fin.sum_univ_succ, sum_eq_zero (fun j _ => ?_), add_zero, hA00] at h
    · rw [← h]; simp [cq, A, augmentedMatrix, dotProduct]
    · rw [dotProduct_comm, hA0 j, mul_zero]
  let z : Fin n → ℚ := fun j => y j.succ
  have hξ : (fun j => ((c ⬝ᵥ (w j : Fin (n + 1) → ℤ) : ℤ) : ℚ)) = G *ᵥ z := by
    funext j
    have h := hr j.succ
    rw [Fin.sum_univ_succ, hA0 j, mul_zero, zero_add] at h
    calc ((c ⬝ᵥ (w j : Fin (n + 1) → ℤ) : ℤ) : ℚ) = cq ⬝ᵥ A j.succ := by
          simp [cq, A, augmentedMatrix, dotProduct, v]
      _ = _ := by
          rw [h, mulVec, dotProduct]
          exact sum_congr rfl fun i _ => by rw [dotProduct_comm, hAG]; ring
  have hcc : ((c ⬝ᵥ c : ℤ) : ℚ) = y 0 ^ 2 * ((σ ⬝ᵥ σ : ℤ) : ℚ) +
      (G *ᵥ z) ⬝ᵥ z := by
    have h : ((c ⬝ᵥ c : ℤ) : ℚ) = ∑ l, y l * (cq ⬝ᵥ A l) := by
      calc ((c ⬝ᵥ c : ℤ) : ℚ) = (y ᵥ* A) ⬝ᵥ cq := by rw [hy]; simp [cq, dotProduct]
        _ = _ := by
          rw [← dotProduct_mulVec]
          simp [dotProduct, mulVec, mul_comm]
    rw [h, Fin.sum_univ_succ]
    congr 1
    · have : cq ⬝ᵥ A 0 = ((c ⬝ᵥ σ : ℤ) : ℚ) := by simp [cq, A, augmentedMatrix, dotProduct]
      rw [this, hs]; ring
    · rw [← hξ, dotProduct]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_comm]
      simp [z, cq, A, augmentedMatrix, dotProduct, v]
  have hp : ((σ ⬝ᵥ σ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hσ
  rw [restrictedSquare, ← hG, hξ, mulVec_mulVec, nonsing_inv_mul G hGdet, one_mulVec, hcc, hs]
  field_simp
  ring

variable {p : ℕ}

/-- If the greatest shift in the class of `p + 2 i` is `((2 i - p)² / p - 1) / 4 - 2 t`, the least
norm of a characteristic vector in the class is `n + 1 + 8 t`. -/
theorem isLeast_norm_of_isGreatest_shift {w : Fin n → perp σ}
    (hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ)
    (hp : σ ⬝ᵥ σ = (p : ℤ)) (hp0 : 0 < p) {i t : ℕ} (hi : 2 * i ≤ p)
    (h : IsGreatest {r : ℚ | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
        c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ r = ((n : ℚ) - restrictedSquare w c) / 4}
      (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * t)) :
    IsLeast {m | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
        c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ ∑ j, c j ^ 2 = m}
      ((Fintype.card (Fin (n + 1)) : ℤ) + 8 * t) := by
  have hσ : σ ⬝ᵥ σ ≠ 0 := by rw [hp]; omega
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp0
  have hsq : ∀ c : Fin (n + 1) → ℤ, ∑ j, c j ^ 2 = c ⬝ᵥ c := fun c =>
    sum_congr rfl fun j _ => sq (c j)
  obtain ⟨⟨c, hc, hmod, hval⟩, hmax⟩ := h
  refine ⟨?_, ?_⟩
  · -- move the maximiser along `σ` to the pairing `2 i - p`
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hmod
    let d : Fin (n + 1) → ℤ := c + (2 * (k - 1)) • σ
    have hd : d ⬝ᵥ σ = 2 * i - p := by
      simp only [d, add_dotProduct, smul_dotProduct, hp, smul_eq_mul]
      linear_combination -hk
    have hdw : restrictedSquare w d = restrictedSquare w c := by
      have : ∀ j, d ⬝ᵥ (w j : Fin (n + 1) → ℤ) = c ⬝ᵥ (w j : Fin (n + 1) → ℤ) := fun j => by
        have hz : σ ⬝ᵥ (w j : Fin (n + 1) → ℤ) = 0 := by rw [dotProduct_comm]; exact (w j).2
        rw [add_dotProduct, smul_dotProduct, hz, smul_zero, add_zero]
      simp only [restrictedSquare, this]
    refine ⟨d, fun j => ?_, ?_, ?_⟩
    · simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      exact (hc j).add_even (even_two_mul _)
    · rw [hd]
      exact Int.modEq_iff_dvd.2 ⟨1, by ring⟩
    · have e := hdw ▸ dotProduct_gram_inv_mulVec hdet hσ d
      rw [hd, hp] at e
      rw [hsq]
      qify
      push_cast at e
      simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      field_simp at hval e
      nlinarith [hval, e]
  · rintro m ⟨d, hd, hdmod, rfl⟩
    have hle := hmax ⟨d, hd, hdmod, rfl⟩
    rw [dotProduct_gram_inv_mulVec hdet hσ d, hp] at hle
    have hs : (p : ℤ) - 2 * i ≤ |d ⬝ᵥ σ| := by
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 hdmod
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk0
        have := le_abs_self (d ⬝ᵥ σ)
        nlinarith
      · have : (p : ℤ) * 1 ≤ (p : ℤ) * k := mul_le_mul_of_nonneg_left hk0 (by positivity)
        have := neg_le_abs (d ⬝ᵥ σ)
        nlinarith
    have hs2 : ((2 * (i : ℚ) - p)) ^ 2 ≤ (((d ⬝ᵥ σ : ℤ) : ℚ)) ^ 2 := by
      have h1 : ((p : ℤ) - 2 * i) ^ 2 ≤ (d ⬝ᵥ σ) ^ 2 := by
        rw [← sq_abs (d ⬝ᵥ σ)]
        exact pow_le_pow_left₀ (by omega) hs 2
      qify at h1
      nlinarith [h1]
    rw [hsq]
    qify
    push_cast at hle ⊢
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hdiv := div_le_div_of_nonneg_right hs2 hp'.le
    linarith

/-- **The changemaker obstruction.** Let `σ` have norm `p`, let `w` be `n` vectors orthogonal to
it with Gram determinant `p` whose lattice has no vector of norm `1`, and let the greatest shifts
of the classes be those of a surgery with a decreasing `V` that vanishes at `g` and not before.
Then `w` spans `perp σ`, which is isometric to the lattice of a changemaker of norm `p` whose
entries sum to `p - 2 g`. -/
theorem exists_isChangemaker_of_correctionTerms {w : Fin n → perp σ}
    (hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ)
    (hone : ∀ x ∈ Submodule.span ℤ (Set.range w), perpForm σ x x ≠ 1)
    (hp : σ ⬝ᵥ σ = (p : ℤ)) (hp0 : 0 < p) {V : ℕ → ℕ} {g : ℕ} (hV : Antitone V)
    (hg : IsLeast {i | V i = 0} g)
    (hd : ∀ i : ℕ, 2 * i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (n + 1) → ℤ, (∀ j, Odd (c j)) ∧
        c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧ r = ((n : ℚ) - restrictedSquare w c) / 4}
      (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V i)) :
    Submodule.span ℤ (Set.range w) = ⊤ ∧
      ∃ τ : Fin (n + 1) → ℤ, IsChangemaker τ ∧ τ ⬝ᵥ τ = p ∧ ∑ i, τ i + 2 * g = p ∧
        ∃ e : perp σ ≃ₗ[ℤ] perp τ, ∀ x y, perpForm τ (e x) (e y) = perpForm σ x y := by
  classical
  have hσ : σ ≠ 0 := fun h => by simp [h] at hp; omega
  have hnorm : ∑ i, σ i ^ 2 = (p : ℤ) := hp ▸ sum_congr rfl fun i _ => sq (σ i)
  have hshort : ∀ i : ℕ, 2 * i ≤ p →
      ((∃ c : Fin (n + 1) → ℤ, (∀ j, c j = 1 ∨ c j = -1) ∧
        ∑ j, c j * σ j ≡ (p : ℤ) + 2 * i [ZMOD 2 * p]) ↔ g ≤ i) := fun i hi =>
    (exists_short_iff_of_isLeast
      (isLeast_norm_of_isGreatest_shift hdet hp hp0 hi (hd i hi))).trans
      ⟨fun h => hg.2 h, fun h => Nat.le_zero.1 ((hV h).trans hg.1.le)⟩
  obtain ⟨htop, τ, hτ, hττ, hsum, e⟩ := exists_isChangemaker_isometry
    (fun k hk => exists_subset_sum_natAbs_eq hnorm hshort hk) hσ w hdet hone
  refine ⟨htop, τ, hτ, hττ.trans hp, ?_, e⟩
  have := sum_natAbs_add_two_mul_eq hnorm hshort
  rw [hsum, ← this]
  push_cast
  simp

end Greene
