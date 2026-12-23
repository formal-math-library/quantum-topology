import Canon.Lemmas.FurtherTheorems.IndexFour.TensorAction
import Mathlib.Data.Complex.BigOperators

/-!
# The fixed vectors of two pairs of unitary matrices

The diagonal matrix with the entries `(3 ± 4 i) / 5` has infinite order. Together with the exchange
of the two basis vectors it has a single fixed line in the matrices of size two and at least three
fixed dimensions in their tensor square. Together with a rotation by an angle with the sine `4 / 5`
it has a single fixed line and at most two fixed dimensions.

## Main results

* `FurtherTheorems.IndexFour.finrank_fixed_swap_one`, `finrank_fixed_swap_two`: the exchange.
* `FurtherTheorems.IndexFour.finrank_fixed_turn_one`, `finrank_fixed_turn_two`: the rotation.
-/

open Matrix
open scoped ComplexConjugate

namespace FurtherTheorems.IndexFour

/-- A number of absolute value one that is not a root of unity. -/
noncomputable def freePhase : ℂ :=
  ⟨3 / 5, 4 / 5⟩

/-- It has absolute value one. -/
theorem freePhase_mul_conj : freePhase * conj freePhase = 1 := by
  apply Complex.ext <;> simp [freePhase] <;> norm_num

/-- It is not a root of unity: modulo `5` the powers of `3 + 4 i` are not real. -/
theorem freePhase_pow_ne_one (n : ℕ) (hn : 0 < n) : freePhase ^ n ≠ 1 := by
  have h : ∀ n : ℕ, ∃ a b : ℤ, (5 : ℂ) ^ (n + 1) * freePhase ^ (n + 1) =
      (5 * a + 3 : ℤ) + (5 * b + 4 : ℤ) * Complex.I := by
    intro n
    have h5 : (5 : ℂ) * freePhase = 3 + 4 * Complex.I := by
      apply Complex.ext <;> simp [freePhase] <;> norm_num
    induction n with
    | zero => exact ⟨0, 0, by rw [zero_add, pow_one, pow_one, h5]; push_cast; ring⟩
    | succ n ih =>
      obtain ⟨a, b, h⟩ := ih
      refine ⟨3 * a - 4 * b - 2, 4 * a + 3 * b + 4, ?_⟩
      rw [pow_succ (5 : ℂ), pow_succ freePhase, mul_mul_mul_comm, h, h5]
      push_cast
      linear_combination (4 * (5 * b + 4) : ℂ) * Complex.I_mul_I
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h1
  obtain ⟨a, b, h2⟩ := h m
  rw [h1, mul_one] at h2
  have h3 := congrArg Complex.im h2
  have h4 : ((5 : ℂ) ^ (m + 1)).im = 0 := by
    rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [h4] at h3
  simp at h3
  have h5 : ((5 * b + 4 : ℤ) : ℝ) = 0 := by
    push_cast
    exact h3.symm
  have h6 : 5 * b + 4 = 0 := by exact_mod_cast h5
  omega

/-- The diagonal matrix with this number and its inverse. -/
noncomputable def spin : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![freePhase, conj freePhase]

/-- It is unitary. -/
theorem spin_mul_conjTranspose : spin * spinᴴ = 1 := by
  have h := freePhase_mul_conj
  rw [spin, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  fin_cases i
  · exact h
  · exact (mul_comm _ _).trans ((congrArg (· * _) (Complex.conj_conj freePhase)).trans h)

/-! ### The exchange of the basis vectors -/

/-- The matrix that exchanges the two basis vectors. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun i j => if j = i + 1 then 1 else 0

/-- It is unitary. -/
theorem swapMatrix_mul_conjTranspose : swapMatrix * swapMatrixᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, mul_apply]

/-- The exchange on the tensor power. -/
theorem action_swapMatrix {k : ℕ} (x : (Fin k → Fin 2 × Fin 2) → ℂ) (p : Fin k → Fin 2 × Fin 2) :
    (action swapMatrix k *ᵥ x) p = x fun i => ((p i).1 + 1, (p i).2 + 1) := by
  have h : ∀ a b : Fin 2 × Fin 2, swapMatrix a.1 b.1 * conj (swapMatrix a.2 b.2) =
      if b = (a.1 + 1, a.2 + 1) then 1 else 0 := fun a b => by
    simp only [swapMatrix, of_apply, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [mulVec, dotProduct, Finset.sum_eq_single fun i => ((p i).1 + 1, (p i).2 + 1)]
  · rw [action, of_apply, Finset.prod_eq_one fun i _ => by rw [h, if_pos rfl], one_mul]
  · intro q _ hq
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    rw [action, of_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, if_neg hi]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A vector is fixed by the diagonal matrix when it is supported on the labels of height zero. -/
theorem action_spin_of_height {k : ℕ} {x : (Fin k → Fin 2 × Fin 2) → ℂ}
    (hx : ∀ p, height p ≠ 0 → x p = 0) : action spin k *ᵥ x = x := by
  funext p
  rw [spin, action_diagonal freePhase_mul_conj, mulVec_diagonal]
  by_cases hp : height p = 0
  · rw [hp, zpow_zero, one_mul]
  · rw [hx p hp, mul_zero]

/-- **The exchange and the diagonal matrix fix a single line of matrices.** -/
theorem finrank_fixed_swap_one : Module.finrank ℂ (fixed spin swapMatrix 1) ≤ 1 := by
  let f : fixed spin swapMatrix 1 →ₗ[ℂ] ℂ :=
    { toFun := fun x => x.1 fun _ => (0, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (funext fun p => ?_)
    replace hx : x.1 (fun _ => (0, 0)) = 0 := hx
    by_cases hp : height p = 0
    · have h1 := congrFun x.2.2 p
      rw [action_swapMatrix] at h1
      have h2 : p = (fun _ => (0, 0)) ∨
          (fun i => ((p i).1 + 1, (p i).2 + 1)) = fun _ => (0, 0) := by
        obtain ⟨⟨i, j⟩, rfl⟩ : ∃ a, p = fun _ => a :=
          ⟨p 0, funext fun i => by rw [Subsingleton.elim i 0]⟩
        fin_cases i <;> fin_cases j <;> simp_all [height]
      rcases h2 with h2 | h2
      · rw [h2, hx]
        rfl
      · rw [← h1, h2, hx]
        rfl
    · exact eq_zero_of_height_ne_zero freePhase_mul_conj freePhase_pow_ne_one x.2 hp
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (Module.finrank_self ℂ).le

/-- The exchange reverses the height. -/
theorem height_add_one {k : ℕ} (p : Fin k → Fin 2 × Fin 2) :
    height (fun i => ((p i).1 + 1, (p i).2 + 1)) = -height p := by
  have h : ∀ a b : Fin 2,
      (((b + 1 : Fin 2) : ℕ) - ((a + 1 : Fin 2) : ℕ) : ℤ) = -((b : ℕ) - (a : ℕ) : ℤ) := by
    decide
  rw [height, height, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => h _ _

/-- **The exchange and the diagonal matrix fix at least three dimensions of the tensor square.** -/
theorem finrank_fixed_swap_two : 3 ≤ Module.finrank ℂ (fixed spin swapMatrix 2) := by
  let v : (Fin 3 → ℂ) → (Fin 2 → Fin 2 × Fin 2) → ℂ := fun c p =>
    if height p = 0 then
      if (p 0).1 = (p 0).2 then if (p 0).1 = (p 1).1 then c 0 else c 1 else c 2
    else 0
  have hv : ∀ c, v c ∈ fixed spin swapMatrix 2 := fun c => by
    refine ⟨action_spin_of_height fun p hp => if_neg hp, funext fun p => ?_⟩
    rw [action_swapMatrix]
    simp only [v, height_add_one, neg_eq_zero, add_left_inj]
  let f : (Fin 3 → ℂ) →ₗ[ℂ] fixed spin swapMatrix 2 :=
    { toFun := fun c => ⟨v c, hv c⟩
      map_add' := fun c d => Subtype.ext (funext fun p => by
        change v (c + d) p = v c p + v d p
        simp only [v]
        split_ifs <;> simp)
      map_smul' := fun r c => Subtype.ext (funext fun p => by
        change v (r • c) p = r • v c p
        simp only [v]
        split_ifs <;> simp) }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun c hc => ?_
    have h : ∀ p, v c p = 0 := fun p => congrFun (congrArg Subtype.val hc) p
    have h0 := h ![(0, 0), (0, 0)]
    have h1 := h ![(0, 0), (1, 1)]
    have h2 := h ![(0, 1), (1, 0)]
    simp [v, height, Fin.sum_univ_two] at h0 h1 h2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-! ### A rotation -/

/-- The rotation with the cosine `3 / 5` and the sine `4 / 5`. -/
noncomputable def turn : Matrix (Fin 2) (Fin 2) ℂ :=
  !![3 / 5, 4 / 5; -(4 / 5), 3 / 5]

/-- Its entries are real. -/
theorem conj_turn (i j : Fin 2) : conj (turn i j) = turn i j := by
  fin_cases i <;> fin_cases j <;> simp [turn, map_ofNat]

/-- It is unitary. -/
theorem turn_mul_conjTranspose : turn * turnᴴ = 1 := by
  have h : turnᴴ = turnᵀ := by
    ext i j
    exact conj_turn j i
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, mul_apply] <;> norm_num

/-- The action on the matrices. -/
theorem action_mulVec_one (g : Matrix (Fin 2) (Fin 2) ℂ) (x : (Fin 1 → Fin 2 × Fin 2) → ℂ)
    (a : Fin 2 × Fin 2) :
    (action g 1 *ᵥ x) ![a] = ∑ c : Fin 2 × Fin 2, g a.1 c.1 * conj (g a.2 c.2) * x ![c] := by
  rw [mulVec, dotProduct, ← (Equiv.funUnique (Fin 1) (Fin 2 × Fin 2)).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [action, of_apply, Fin.prod_univ_one]
  congr 2
  exact funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-- The action on the tensor square of the matrices. -/
theorem action_mulVec_two (g : Matrix (Fin 2) (Fin 2) ℂ) (x : (Fin 2 → Fin 2 × Fin 2) → ℂ)
    (a b : Fin 2 × Fin 2) :
    (action g 2 *ᵥ x) ![a, b] = ∑ c : Fin 2 × Fin 2, ∑ d : Fin 2 × Fin 2,
      g a.1 c.1 * conj (g a.2 c.2) * (g b.1 d.1 * conj (g b.2 d.2)) * x ![c, d] := by
  rw [mulVec, dotProduct, ← (finTwoArrowEquiv (Fin 2 × Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [action, of_apply, Fin.prod_univ_two]
  rfl

/-- **The rotation and the diagonal matrix fix a single line of matrices.** -/
theorem finrank_fixed_turn_one : Module.finrank ℂ (fixed spin turn 1) ≤ 1 := by
  let f : fixed spin turn 1 →ₗ[ℂ] ℂ :=
    { toFun := fun x => x.1 ![(0, 0)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (funext fun p => ?_)
    replace hx : x.1 ![(0, 0)] = 0 := hx
    have h0 : ∀ a : Fin 2 × Fin 2, a.1 ≠ a.2 → x.1 ![a] = 0 := fun a ha =>
      eq_zero_of_height_ne_zero freePhase_mul_conj freePhase_pow_ne_one x.2 (by
        obtain ⟨i, j⟩ := a
        fin_cases i <;> fin_cases j <;> simp_all [height])
    have h1 := congrFun x.2.2 ![(0, 1)]
    simp only [action_mulVec_one, conj_turn, Fintype.sum_prod_type, Fin.sum_univ_two, hx,
      h0 (0, 1) (by decide), h0 (1, 0) (by decide)] at h1
    simp [turn] at h1
    obtain ⟨a, rfl⟩ : ∃ a, p = ![a] := ⟨p 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
    obtain ⟨i, j⟩ := a
    fin_cases i <;> fin_cases j
    · exact hx
    · exact h0 _ (by decide)
    · exact h0 _ (by decide)
    · exact h1
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (Module.finrank_self ℂ).le

/-- **The rotation and the diagonal matrix fix at most two dimensions of the tensor square.** -/
theorem finrank_fixed_turn_two : Module.finrank ℂ (fixed spin turn 2) ≤ 2 := by
  let f : fixed spin turn 2 →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun x => (x.1 ![(1, 1), (0, 0)], x.1 ![(1, 0), (0, 1)])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Subtype.ext (funext fun p => ?_)
    have hc : x.1 ![(1, 1), (0, 0)] = 0 := congrArg Prod.fst hx
    have hd : x.1 ![(1, 0), (0, 1)] = 0 := congrArg Prod.snd hx
    have h0 : ∀ a b : Fin 2 × Fin 2, height ![a, b] ≠ 0 → x.1 ![a, b] = 0 := fun a b h =>
      eq_zero_of_height_ne_zero freePhase_mul_conj freePhase_pow_ne_one x.2 h
    have h1 := congrFun x.2.2 ![(0, 0), (0, 0)]
    have h2 := congrFun x.2.2 ![(0, 0), (0, 1)]
    have h3 := congrFun x.2.2 ![(0, 0), (1, 0)]
    have h4 := congrFun x.2.2 ![(0, 0), (1, 1)]
    have e1 := h0 (0, 0) (0, 1) (by decide)
    have e2 := h0 (0, 0) (1, 0) (by decide)
    have e3 := h0 (1, 1) (0, 1) (by decide)
    have e4 := h0 (1, 1) (1, 0) (by decide)
    have e5 := h0 (0, 1) (0, 0) (by decide)
    have e6 := h0 (1, 0) (0, 0) (by decide)
    have e7 := h0 (0, 1) (1, 1) (by decide)
    have e8 := h0 (1, 0) (1, 1) (by decide)
    have e9 := h0 (0, 1) (0, 1) (by decide)
    have e10 := h0 (1, 0) (1, 0) (by decide)
    simp only [action_mulVec_two, conj_turn, Fintype.sum_prod_type, Fin.sum_univ_two, hc, hd, e1,
      e2, e3, e4, e5, e6, e7, e8, e9, e10] at h1 h2 h3 h4
    simp [turn] at h1 h2 h3 h4
    have k1 : x.1 ![(0, 1), (1, 0)] = 0 := by linear_combination (25 / 12) * (h3 - h2)
    have k2 : x.1 ![(0, 0), (0, 0)] = 0 := by linear_combination (25 / 12) * (h3 - 3 / 4 * h1)
    have k3 : x.1 ![(0, 0), (1, 1)] = 0 := by
      linear_combination 3 / 4 * h3 - h4 + 9 / 25 * (k2 - k1)
    have k4 : x.1 ![(1, 1), (1, 1)] = 0 := by
      linear_combination (625 / 192) * h3 + 9 / 16 * (k2 - k3 - k1)
    obtain ⟨a, b, rfl⟩ : ∃ a b, p = ![a, b] :=
      ⟨p 0, p 1, funext fun i => by fin_cases i <;> rfl⟩
    obtain ⟨i, j⟩ := a
    obtain ⟨i', j'⟩ := b
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> assumption
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end FurtherTheorems.IndexFour
