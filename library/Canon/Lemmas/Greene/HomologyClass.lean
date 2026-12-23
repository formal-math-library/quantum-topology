import Canon.Lemmas.Greene.ContinuedFraction
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The class `k` of a linear lattice orthogonal to a vector

Let a linear lattice with vertices `x i` of norms `ν i` fill the orthogonal complement of `σ`,
where `σ` has an entry `1` at `i₀` and norm `p = num ν`.  The number
`k = ∑ num (ν₀, …, ν_{i-1}) ⟨e_{i₀}, x i⟩` then satisfies `q k² ≡ -1` modulo `p`, for `q = den ν`.
This is the algebraic half of Greene's Proposition 2.2 and of the relation between `q` and `k`.

## Main statements

* `Greene.dvd_den_mul_homologyClass_sq_add_one`.
-/

namespace Greene

open Finset Matrix

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The weighted sum `∑ p_{i-1} x_i` of the vertices of a linear lattice. -/
def weightedVertexSum (ν : Fin n → ℤ) (x : Fin n → ι → ℤ) : ι → ℤ :=
  ∑ i : Fin n, num ((List.ofFn ν).take i) • x i

/-- The value `k`: the coordinate at `i₀` of the weighted sum of the vertices. -/
def homologyClass (ν : Fin n → ℤ) (x : Fin n → ι → ℤ) (i₀ : ι) : ℤ :=
  weightedVertexSum ν x i₀

/-- The recursion of the numerators of the prefixes of a string. -/
theorem num_take_succ (ν : Fin n → ℤ) (i : Fin n) :
    num ((List.ofFn ν).take (i + 1)) = ν i * num ((List.ofFn ν).take i) -
      (if (i : ℕ) = 0 then 0 else num ((List.ofFn ν).take (i - 1))) := by
  have h : ∀ (m : ℕ) (hm : m < n),
      (List.ofFn ν).take (m + 1) = (List.ofFn ν).take m ++ [ν ⟨m, hm⟩] := fun m hm => by
    rw [List.take_succ_eq_append_getElem (by simpa using hm), List.getElem_ofFn]
  rw [h i i.2, num_concat]
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero => simp
  | succ m =>
    rw [h m (by omega), contMat_concat_zero_one]
    simp [sub_eq_add_neg]

/-- The weighted sum pairs to zero with every vertex but the last and to the numerator with the
last one. -/
theorem weightedVertexSum_dotProduct (ν : Fin n → ℤ) (x : Fin n → ι → ℤ)
    (hg : ∀ i j : Fin n, x i ⬝ᵥ x j =
      if i = j then ν i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0)
    (j : Fin n) :
    weightedVertexSum ν x ⬝ᵥ x j =
      if (j : ℕ) + 1 = n then num (List.ofFn ν) else 0 := by
  have hrec := num_take_succ ν j
  set P : ℕ → ℤ := fun m => num ((List.ofFn ν).take m) with hP
  have hterm : ∀ i : Fin n, P i * (x i ⬝ᵥ x j) =
      (if (i : ℕ) = j then P i * ν j else 0) - (if (i : ℕ) + 1 = j then P i else 0) -
        (if (i : ℕ) = j + 1 then P i else 0) := fun i => by
    rw [hg]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · have := Fin.val_ne_of_ne hij
      rw [if_neg hij, if_neg this]
      split_ifs <;> omega
  have hr : ∀ (f : ℕ → ℤ) (m : ℕ),
      (∑ i : Fin n, if (i : ℕ) = m then f i else 0) = if m < n then f m else 0 := fun f m => by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = m then f i else 0), sum_ite_eq']
    simp
  have hl : (∑ i : Fin n, if (i : ℕ) + 1 = (j : ℕ) then P i else 0) =
      if (j : ℕ) = 0 then 0 else P (j - 1) := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · simp [h0]
    · rw [if_neg h0.ne', sum_congr rfl fun (i : Fin n) _ =>
        if_congr (show (i : ℕ) + 1 = j ↔ (i : ℕ) = j - 1 by omega) rfl rfl,
        hr, if_pos (by omega)]
  rw [weightedVertexSum, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul]
  rw [sum_congr rfl fun i _ => hterm i, sum_sub_distrib, sum_sub_distrib,
    hr (fun m => P m * ν j), hl, hr P, if_pos j.2]
  simp only [hP] at *
  by_cases hlast : (j : ℕ) + 1 = n
  · rw [if_neg (by omega : ¬(j : ℕ) + 1 < n), if_pos hlast]
    have e : (List.ofFn ν).take ((j : ℕ) + 1) = List.ofFn ν :=
      List.take_of_length_le (by simp; omega)
    rw [e] at hrec
    rw [hrec]; ring
  · rw [if_pos (by omega : (j : ℕ) + 1 < n), if_neg hlast]
    rw [hrec]; ring

/-- The norm of the weighted sum is the product of the last two numerators. -/
theorem weightedVertexSum_dotProduct_self (ν : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ι → ℤ)
    (hg : ∀ i j : Fin (n + 1), x i ⬝ᵥ x j =
      if i = j then ν i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0) :
    weightedVertexSum ν x ⬝ᵥ weightedVertexSum ν x =
      num ((List.ofFn ν).take n) * num (List.ofFn ν) := by
  conv_lhs => arg 2; rw [weightedVertexSum]
  rw [dotProduct_sum, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [dotProduct_smul, weightedVertexSum_dotProduct ν x hg, smul_eq_mul, Fin.val_last,
      if_pos rfl]
  · rw [dotProduct_smul, weightedVertexSum_dotProduct ν x hg, if_neg (by simp; omega),
      smul_zero]

/-- **The relation between `q` and `k`:** `p` divides `q k² + 1`. -/
theorem dvd_den_mul_homologyClass_sq_add_one [DecidableEq ι] (σ : ι → ℤ) (i₀ : ι) (h₀ : σ i₀ = 1)
    (ν : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ι → ℤ)
    (hg : ∀ i j : Fin (n + 1), x i ⬝ᵥ x j =
      if i = j then ν i else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0)
    (hσ : ∀ i, x i ⬝ᵥ σ = 0)
    (hspan : ∀ w : ι → ℤ, w ⬝ᵥ σ = 0 → ∃ c : Fin (n + 1) → ℤ, w = ∑ i, c i • x i)
    (hp : num (List.ofFn ν) = σ ⬝ᵥ σ) (hpos : 0 < num (List.ofFn ν)) :
    num (List.ofFn ν) ∣ den (List.ofFn ν) * homologyClass ν x i₀ ^ 2 + 1 := by
  set p := num (List.ofFn ν) with hpdef
  set X := weightedVertexSum ν x with hX
  set k := homologyClass ν x i₀ with hk
  have hXσ : X ⬝ᵥ σ = 0 := by
    rw [hX, weightedVertexSum, sum_dotProduct]
    exact sum_eq_zero fun i _ => by rw [smul_dotProduct, hσ, smul_zero]
  have hdvd : ∀ l, p ∣ X l - k * σ l := fun l => by
    obtain ⟨c, hc⟩ := hspan (Pi.single l 1 - σ l • Pi.single i₀ 1) (by
      rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, h₀, smul_eq_mul]
      ring)
    have h1 : X ⬝ᵥ (Pi.single l 1 - σ l • Pi.single i₀ 1) = X l - k * σ l := by
      rw [dotProduct_sub, dotProduct_smul, dotProduct_single, dotProduct_single, smul_eq_mul, hk,
        homologyClass, ← hX]
      ring
    rw [← h1, hc, dotProduct_sum]
    refine dvd_sum fun i _ => ?_
    rw [dotProduct_smul, hX, weightedVertexSum_dotProduct ν x hg]
    split_ifs
    · exact ⟨c i, by rw [smul_eq_mul, hpdef, mul_comm]⟩
    · simp
  choose y hy using hdvd
  have hXe : X = k • σ + p • y := funext fun l => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hy l]
  have hyσ : y ⬝ᵥ σ = -k := by
    have := hXσ
    rw [hXe, add_dotProduct, smul_dotProduct, smul_dotProduct, ← hp, smul_eq_mul,
      smul_eq_mul] at this
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have hP' : num ((List.ofFn ν).take n) = -k ^ 2 + p * (y ⬝ᵥ y) := by
    have hself := weightedVertexSum_dotProduct_self ν x hg
    rw [← hX, hXe] at hself
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← hp, dotProduct_comm σ y, hyσ, ← hpdef] at hself
    exact mul_right_cancel₀ hpos.ne' (by linear_combination -hself)
  have hl : List.ofFn ν = (List.ofFn ν).take n ++ [ν (Fin.last n)] := by
    have h1 : n < (List.ofFn ν).length := by simp
    rw [show [ν (Fin.last n)] = [(List.ofFn ν)[n]] by rw [List.getElem_ofFn]; rfl,
      ← List.take_succ_eq_append_getElem h1, List.take_of_length_le (by simp)]
  obtain ⟨e, he⟩ : p ∣ den (List.ofFn ν) * num ((List.ofFn ν).take n) - 1 := by
    have := num_dvd_den_mul_den_reverse (List.ofFn ν)
    rw [den_reverse] at this
    conv at this => arg 2; arg 1; arg 2; rw [hl, contMat_concat_zero_one, neg_neg]
    exact this
  exact ⟨den (List.ofFn ν) * (y ⬝ᵥ y) - e, by rw [hP'] at he; linear_combination -he⟩

end Greene
