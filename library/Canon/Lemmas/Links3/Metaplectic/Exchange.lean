/-
The exchange of neighbouring metaplectic anyons is unitary.
-/
import Canon.Published3.Metaplectic.BraidGates
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Exchanges of metaplectic anyons

* `Published3.Metaplectic.linkExchange_transfer`: the entries of the exchange of neighbouring
  anyons.
* `Published3.Metaplectic.pairExchange_mem_unitaryGroup`,
  `Published3.Metaplectic.linkExchange_mem_unitaryGroup`: both exchanges are unitary, for odd `N`
  and a primitive character.
-/

namespace Published3.Metaplectic

variable {N : ℕ} {ι : Type*} [DecidableEq ι]

/-- The charges after a charge `k` has passed from the pair `j` to the pair `i`. -/
abbrev transfer (i j : ι) (k : ZMod N) (a : ι → ZMod N) : ι → ZMod N :=
  a + Pi.single i k - Pi.single j k

theorem transfer_transfer (i j : ι) (k l : ZMod N) (a : ι → ZMod N) :
    transfer i j k (transfer i j l a) = transfer i j (k + l) a := by
  simp only [transfer, Pi.single_add]
  abel

theorem transfer_zero (i j : ι) (a : ι → ZMod N) : transfer i j 0 a = a := by
  simp [transfer]

theorem eq_transfer_iff {i j : ι} {k : ZMod N} {a b : ι → ZMod N} :
    b = transfer i j k a ↔ a = transfer i j (-k) b := by
  constructor <;> rintro rfl <;> rw [transfer_transfer]
  · rw [neg_add_cancel, transfer_zero]
  · rw [add_neg_cancel, transfer_zero]

variable [NeZero N]

/-- The orthogonality of the phases of the exchange. -/
theorem sum_phase_mul (hN : Odd N) {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive) (m : ZMod N) :
    ∑ k, ψ (-k ^ 2) * ψ ((k + m) ^ 2) = if m = 0 then (N : ℂ) else 0 := by
  have h2 : IsUnit (2 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 2 N).2 ((Nat.coprime_two_left).2 hN)
    exact_mod_cast this
  have h (k : ZMod N) : ψ (-k ^ 2) * ψ ((k + m) ^ 2) = ψ (m ^ 2) * ψ (k * (2 * m)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [h, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ hψ]
  simp only [h2.mul_right_eq_zero]
  split_ifs with hm
  · simp [hm]
  · simp

variable [Fintype ι]

theorem star_sum_phase (ψ : AddChar (ZMod N) ℂ) (k : ZMod N) :
    star (∑ k, ψ (-k ^ 2)) = ∑ m, ψ ((k + m) ^ 2) := by
  rw [star_sum]
  refine (Finset.sum_congr rfl fun l _ => ?_).trans
    (Equiv.sum_comp (Equiv.addLeft k) fun m => ψ (m ^ 2)).symm
  rw [Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]

/-- The sum of all phases has the absolute value `√N`. -/
theorem sum_phase_mul_star (hN : Odd N) {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive) :
    (∑ k, ψ (-k ^ 2)) * star (∑ k, ψ (-k ^ 2)) = N := by
  rw [Finset.sum_mul, Finset.sum_congr rfl fun k _ => by rw [star_sum_phase ψ k, Finset.mul_sum],
    Finset.sum_comm]
  simp only [sum_phase_mul hN hψ, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The amplitude with which a charge `k` passes from the pair `j` to the pair `i`. -/
theorem linkExchange_transfer (ψ : AddChar (ZMod N) ℂ) {i j : ι} (h : i ≠ j) (k : ZMod N)
    (a : ι → ZMod N) : linkExchange ψ i j (transfer i j k a) a = ψ (-k ^ 2) / ∑ k, ψ (-k ^ 2) := by
  have hk (l : ZMod N) : transfer i j k a = transfer i j l a ↔ l = k := by
    refine ⟨fun h' => ?_, fun h' => by rw [h']⟩
    simpa [h] using (congrFun h' i).symm
  change (∑ l, if transfer i j k a = transfer i j l a then ψ (-l ^ 2) else 0) / _ = _
  simp only [hk, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem linkExchange_eq_zero (ψ : AddChar (ZMod N) ℂ) {i j : ι} {a b : ι → ZMod N}
    (h : ∀ k, b ≠ transfer i j k a) : linkExchange ψ i j b a = 0 :=
  div_eq_zero_iff.2 (Or.inl (Finset.sum_eq_zero fun k _ => if_neg (h k)))

/-- The exchange in a pair is unitary. -/
theorem pairExchange_mem_unitaryGroup (ψ : AddChar (ZMod N) ℂ) (i : ι) :
    pairExchange ψ i ∈ Matrix.unitaryGroup (ι → ZMod N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, pairExchange, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    add_neg_cancel, AddChar.map_zero_eq_one]

/-- The exchange of neighbouring anyons is unitary. -/
theorem linkExchange_mem_unitaryGroup (hN : Odd N) {ψ : AddChar (ZMod N) ℂ} (hψ : ψ.IsPrimitive)
    (i j : ι) : linkExchange ψ i j ∈ Matrix.unitaryGroup (ι → ZMod N) ℂ := by
  set g := ∑ k, ψ (-k ^ 2) with hg
  have hgg : g * star g = N := sum_phase_mul_star hN hψ
  have h0 : g * star g ≠ 0 := by
    rw [hgg]
    exact Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 (b a : ι → ZMod N) : linkExchange ψ i j b a =
      (∑ k, if a = transfer i j (-k) b then ψ (-k ^ 2) else 0) / g := by
    simp only [← eq_transfer_iff]
    rfl
  have h2 (k : ZMod N) (b c : ι → ZMod N) : star (linkExchange ψ i j c (transfer i j (-k) b)) =
      (∑ m, if c = transfer i j m b then ψ ((k + m) ^ 2) else 0) / star g := by
    change star ((∑ l, if c = transfer i j l (transfer i j (-k) b) then ψ (-l ^ 2) else 0) / g) = _
    rw [star_div₀, star_sum]
    congr 1
    refine (Equiv.sum_comp (Equiv.addLeft k) _).symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [Equiv.coe_addLeft, transfer_transfer, add_neg_cancel_comm]
    split_ifs
    · rw [Complex.star_def, ← AddChar.map_neg_eq_conj, neg_neg]
    · exact star_zero _
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  calc (linkExchange ψ i j * star (linkExchange ψ i j)) b c
      = ∑ k, ψ (-k ^ 2) / g * star (linkExchange ψ i j c (transfer i j (-k) b)) := by
        rw [Matrix.mul_apply]
        simp only [Matrix.star_apply, h1 b, Finset.sum_div, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
    _ = ∑ m, if c = transfer i j m b then
          (∑ k, ψ (-k ^ 2) * ψ ((k + m) ^ 2)) / (g * star g) else 0 := by
        simp only [h2, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · exact Finset.sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _
        · simp
    _ = if c = transfer i j 0 b then 1 else 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [sum_phase_mul hN hψ, if_pos rfl, ← hgg, div_self h0]
        · intro m _ hm
          rw [sum_phase_mul hN hψ, if_neg hm, zero_div, ite_self]
        · simp
    _ = _ := by
        rw [transfer_zero, Matrix.one_apply]
        simp only [eq_comm]

end Published3.Metaplectic
