/-
Sums of signs on two copies of a space with several ends which are joined by necks.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Sums of signs on a double which is cut at a base point

Two copies of a space are joined by necks at all ends.  In the neck `l` there are insertions on both
sides of a middle part.  An insertion leads from one of four critical points to the next one, so one
of the first four places on each side is a base point, and the necks are cut there.  If every middle
part can be closed up so that the number of solutions is not zero, then the double has solutions for
some numbers of insertions.

## Main results

* `FurtherProofs.PropertyP.exists_blockSum_ne_zero`
-/

open Finset Function

namespace FurtherProofs.PropertyP

/-- A function on a finite group whose convolution with itself vanishes is zero. -/
theorem eq_zero_of_forall_sum_mul_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] {b : G → ℂ}
    (h : ∀ c, ∑ x, b x * b (c - x) = 0) : b = 0 := by
  have h1 : ∀ ψ : AddChar G ℂ, ∑ x, b x * ψ x = 0 := fun ψ => by
    have h2 : (∑ x, b x * ψ x) * ∑ y, b y * ψ y = ∑ c, (∑ x, b x * b (c - x)) * ψ c := by
      rw [sum_mul]
      simp_rw [sum_mul (s := univ) (f := fun x => b x * b (_ - x))]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun y => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
      ring
    exact mul_self_eq_zero.1 (h2.trans (sum_eq_zero fun c _ => by rw [h c, zero_mul]))
  let F : (G → ℂ) →ₗ[ℂ] ℂ := ∑ x, b x • LinearMap.proj x
  have h2 : F = 0 := (AddChar.complexBasis G).ext fun ψ => by
    simpa [F, AddChar.complexBasis_apply] using h1 ψ
  classical
  funext x
  have h3 := LinearMap.congr_fun h2 (Pi.single x 1)
  simpa [F, Pi.single_apply] using h3

/-- **The number of solutions on a double is not zero for some numbers of insertions.**  On one copy
the signs have the sum `B a`, with `a l` insertions up to the base point in the neck `l`.  On the
middle part they have the sum `A l p q`, with `p` and `q` insertions up to the base points on both
sides; four more insertions multiply it by `c l`.  If the middle part is closed up by a piece with
the sums `G l`, then the number of solutions with `n` insertions is `ρ l n`. -/
theorem exists_blockSum_ne_zero {L : Type*} [Fintype L] [DecidableEq L] {A : L → ℕ → ℕ → ℂ}
    {c : L → ℂ} (hA : ∀ l p q, A l (p + 4) q = c l * A l p q) {G : L → Fin 4 → Fin 4 → ℂ}
    {ρ : L → ℕ → ℂ} (hG : ∀ l i j, 3 ≤ i → 3 ≤ j →
      ∑ a, ∑ b, G l a b * A l (i - a) (j - b) = ρ l (i + j))
    (hρ : ∀ l m n, ρ l m ≠ 0 → ρ l n ≠ 0 → m ≡ n [MOD 4]) (hρ' : ∀ l, ∃ n ≥ 10, ρ l n ≠ 0)
    {B : (L → Fin 4) → ℂ} (hB : B ≠ 0) :
    ∃ i j : L → ℕ, (∀ l, 3 ≤ i l) ∧ (∀ l, 3 ≤ j l) ∧
      ∑ a, ∑ b, B a * B b * ∏ l, A l (i l - a l) (j l - b l) ≠ 0 := by
  have h1 : ∀ l n, 6 ≤ n → ρ l (n + 4) = c l * ρ l n := fun l n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 6 + m + 4 = 7 + (3 + m) by lia, show 6 + m = 3 + (3 + m) by lia,
      ← hG l 7 (3 + m) (by lia) (by lia), ← hG l 3 (3 + m) le_rfl (by lia), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [show 7 - (a : ℕ) = 3 - a + 4 by lia, hA, mul_left_comm]
  choose n hn hn' using hρ'
  choose z hz using fun l => IsAlgClosed.exists_pow_nat_eq (c l) (n := 4) (by norm_num)
  have hz' : ∀ l, z l ≠ 0 := fun l hl => hn' l <| by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hn l)
    rw [hm, show 10 + m = 6 + m + 4 by lia, h1 _ _ (by lia), ← hz, hl]
    simp
  have h2 : ∀ l (w a b : Fin 4), ρ l (n l + 4 + w - (a + b)) =
      if b = w - a then ρ l (n l) * z l ^ (w + 4 : ℕ) * ((z l ^ (a : ℕ))⁻¹ * (z l ^ (b : ℕ))⁻¹)
        else 0 := fun l w a b => by
    have h3 : ∀ w a b : Fin 4, b = w - a ↔ (a + b : ℕ) = w ∨ (a + b : ℕ) = w + 4 := by decide
    have h4 := hz' l
    have h5 := hn l
    rw [← mul_inv, ← pow_add]
    split_ifs with h6
    · obtain h6 | h6 := (h3 _ _ _).1 h6
      · rw [h6, Nat.add_sub_cancel, h1 _ _ (by lia), ← hz, pow_add]
        field_simp
      · rw [h6, add_assoc, add_comm 4, Nat.add_sub_cancel]
        field_simp
    · by_contra h7
      have h8 := hρ l _ _ h7 (hn' l)
      rw [h3] at h6
      rw [Nat.ModEq] at h8
      lia
  by_contra! h0
  have h3 : ∀ w : L → Fin 4, ∑ a, ∑ b, B a * B b * ∏ l, ρ l (n l + 4 + w l - (a l + b l)) = 0 :=
    fun w => by
    have h4 : ∀ l (a b : Fin 4), ρ l (n l + 4 + w l - (a + b)) = ∑ x : Fin 4 × Fin 4,
        G l x.1 x.2 * A l (6 - x.1 - a) (n l + w l - 2 - x.2 - b) := fun l a b => by
      have := hn l
      rw [Fintype.sum_prod_type, show n l + 4 + w l - (a + b) = 6 - a + (n l + w l - 2 - b) by lia,
        ← hG l _ _ (by lia) (by lia)]
      simp only [Nat.sub_right_comm]
    simp only [h4, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    rw [sum_congr rfl fun a _ => sum_comm, sum_comm]
    refine sum_eq_zero fun x _ => ?_
    simp only [mul_left_comm _ (∏ l, G l (x l).1 (x l).2), ← mul_sum]
    rw [h0 _ _ (fun l => by lia) fun l => by have := hn l; lia, mul_zero]
  let b : (L → Fin 4) → ℂ := fun a => B a * ∏ l, (z l ^ (a l : ℕ))⁻¹
  have h4 : ∀ w, ∑ a, b a * b (w - a) = 0 := fun w => by
    have h5 : ∏ l, ρ l (n l) * z l ^ (w l + 4 : ℕ) ≠ 0 :=
      prod_ne_zero_iff.2 fun l _ => mul_ne_zero (hn' l) (pow_ne_zero _ (hz' l))
    have h6 : ∀ a b : L → Fin 4, (∀ l ∈ univ, b l = w l - a l) ↔ b = w - a := fun a b => by
      simp [funext_iff]
    have h7 := h3 w
    simp only [h2, prod_ite_zero, h6, mul_ite, mul_zero, Fintype.sum_ite_eq'] at h7
    refine (mul_eq_zero_iff_left h5).1 ?_
    rw [← h7, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [b, prod_mul_distrib]
    ring
  exact hB <| funext fun a => (mul_eq_zero_iff_right (prod_ne_zero_iff.2 fun l _ =>
    inv_ne_zero (pow_ne_zero _ (hz' l)))).1 (congrFun (eq_zero_of_forall_sum_mul_eq_zero h4) a)

end FurtherProofs.PropertyP
