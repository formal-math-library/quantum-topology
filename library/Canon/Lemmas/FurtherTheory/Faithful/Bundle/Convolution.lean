/-
The convolution of absolutely summable sequences indexed by the integers.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convolution of sequences

The convolution of absolutely summable sequences with values in a Banach algebra, indexed by the
integers, is associative.

## Main definitions and results

* `FurtherTheory.Faithful.Wiener.conv`: the convolution.
* `FurtherTheory.Faithful.Wiener.conv_assoc`: it is associative.
* `FurtherTheory.Faithful.Wiener.tsum_tsum_difference`: sums over the pairs of a nonnegative and a
  negative integer of a function of their difference.
-/

noncomputable section

namespace FurtherTheory.Faithful.Wiener

variable {𝔸 : Type*} [NormedRing 𝔸]

/-- The convolution of two sequences indexed by the integers. -/
def conv (f g : ℤ → 𝔸) (n : ℤ) : 𝔸 := ∑' k, f (n - k) * g k

variable {f g h : ℤ → 𝔸}

/-- The shear of the plane. -/
def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - p.2, p.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The products of the terms of two absolutely summable sequences, sheared. -/
theorem summable_norm_shear (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖) :
    Summable fun p : ℤ × ℤ => ‖f (p.1 - p.2) * g p.2‖ :=
  (shear.summable_iff (f := fun p : ℤ × ℤ => ‖f p.1 * g p.2‖)).2 (hf.mul_norm hg)

/-- The terms of a convolution are absolutely summable. -/
theorem summable_norm_conv_term (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖)
    (n : ℤ) : Summable fun k => ‖f (n - k) * g k‖ := by
  have h := summable_norm_shear hf hg
  rw [summable_prod_of_nonneg fun _ => norm_nonneg _] at h
  exact h.1 n

/-- The convolution of absolutely summable sequences is absolutely summable. -/
theorem summable_norm_conv (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖) :
    Summable fun n => ‖conv f g n‖ := by
  have h := summable_norm_shear hf hg
  rw [summable_prod_of_nonneg fun _ => norm_nonneg _] at h
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tsum_le_tsum_norm (summable_norm_conv_term hf hg n)) h.2

/-- Convolution is associative. -/
theorem conv_assoc [CompleteSpace 𝔸] (hf : Summable fun k => ‖f k‖) (hg : Summable fun k => ‖g k‖)
    (hh : Summable fun k => ‖h k‖) : conv (conv f g) h = conv f (conv g h) := by
  funext n
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, ‖f k‖ ≤ C :=
    ⟨∑' k, ‖f k‖, fun k => hf.le_tsum k fun _ _ => norm_nonneg _⟩
  have hs : Summable fun p : ℤ × ℤ => f (n - p.1) * (g (p.1 - p.2) * h p.2) := by
    refine Summable.of_norm_bounded ((summable_norm_shear hg hh).mul_left C) fun p => ?_
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have h1 : ∀ k, f (n - k) * conv g h k = ∑' j, f (n - k) * (g (k - j) * h j) := fun k =>
    ((summable_norm_conv_term hg hh k).of_norm.tsum_mul_left _).symm
  have h2 : ∀ j, conv f g (n - j) * h j = ∑' k, f (n - k) * (g (k - j) * h j) := fun j => by
    rw [conv, ← (summable_norm_conv_term hf hg (n - j)).of_norm.tsum_mul_right,
      ← (Equiv.subRight j).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [Equiv.subRight_apply, mul_assoc]
    congr 2
    ring
  rw [conv, conv, tsum_congr h1, tsum_congr h2]
  exact Summable.tsum_comm (f := fun k j => f (n - k) * (g (k - j) * h j)) hs

/-- A sum over the pairs of a nonnegative and a negative integer of a function of the difference. -/
theorem tsum_tsum_difference {F : ℤ → ℂ} (hF : Summable fun n : ℤ => |(n : ℝ)| * ‖F n‖) :
    ∑' p : ℤ, ∑' m : ℤ, (if 0 ≤ p ∧ m < 0 then F (p - m) else 0) =
      ∑' n : ℤ, (n.toNat : ℂ) * F n := by
  let G : ℤ × ℤ → ℂ := fun x => if 0 ≤ x.1 + x.2 ∧ x.2 < 0 then F x.1 else 0
  have hG : ∀ n : ℤ, ∀ m ∉ Finset.Ico (-n) 0, G (n, m) = 0 := fun n m hm => by
    refine if_neg fun h => hm (Finset.mem_Ico.2 ⟨?_, h.2⟩)
    have := h.1
    dsimp only at this
    exact neg_le_iff_add_nonneg'.2 h.1
  have hc : ∀ n : ℤ, (Finset.Ico (-n) 0).card = n.toNat := fun n => by
    rw [Int.card_Ico, sub_neg_eq_add, zero_add]
  have hGc : ∀ n : ℤ, ∀ m ∈ Finset.Ico (-n) 0, G (n, m) = F n := fun n m hm => by
    rw [Finset.mem_Ico] at hm
    exact if_pos ⟨by dsimp only; exact neg_le_iff_add_nonneg'.1 hm.1, hm.2⟩
  have hs : Summable G := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun n =>
      summable_of_ne_finset_zero (s := Finset.Ico (-n) 0) fun m hm => by
        rw [hG n m hm, norm_zero], ?_⟩)
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun m => norm_nonneg _) (fun n => ?_) hF
    rw [tsum_eq_sum (s := Finset.Ico (-n) 0) fun m hm => by rw [hG n m hm, norm_zero],
      Finset.sum_congr rfl fun m hm => by rw [hGc n m hm], Finset.sum_const, hc, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← Int.cast_natCast, ← Int.cast_abs, Int.cast_le, Int.ofNat_toNat]
    exact max_le (le_abs_self n) (abs_nonneg n)
  have h1 : ∀ n : ℤ, ∑' m, G (n, m) = (n.toNat : ℂ) * F n := fun n => by
    rw [tsum_eq_sum (s := Finset.Ico (-n) 0) (hG n), Finset.sum_congr rfl (hGc n),
      Finset.sum_const, hc, nsmul_eq_mul]
  have h2 : ∀ x : ℤ × ℤ, (if 0 ≤ x.1 ∧ x.2 < 0 then F (x.1 - x.2) else 0) = G (shear x) := by
    intro x
    simp only [G, shear, Equiv.coe_fn_mk, sub_add_cancel]
  have hs' : Summable fun x : ℤ × ℤ => if 0 ≤ x.1 ∧ x.2 < 0 then F (x.1 - x.2) else 0 :=
    ((shear.summable_iff (f := G)).2 hs).congr fun x => (h2 x).symm
  have h3 : ∑' x : ℤ × ℤ, (if 0 ≤ x.1 ∧ x.2 < 0 then F (x.1 - x.2) else 0) = ∑' x, G x :=
    (tsum_congr h2).trans (shear.tsum_eq G)
  rw [hs'.tsum_prod, hs.tsum_prod, tsum_congr h1] at h3
  exact h3

end FurtherTheory.Faithful.Wiener
