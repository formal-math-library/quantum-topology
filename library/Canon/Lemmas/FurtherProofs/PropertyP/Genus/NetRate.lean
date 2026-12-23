/-
The eigenvalue for a space whose necks are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetSigns

/-!
# The eigenvalue after the ends are joined

If an eigenvalue contributes to all ends of the first space, then four further insertions in a neck
of the second one multiply the number by the same constant.

## Main results

* `FurtherProofs.PropertyP.NetSigns.loopNumber_eq_mul`
* `FurtherProofs.PropertyP.NetSigns.sum_loopNumber_ne_zero_of_number`
-/

open Finset Function

noncomputable section

namespace FurtherProofs.PropertyP.NetSigns

variable {I A B C : Type*} {S : NetSigns I A B C} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  [Fintype C]

/-- If an eigenvalue contributes to all ends, then it is that of all solutions. -/
theorem insert_pow_eq_smul {c w : ℂ} (hw : c * w ^ 4 = 1)
    (hX : ∀ j m, (S.number (m + 1 + Pi.single j 4) : ℂ) = c * S.number (m + 1))
    (h : ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) * S.number (1 + fun j => (r j).val) ≠ 0)
    (j : I × Bool) (a : A) (x : I × Bool → List C) :
    (insert B C j ^ 4) (S.vector a x) = c • S.vector a x := by
  classical
  have hsum : ∀ m, ∑ q, ∑ a with S.start a = q, S.total a m = ∑ a, S.total a m := fun m =>
    sum_fiberwise _ _ _
  let K : Submodule ℂ (Space I B C) := ⨅ m, LinearMap.ker (value B C m)
  have hK : ∀ {F}, F ∈ K ↔ ∀ m, value B C m F = 0 := by simp [K]
  have hline : ∀ q, ∀ F ∈ S.vectors q, ∀ G ∈ S.vectors q, G ≠ 0 → ∃ t : ℂ, F = t • G :=
    fun q F hF G hG h0 => by
      obtain ⟨p, hp⟩ := ne_iff.1 h0
      refine ⟨F p / G p, funext fun p' => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp]
      exact mul_eq_mul hF hG p' p
  obtain ⟨v, hv, hvT, hvK⟩ := exists_eigenfamily (δ := endStep) (V := S.vectors)
    (T := insert B C) (K := K) (U := fun q m => ∑ a with S.start a = q, S.total a m)
    (w := w) (c := c) (fun j q F hF => insert_mem hF) hline (fun j F hF => by
      rw [hK] at hF ⊢
      intro m
      have h1 : ∀ b, ∑ w ∈ wordsAt C m, insert B C j F (w, b) =
          ∑ w ∈ wordsAt C (Pi.single j 1 + m), F (w, b) := fun b => by
        rw [sum_wordsAt_add, sum_comm]
        rfl
      have h2 := hF (Pi.single j 1 + m)
      simp only [value, LinearMap.sum_apply, LinearMap.proj_apply] at h2 ⊢
      simpa only [h1] using h2) (fun q => by
      refine sum_mem fun a ha => sum_mem fun x hx => Submodule.subset_span ⟨a, x, ?_, rfl⟩
      rw [mem_wordsAt] at hx
      ext j
      simp [endStop, hx, (mem_filter.1 ha).2]) (fun q m j => by
      rw [map_sum]
      exact sum_congr rfl fun a _ => S.insert_total j a m) hw (fun j => by
      rw [hsum, hsum, hK]
      intro m
      rw [map_sub, map_smul, value_total, value_total, add_comm 1 m, smul_eq_mul, ← hX j m,
        add_right_comm, add_comm 1 m, sub_self])
  simp only [hsum] at hvK
  have h1 := hK.1 hvK 0
  rw [map_sub, map_sum, sub_eq_zero] at h1
  simp only [map_smul, value_total, add_zero, smul_eq_mul] at h1
  rw [h1] at h
  obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
    by_contra! h3
    exact h (by simp [h3])
  have h4 : ∀ q j, v q = w • insert B C j (w • insert B C j (w • insert B C j
      (v (q + Pi.single j (endStep j))))) := fun q j => by
    simp only [hvT, add_assoc, ← Pi.single_add]
    rw [show endStep j + (endStep j + (endStep j + endStep j)) = 4 * endStep j by ring,
      show (4 : ZMod 4) = 0 from rfl, zero_mul, Pi.single_zero, add_zero]
  have h5 : ∀ q, (insert B C j ^ 4) (v q) = c • v q := fun q => by
    conv_rhs => rw [h4 q j, ← hvT q j]
    simp only [map_smul, smul_smul]
    rw [show c * (w * (w * (w * w))) = 1 by linear_combination hw, one_smul]
    rfl
  have hall : ∀ q, v q ≠ 0 := fun q => by
    have h6 := pi_induction (P := fun k => v (p + fun j => k j * endStep j) ≠ 0) (by
      convert hp using 2
      ext j
      simp)
      (fun k j hk h0 => hk (by
        have h7 : v (p + (fun j => k j * endStep j) + Pi.single j (endStep j)) = 0 := by
          convert h0 using 2
          ext i
          by_cases hi : i = j
          · subst hi
            simp
            ring
          · simp [hi]
        rw [h4 _ j, h7]
        simp)) fun j => ((q j - p j) * endStep j).val
    have h7 : ∀ j : I × Bool, endStep j * endStep j = 1 := by
      rintro ⟨_, _ | _⟩ <;> rfl
    convert h6 using 2
    ext j
    simp [mul_assoc, h7]
  obtain ⟨t, ht⟩ := hline _ _ (Submodule.subset_span ⟨a, x, rfl, rfl⟩) _ (hv _) (hall _)
  rw [ht, map_smul, h5, smul_comm]

/-- **Four further insertions** in a joined neck. -/
theorem loopNumber_eq_mul {c w : ℂ} (hw : c * w ^ 4 = 1)
    (hX : ∀ j m, (S.number (m + 1 + Pi.single j 4) : ℂ) = c * S.number (m + 1))
    (h : ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) * S.number (1 + fun j => (r j).val) ≠ 0)
    (i : I) (m : I → ℕ) : (S.loopNumber (m + Pi.single i 4) : ℂ) = c * S.loopNumber m := by
  let m' : I × Bool → ℕ := fun j => bif j.2 then 0 else m j.1
  have h1 : ∀ n : I × Bool → ℕ, loopValue B C 0 (∑ a, S.total a n) =
      S.loopNumber fun i => n (i, false) + n (i, true) := fun n => by
    rw [loopValue_total, add_zero]
  have h2 : (insert B C (i, false) ^ 4) (∑ a, S.total a m') = c • ∑ a, S.total a m' := by
    simp only [total, map_sum, insert_pow_eq_smul hw hX h, smul_sum]
  have h3 : (insert B C (i, false) ^ 4) (∑ a, S.total a m') =
      ∑ a, S.total a (m' + Pi.single (i, false) 4) := by
    simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sum, insert_total, add_assoc,
      ← Pi.single_add]
    rfl
  have h4 := congrArg (loopValue B C 0) (h3.symm.trans h2)
  rw [map_smul, h1, h1, smul_eq_mul] at h4
  convert h4 using 3
  · ext k
    by_cases hk : k = i
    · subst hk
      simp [m']
    · simp [m', hk]
  · simp [m']

/-- **The largest eigenvalue contributes to the loops**, if it contributes to all ends. -/
theorem sum_loopNumber_ne_zero_of_number {c w : ℂ} (hw : c * w ^ 4 = 1)
    (hX : ∀ j m, (S.number (m + 1 + Pi.single j 4) : ℂ) = c * S.number (m + 1))
    (h : ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) * S.number (1 + fun j => (r j).val) ≠ 0) :
    ∑ r : I → ZMod 4, w ^ (∑ j, (r j).val) * S.loopNumber (1 + fun j => (r j).val) ≠ 0 :=
  S.sum_loopNumber_ne_zero hw hX (fun i m => loopNumber_eq_mul hw hX h i (m + 1)) h

end FurtherProofs.PropertyP.NetSigns
