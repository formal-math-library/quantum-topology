/-
Four more letters at one end of a block.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.BlockWords

/-!
# Loops at the base point

At every end of a block, words lead to a base point or come from it.  If four letters lead from the
base point back to it, then the sum over all words is multiplied by a constant when the words at one
end get four more letters.

## Main result

* `FurtherProofs.PropertyP.blockSum_update_add_four`
-/

open Finset Function

namespace FurtherProofs.PropertyP

open scoped Classical in
/-- **Four more letters** at an end `e₀` at which the words begin at the base point. -/
theorem blockSum_update_add_four {E K Y : Type*} [Fintype E] [DecidableEq E] [Fintype Y]
    {C : E → Type*} [∀ e, Fintype (C e)] {start stop : ∀ e, C e → K} {σ : E → ℤˣ} {o : K}
    {k : Y → E → K} {g : Y → (∀ e, List (C e)) → ℂ} {next : K → K} {e₀ : E}
    (hC : ∀ c, stop e₀ c = next (start e₀ c)) (ho : next^[4] o = o) (he : σ e₀ = -1)
    {χ : List (C e₀) → ℂ} (hg : ∀ (y : Y) (c : List (C e₀)) (u : ∀ e, List (C e)),
      IsWalk (start e₀) (stop e₀) o c o → c.length = 4 →
      (∀ e, IsWalk (start e) (stop e) (if σ e = 1 then k y e else o) (u e)
        (if σ e = 1 then o else k y e)) → g y (update u e₀ (c ++ u e₀)) = χ c * g y u)
    (m : E → ℕ) : blockSum start stop σ o k g (update m e₀ (m e₀ + 4)) =
      (∑ z : Fin 4 → C e₀, if IsWalk (start e₀) (stop e₀) o (List.ofFn z) o
        then χ (List.ofFn z) else 0) * blockSum start stop σ o k g m := by
  obtain rfl : ‹DecidableEq E› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h0 : ¬ (-1 : ℤˣ) = 1 := by decide
  have h1 : ∑ z : Fin 4 → C e₀, (if IsWalk (start e₀) (stop e₀) o (List.ofFn z) o
      then χ (List.ofFn z) else 0) = ∑ c ∈ words (C e₀) 4,
        if IsWalk (start e₀) (stop e₀) o c o then χ c else 0 := by
    simp [words]
  simp only [blockSum]
  rw [h1, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  let F (u : ∀ e, List (C e)) : ℂ := if ∀ e, IsWalk (start e) (stop e)
    (if σ e = 1 then k y e else o) (u e) (if σ e = 1 then o else k y e) then g y u else 0
  rw [sum_ofFn_eq _ F, sum_ofFn_eq _ F, sum_mul_sum, ← sum_product']
  symm
  refine sum_bij' (fun c _ => update c.2 e₀ (c.1 ++ c.2 e₀))
    (fun u _ => ((u e₀).take 4, update u e₀ ((u e₀).drop 4))) (fun c hc => ?_) (fun u hu => ?_)
    (fun c hc => ?_) (fun u hu => by simp) fun c hc => ?_
  · have h2 := fun e => mem_words.1 (Fintype.mem_piFinset.1 (mem_product.1 hc).2 e)
    refine Fintype.mem_piFinset.2 fun e => mem_words.2 ?_
    obtain rfl | h4 := eq_or_ne e e₀
    · simp [h2 e, mem_words.1 (mem_product.1 hc).1, add_comm]
    · simpa [h4] using h2 e
  · have h2 := fun e => mem_words.1 (Fintype.mem_piFinset.1 hu e)
    have h3 := h2 e₀
    rw [update_self] at h3
    refine mem_product.2
      ⟨mem_words.2 (by simp [h3]), Fintype.mem_piFinset.2 fun e => mem_words.2 ?_⟩
    obtain rfl | h4 := eq_or_ne e e₀
    · simp [h3]
    · simpa [h4] using h2 e
  · have h2 := mem_words.1 (mem_product.1 hc).1
    refine Prod.ext ?_ ?_ <;> simp [← h2]
  · obtain ⟨c, u⟩ := c
    have h2 := mem_words.1 (mem_product.1 hc).1
    dsimp only [F] at h2 ⊢
    have h3 : (∀ e, IsWalk (start e) (stop e) (if σ e = 1 then k y e else o)
        (update u e₀ (c ++ u e₀) e) (if σ e = 1 then o else k y e)) ↔
        IsWalk (start e₀) (stop e₀) o c o ∧ ∀ e, IsWalk (start e) (stop e)
          (if σ e = 1 then k y e else o) (u e) (if σ e = 1 then o else k y e) := by
      have h4 : IsWalk (start e₀) (stop e₀) o (c ++ u e₀) (k y e₀) ↔
          IsWalk (start e₀) (stop e₀) o c o ∧ IsWalk (start e₀) (stop e₀) o (u e₀) (k y e₀) := by
        refine isWalk_append.trans ⟨?_, fun h => ⟨o, h⟩⟩
        rintro ⟨r, h, h'⟩
        obtain rfl : r = o := by rw [← h.iterate_length hC, h2, ho]
        exact ⟨h, h'⟩
      refine ⟨fun h => ?_, fun h e => ?_⟩
      · have h5 := h e₀
        rw [he, if_neg h0, if_neg h0, update_self, h4] at h5
        refine ⟨h5.1, fun e => ?_⟩
        obtain rfl | h6 := eq_or_ne e e₀
        · rw [he, if_neg h0, if_neg h0]
          exact h5.2
        · simpa only [update_of_ne h6] using h e
      · obtain rfl | h6 := eq_or_ne e e₀
        · have h5 := h.2 e
          rw [he, if_neg h0, if_neg h0] at h5 ⊢
          rw [update_self, h4]
          exact ⟨h.1, h5⟩
        · simpa only [update_of_ne h6] using h.2 e
    simp only [h3]
    by_cases h4 : IsWalk (start e₀) (stop e₀) o c o
    · by_cases h5 : ∀ e, IsWalk (start e) (stop e) (if σ e = 1 then k y e else o) (u e)
          (if σ e = 1 then o else k y e)
      · rw [if_pos h4, if_pos h5, if_pos ⟨h4, h5⟩, hg y c u h4 h2 h5]
      · rw [if_neg h5, mul_zero, if_neg fun h => h5 h.2]
    · rw [if_neg h4, zero_mul, if_neg fun h => h4 h.1]

end FurtherProofs.PropertyP
