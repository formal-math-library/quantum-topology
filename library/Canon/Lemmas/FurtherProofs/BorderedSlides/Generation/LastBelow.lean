/-
Crossings with the last strand below a point.
-/
import Canon.Lemmas.BorderedFloer.ChordAlgebra.Resolutions
import Canon.Lemmas.FurtherProofs.BorderedSlides.Generation.Inversions

/-!
# The last strand below a point

Let a strand start at `x`, and let `p` be the last point below `x` whose strand ends at `x` or
above.  The two strands cross or not, and exchanging their ends changes this and the number of
inversions by one.  Every other way to add one crossing to a diagram in which they do not cross
leads to a diagram whose strand from `x` ends above the end of the strand from `p`.

## Main definition and results

* `FurtherProofs.Generation.IsLastBelow f x p`.
* `FurtherProofs.Generation.IsLastBelow.exists_raise`: adding the crossing.
* `FurtherProofs.Generation.IsLastBelow.eq_or_lt`: the other crossings.
-/

namespace FurtherProofs.Generation

open BorderedFloer Strand Finset

variable {n : ℕ}

/-- The strand from `p` is the last among those that start below `x` and end at `x` or above. -/
def IsLastBelow (f : Strand n) (x p : Fin n) : Prop :=
  p < x ∧ (∃ b, f.1 p = some b ∧ x ≤ b) ∧ ∀ q, p < q → q < x → ∀ b, f.1 q = some b → b < x

/-- If a strand runs from below `x` to `x` or above, then there is a last one. -/
theorem exists_isLastBelow {f : Strand n} {x c b : Fin n} (hc : c < x) (hb : f.1 c = some b)
    (hx : x ≤ b) : ∃ p, IsLastBelow f x p ∧ c ≤ p := by
  classical
  set S := univ.filter fun p => p < x ∧ ∃ b, f.1 p = some b ∧ x ≤ b
  have hS : c ∈ S := mem_filter.2 ⟨mem_univ _, hc, b, hb, hx⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.1 (S.max'_mem ⟨c, hS⟩)
  refine ⟨S.max' ⟨c, hS⟩, ⟨h1, h2, fun q hq hqx b' hb' => ?_⟩, S.le_max' c hS⟩
  by_contra hle
  exact hq.not_ge (S.le_max' q (mem_filter.2 ⟨mem_univ _, hqx, b', hb', not_lt.1 hle⟩))

namespace IsLastBelow

variable {h : Strand n} {x p t₁ t₂ : Fin n}

/-- **Adding a crossing** with the last strand below a point. -/
theorem exists_raise (hp : IsLastBelow h x p) (h₁ : h.1 p = some t₁) (h₂ : h.1 x = some t₂)
    (hlt : t₁ < t₂) : ∃ f : Strand n, (p, x) ∈ inversions f.value ∧
      (fun m => f.1 (Equiv.swap p x m)) = h.1 ∧ h.inv + 1 = f.inv ∧ f.source = h.source ∧
        f.target = h.target ∧ f.1 x = some t₁ ∧ f.1 p = some t₂ := by
  obtain ⟨hpx, ⟨b, hb, hxb⟩, hlast⟩ := hp
  obtain rfl : t₁ = b := Option.some.inj (h₁.symm.trans hb)
  obtain ⟨f, hf, hs, ht⟩ := exists_swap h₁ h₂ (hpx.le.trans (hxb.trans hlt.le)) hxb
  have hfx : f.1 x = some t₁ := by rw [hf]; simpa using h₁
  have hfp : f.1 p = some t₂ := by rw [hf]; simpa using h₂
  have hinv : (p, x) ∈ inversions f.value := by
    refine mem_inversions.2 ⟨hpx, ?_, ?_⟩ <;> simp [value, hfx, hfp, hlt]
  have hback : (fun m => f.1 (Equiv.swap p x m)) = h.1 := by
    rw [hf]
    funext m
    simp
  refine ⟨f, hinv, hback, ?_, hs, ht, hfx, hfp⟩
  have hv : swapValues f.value (p, x) = h.value := by
    have := value_smooth hinv
    rw [← this]
    exact congrArg Strand.value (Subtype.ext hback)
  rw [Strand.inv, Strand.inv, ← hv]
  refine card_inversions_swap_add_one f.value_injOn hinv fun j hj₁ hj₂ hj₃ _ => ?_
  have e : f.1 j = h.1 j := by
    rw [hf]
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne hj₁.ne' hj₂.ne]
  rcases hj : f.1 j with _ | b
  · simp [value, hj] at hj₃
  · have := hlast j hj₁ hj₂ b (e ▸ hj)
    simp [value, hj, hfx] at hj₃
    omega

/-- **The other crossings.**  A diagram from which `h` arises by undoing one inversion has that with
the last strand below `x` added, or its strand from `x` ends higher. -/
theorem eq_or_lt (hp : IsLastBelow h x p) (h₁ : h.1 p = some t₁) (h₂ : h.1 x = some t₂)
    (hlt : t₁ < t₂) {f : Strand n} {σ : Fin n × Fin n} (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) (hinv : h.inv + 1 = f.inv) :
    σ = (p, x) ∨ ∃ t, f.1 x = some t ∧ t₁ < t := by
  obtain ⟨m₂, m₁, e₁, e₂, hσ₁₂, hle, hm⟩ := exists_of_mem_inversions hσ
  have h₁' : h.1 σ.1 = some m₂ := by rw [← hf]; simpa using e₂
  have h₂' : h.1 σ.2 = some m₁ := by rw [← hf]; simpa using e₁
  have hother : ∀ m, m ≠ σ.1 → m ≠ σ.2 → h.1 m = f.1 m := fun m hm₁ hm₂ => by
    rw [← hf]
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne hm₁ hm₂]
  by_cases hx₁ : x = σ.1
  · subst hx₁
    obtain rfl := Option.some.inj (h₂.symm.trans h₁')
    exact .inr ⟨m₁, e₁, hlt.trans hm⟩
  by_cases hx₂ : x = σ.2
  · subst hx₂
    obtain rfl := Option.some.inj (h₂.symm.trans h₂')
    by_cases hp₁ : σ.1 = p
    · exact .inl (Prod.ext hp₁ rfl)
    refine .inr ⟨m₂, e₂, ?_⟩
    have hlt' : σ.1 < p := by
      refine lt_of_le_of_ne (not_lt.1 fun hlt' => ?_) hp₁
      exact (hp.2.2 σ.1 hlt' hσ₁₂ m₂ h₁').not_ge hle
    have hv : swapValues f.value σ = h.value := by
      rw [← value_smooth hσ]
      exact congrArg Strand.value (Subtype.ext hf)
    have hpf : f.1 p = some t₁ := (hother p hlt'.ne' hp.1.ne).symm.trans h₁
    have hne : t₁ ≠ m₂ := fun e => hp₁ (h.inj h₁' (e ▸ h₁))
    by_contra hle'
    refine not_between_of_card_inversions_swap hσ (by rw [hv]; exact hinv) hlt' hp.1 ?_ ?_
    · simp [value, hpf, e₂]
      omega
    · simp [value, hpf, e₁]
      omega
  · exact .inr ⟨t₂, (hother x hx₁ hx₂).symm.trans h₂, hlt⟩

end IsLastBelow

end FurtherProofs.Generation
