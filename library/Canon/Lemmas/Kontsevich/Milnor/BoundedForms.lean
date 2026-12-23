/-
String pictures whose forms are continuous and bounded on the common heights of their edges.
-/
import Canon.Lemmas.Kontsevich.Milnor.FormBound

/-!
# String pictures with bounded forms

The form of a pair of edges of a string picture is the coefficient of `dt` in
`d log (z_e - z_f)`.  In the picture of a Morse string link it is unbounded near the critical
points, but in the picture cut off near the ends of its edges the forms are continuous on the
common heights of their two edges and bounded there.

## Main definitions

* `StringPicture.HasBoundedForms`: the forms are continuous on the common heights and bounded.

## Main results

* `StringPicture.IsMorseLike.exists_hasBoundedForms_trunc`: the cut-off picture of a Morse
  string link with different end points of the strings has bounded forms.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

namespace StringPicture

variable {m : ℕ} (N : StringPicture m)

/-- The forms of the string picture are continuous on the common heights of their two edges,
and bounded by `C` there. -/
structure HasBoundedForms (C : ℝ) : Prop where
  /-- The form of a pair of edges is continuous on the common heights of the two edges. -/
  continuousOn : ∀ q : Fin N.c × Fin N.c,
    ContinuousOn (N.form q) {t | N.Alive q.1 t ∧ N.Alive q.2 t}
  /-- The form of a pair of edges is bounded on the common heights of the two edges. -/
  norm_le : ∀ (q : Fin N.c × Fin N.c) (t : ℝ), N.Alive q.1 t → N.Alive q.2 t → ‖N.form q t‖ ≤ C

/-- The forms of the picture of a Morse string link with different end points of the strings,
cut off at the distance `η > 0` from the ends of its edges, are continuous on the common heights
of their two edges and bounded. -/
theorem IsMorseLike.exists_hasBoundedForms_trunc {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}
    (hM : M.IsMorseLike h p) (hp : Function.Injective p) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, (M.trunc η).HasBoundedForms C := by
  obtain ⟨C, hC, hb⟩ := hM.exists_form_bound hp
  have hal : ∀ e t, (M.trunc η).Alive e t → M.Alive e t ∧ η < t - M.lo e ∧ η < M.hi e - t := by
    intro e t ht
    have h1 : M.lo e + η < t := ht.1
    have h2 : t < M.hi e - η := ht.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hform : ∀ e t, (M.trunc η).form (e, e) t = 0 := fun e t => by
    change (deriv (M.pos e) t - deriv (M.pos e) t) / (M.pos e t - M.pos e t) = 0
    rw [sub_self, zero_div]
  have hsqrt : 0 < Real.sqrt η := Real.sqrt_pos.2 hη
  have hpos : 0 ≤ C * (4 * (Real.sqrt η)⁻¹ + 2 * η⁻¹) :=
    mul_nonneg hC.le (add_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hsqrt.le))
      (mul_nonneg (by norm_num) (inv_nonneg.2 hη.le)))
  refine ⟨C * (4 * (Real.sqrt η)⁻¹ + 2 * η⁻¹), fun q => ?_, fun q t h1 h2 => ?_⟩
  · obtain ⟨e, f⟩ := q
    by_cases hef : e = f
    · subst hef
      have h0 : (M.trunc η).form (e, e) = fun _ => 0 := funext (hform e)
      rw [h0]
      exact continuousOn_const
    · exact (hM.continuousOn_form hef).mono fun t ht => ⟨(hal e t ht.1).1, (hal f t ht.2).1⟩
  · obtain ⟨e, f⟩ := q
    obtain ⟨hae, he1, he2⟩ := hal e t h1
    obtain ⟨haf, hf1, hf2⟩ := hal f t h2
    by_cases hef : e = f
    · subst hef
      rw [hform e t, norm_zero]
      exact hpos
    · have hinv : ∀ x : ℝ, η < x → (Real.sqrt x)⁻¹ ≤ (Real.sqrt η)⁻¹ := fun x hx =>
        inv_anti₀ hsqrt (Real.sqrt_le_sqrt hx.le)
      have hw : ∀ g, η < t - M.lo g → η < M.hi g - t →
          M.edgeWeight g t ≤ 2 * (Real.sqrt η)⁻¹ := by
        intro g hg1 hg2
        change (Real.sqrt (t - M.lo g))⁻¹ + (Real.sqrt (M.hi g - t))⁻¹ ≤ _
        linarith [hinv _ hg1, hinv _ hg2]
      have htip : ∀ g g', η < t - M.lo g → η < M.hi g - t → M.tipWeight g g' t ≤ η⁻¹ := by
        intro g g' hg1 hg2
        unfold tipWeight
        split_ifs with hgg
        · refine inv_anti₀ hη ?_
          change η ≤ |t - (if M.up g then M.hi g else M.lo g)|
          split_ifs
          · rw [abs_sub_comm]
            exact hg2.le.trans (le_abs_self _)
          · exact hg1.le.trans (le_abs_self _)
        · exact inv_nonneg.2 hη.le
      refine (hb e f t hef hae haf).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      linarith [hw e he1 he2, hw f hf1 hf2, htip e f he1 he2, htip f e hf1 hf2]

end StringPicture

end Milnor

end Kontsevich

end
