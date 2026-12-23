/-
Flattened tetrahedra whose vertices are put in another order.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Cover
import Canon.FurtherNotions.ReorderedFlattening

/-!
# Flattenings with reordered vertices

Every order of the vertices of a flattened tetrahedron gives one flattening.

## Main results

* `FurtherNotions.isReordering_trans`
* `FurtherNotions.existsUnique_isReordering`
-/

noncomputable section

open Complex FurtherTheory.FlattenedBlochGroup FlattenedBloch
open scoped Real

namespace FurtherNotions

variable {F G H : Flattening} {σ σ' : Equiv.Perm (Fin 4)}

/-- A permutation of the vertices permutes the pairs of opposite edges. -/
theorem exists_edgePair : ∀ σ : Equiv.Perm (Fin 4), ∃ τ : Equiv.Perm (Fin 3),
    ∀ a b, a ≠ b → edgePair (σ a) (σ b) = τ (edgePair a b) := by
  decide +kernel

/-- The vertex `0` lies on one edge of each pair. -/
theorem exists_edgePair_eq : ∀ i : Fin 3, ∃ b : Fin 4, 0 ≠ b ∧ edgePair 0 b = i := by
  decide

theorem isReordering_iff {τ : Equiv.Perm (Fin 3)}
    (hτ : ∀ a b, a ≠ b → edgePair (σ a) (σ b) = τ (edgePair a b)) :
    IsReordering σ F G ↔
      ∀ i, G.logParam (τ i) = (Equiv.Perm.sign σ : ℤ) • F.logParam i := by
  refine ⟨fun h i => ?_, fun h a b hab => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := exists_edgePair_eq i
    rw [← hτ 0 b hb]
    exact h 0 b hb
  · rw [Flattening.edgeParam, hτ a b hab]
    exact h _

/-- The order in which the vertices stand. -/
theorem isReordering_one : IsReordering 1 F F := fun a b _ => by simp

/-- **Orders compose.** -/
theorem isReordering_trans (h : IsReordering σ F G) (h' : IsReordering σ' G H) :
    IsReordering (σ' * σ) F H := fun a b hab => by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h' _ _ (σ.injective.ne hab), h a b hab,
    smul_smul, Equiv.Perm.sign_mul, Units.val_mul]

/-- An exchange of two vertices exchanges two pairs of opposite edges. -/
theorem exists_swap : ∀ a b : Fin 4, a ≠ b → ∀ τ : Equiv.Perm (Fin 3),
    (∀ c d, c ≠ d → edgePair (Equiv.swap a b c) (Equiv.swap a b d) = τ (edgePair c d)) →
      τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 := by
  decide +kernel

/-- An exchange of two vertices of a flattening. -/
theorem exists_isReordering_swap (F : Flattening) {a b : Fin 4} (hab : a ≠ b) :
    ∃ G, IsReordering (Equiv.swap a b) F G := by
  obtain ⟨τ, hτ⟩ := exists_edgePair (Equiv.swap a b)
  obtain ⟨z, p, q, r, h₀, h₁, h₂, h⟩ :=
    range_logParam.subset (Set.mem_range_self F)
  have hz := z.2.1
  have hz₁ := z.2.2
  have hz' : 1 - z.1 ≠ 0 := sub_ne_zero.2 hz₁.symm
  have hz'' : z.1 - 1 ≠ 0 := sub_ne_zero.2 hz₁
  have neg : ∀ {w c c' : ℂ} {n : ℤ}, w = log c + n * π * I → c * c' = 1 →
      ∃ m : ℤ, -w = log c' + m * π * I := fun {w c c' n} hw hc => by
    obtain ⟨m, hm⟩ := exists_eq_log_add (w := -log c) (c := c')
      (by rw [exp_neg, exp_log (left_ne_zero_of_mul_eq_one hc), inv_eq_of_mul_eq_one_right hc])
    exact ⟨m - n, by push_cast; linear_combination hm - hw⟩
  suffices key : (fun i => -F.logParam (τ.symm i)) ∈ Set.range Flattening.logParam by
    obtain ⟨G, hG⟩ := key
    exact ⟨G, (isReordering_iff hτ).2 fun i => by simp [hG, Equiv.Perm.sign_swap hab]⟩
  rw [range_logParam]
  have hsum : -F.logParam 0 + -F.logParam 1 + -F.logParam 2 = 0 := by linear_combination -h
  rcases exists_swap a b hab τ hτ with rfl | rfl | rfl
  · obtain ⟨p', hp⟩ := neg h₁ (c' := 1 - z.1) (by field_simp)
    obtain ⟨q', hq⟩ := neg h₀ (c' := 1 / (1 - (1 - z.1))) (by rw [sub_sub_cancel]; field_simp)
    obtain ⟨r', hr⟩ := neg h₂ (c' := 1 - 1 / (1 - z.1)) (by field_simp; ring)
    exact ⟨⟨1 - z.1, hz', by simpa using hz⟩, p', q', r', hp, hq, hr, by
      show -F.logParam 1 + -F.logParam 0 + -F.logParam 2 = 0
      linear_combination hsum⟩
  · obtain ⟨p', hp⟩ := neg h₀ (c' := 1 / z.1) (by field_simp)
    obtain ⟨q', hq⟩ := neg h₂ (c' := 1 / (1 - 1 / z.1)) (by field_simp)
    obtain ⟨r', hr⟩ := neg h₁ (c' := 1 - 1 / (1 / z.1)) (by field_simp)
    exact ⟨⟨1 / z.1, one_div_ne_zero hz, by simpa using hz₁⟩, p', q', r', hp, hq, hr, by
      show -F.logParam 0 + -F.logParam 2 + -F.logParam 1 = 0
      linear_combination hsum⟩
  · obtain ⟨p', hp⟩ := neg h₂ (c' := z.1 / (z.1 - 1)) (by field_simp)
    obtain ⟨q', hq⟩ := neg h₁ (c' := 1 / (1 - z.1 / (z.1 - 1))) (by field_simp; ring)
    obtain ⟨r', hr⟩ := neg h₀ (c' := 1 - 1 / (z.1 / (z.1 - 1))) (by field_simp; ring)
    exact ⟨⟨z.1 / (z.1 - 1), div_ne_zero hz hz'', fun e => by
        rw [div_eq_one_iff_eq hz''] at e
        exact one_ne_zero (by linear_combination e)⟩, p', q', r', hp, hq, hr, by
      show -F.logParam 2 + -F.logParam 1 + -F.logParam 0 = 0
      linear_combination hsum⟩

/-- **Every order of the vertices gives one flattening.** -/
theorem existsUnique_isReordering (σ : Equiv.Perm (Fin 4)) (F : Flattening) :
    ∃! G, IsReordering σ F G := by
  refine existsUnique_of_exists_of_unique ?_ fun G G' h h' => ?_
  · induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨F, isReordering_one⟩
    | swap_mul σ a b hab ih =>
      obtain ⟨G, hG⟩ := ih
      obtain ⟨H, hH⟩ := exists_isReordering_swap G hab
      exact ⟨H, isReordering_trans hG hH⟩
  · obtain ⟨τ, hτ⟩ := exists_edgePair σ
    refine logParam_injective (funext fun i => ?_)
    obtain ⟨j, rfl⟩ := τ.surjective i
    rw [(isReordering_iff hτ).1 h, (isReordering_iff hτ).1 h']

end FurtherNotions

end
