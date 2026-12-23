/-
Undoing an isotopy of space on a cobordism whose ends it fixes.
-/
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Motions of the slab from motions of space

If a compactly supported isotopy of space fixes the two ends of a link cobordism throughout, the
image of the cobordism under the end of the isotopy, height by height, goes back to it by a motion
of the slab that rests at the two boundary levels: away from them the isotopy is run backwards,
next to them only cylinders over the ends are moved.

## Main results

* `Knot.LinkCobordism.exists_slabFamily_undo`: the motion.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot.LinkCobordism

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, E3) E3 n₀} {L₁ : Link 𝓘(ℝ, E3) E3 n₁}

/-- **The motion back.** -/
theorem exists_slabFamily_undo (S : LinkCobordism L₀ L₁) {Θ : ℝ → E3 → E3}
    (hΘ : Manifold.IsSupportedFamily univ Θ) (h₀ : ∀ s i t, Θ s (L₀ i t) = L₀ i t)
    (h₁ : ∀ s i t, Θ s (L₁ i t) = L₁ i t) {h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3}
    (hh : ∀ x, h x = Θ 1 x) :
    ∃ ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (E3 × ℝ) => ψ p.1 p.2) ∧ (∀ p, ψ 0 p = p) ∧
      (∀ u p, p.2 ≤ 0 ∨ 1 ≤ p.2 → ψ u p = p) ∧
      ψ 1 '' (spaceProd h '' S.carrier) = S.carrier := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨ε₀, hε₀, hb⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, ht⟩ := S.top'
  obtain ⟨ε, hε, hεb, hεt, hεh⟩ : ∃ ε > 0, ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ 1 / 2 :=
    ⟨min (min ε₀ ε₁) (1 / 2), lt_min (lt_min hε₀ hε₁) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  set b : ℝ → ℝ := fun τ =>
    smoothStep (ε / 4) (ε / 2) τ * (1 - smoothStep (1 - ε / 2) (1 - ε / 4) τ) with hbdef
  have hbs : ContDiff ℝ ∞ b :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  have hbend : ∀ τ, τ ≤ 0 ∨ 1 ≤ τ → b τ = 0 := fun τ hτ => by
    rcases hτ with hτ | hτ
    · simp [b, smoothStep_of_le (show ε / 4 < ε / 2 by linarith) (by linarith : τ ≤ ε / 4)]
    · simp [b, smoothStep_of_ge (show 1 - ε / 2 < 1 - ε / 4 by linarith)
        (by linarith : 1 - ε / 4 ≤ τ)]
  have hbmid : ∀ τ, ε / 2 ≤ τ → τ ≤ 1 - ε / 2 → b τ = 1 := fun τ h1 h2 => by
    simp [b, smoothStep_of_ge (show ε / 4 < ε / 2 by linarith) h1,
      smoothStep_of_le (show 1 - ε / 2 < 1 - ε / 4 by linarith) h2]
  have ha : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => (p.1 * b p.2.2, p.2.1) :=
    (contDiff_fst.mul (hbs.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd)
  have hs : ∀ {Ω : ℝ → E3 → E3}, ContDiff ℝ ∞ (Function.uncurry Ω) →
      ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) => ((Ω (p.1 * b p.2.2) p.2.1, p.2.2) : E3 × ℝ) :=
    fun hΩ => (hΩ.comp ha).prodMk (contDiff_snd.comp contDiff_snd)
  let ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ) := fun u =>
    { toFun := fun p => (Θ' (u * b p.2) p.1, p.2)
      invFun := fun p => (Θ (u * b p.2) p.1, p.2)
      left_inv := fun p => Prod.ext (hinv _ _).2 rfl
      right_inv := fun p => Prod.ext (hinv _ _).1 rfl
      contMDiff_toFun := contMDiff_iff_contDiff.2
        ((hs hΘ'.1).comp (contDiff_const.prodMk contDiff_id))
      contMDiff_invFun := contMDiff_iff_contDiff.2
        ((hs hΘ.1).comp (contDiff_const.prodMk contDiff_id)) }
  have hψ : ∀ u p, ψ u p = (Θ' (u * b p.2) p.1, p.2) := fun _ _ => rfl
  refine ⟨ψ, hs hΘ'.1, fun p => ?_, fun u p hp => ?_, ?_⟩
  · rw [hψ, zero_mul, hΘ'.2.1]
  · rw [hψ, hbend _ hp, mul_zero, hΘ'.2.1]
  · rw [image_image]
    refine (image_congr fun p hp => ?_).trans (image_id' _)
    rw [hψ, spaceProd_apply, hh, one_mul]
    refine Prod.ext ?_ rfl
    show Θ' (b p.2) (Θ 1 p.1) = p.1
    have hfix : ∀ {m : ℕ} (M : Link 𝓘(ℝ, E3) E3 m), (∀ s i t, Θ s (M i t) = M i t) →
        p.1 ∈ M.carrier → Θ' (b p.2) (Θ 1 p.1) = p.1 := fun M hM hp => by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hp
      rw [← e, hM, show Θ' (b p.2) (M i t) = Θ' (b p.2) (Θ (b p.2) (M i t)) by rw [hM],
        (hinv _ _).1]
    by_cases h1 : p.2 < ε / 2
    · exact hfix L₀ h₀ (((hb p.2 (by linarith)).1 p.1).1 hp)
    by_cases h2 : 1 - ε / 2 < p.2
    · exact hfix L₁ h₁ (((ht p.2 (by linarith)).1 p.1).1 hp)
    rw [hbmid p.2 (not_lt.1 h1) (not_lt.1 h2), (hinv _ _).1]

end Knot.LinkCobordism

end
