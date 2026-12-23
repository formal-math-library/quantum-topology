/-
Composition of slides of handles.
-/
import Canon.Lemmas.FurtherTheory.HandleSlide.Slides

/-!
# One slide of handles after another

When a slide of handles ends at standard places, another slide can follow.  The handles then have
the numbers of their new places.

## Main definitions

* `FurtherTheory.joinPlaces π P P'`: the path `P` and then the path `P'`.

## Main results

* `FurtherTheory.SlidesAlong.trans`: composition.
-/

open FiniteTypeFoundations Function Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {π : Equiv.Perm (Fin n)}

/-- Two maps which move the handles, one after the other. -/
theorem MovesHandles.comp {f g : ℝ × ℝ → ℝ × ℝ} {Q : Fin n → ℝ × ℝ}
    (hf : MovesHandles (rowPlaces π) f) (hg : MovesHandles Q g) :
    MovesHandles (fun i => Q (π i)) fun p => g (f p) :=
  ⟨hg.1.comp hf.1, fun p hp => (congrArg g (hf.2.1 p hp)).trans (hg.2.1 p hp), fun i p hp => by
    refine (congrArg g (hf.2.2 i p hp)).trans ((hg.2.2 (π i) _ (add_mem_footRegion _ hp)).trans ?_)
    rw [add_assoc, footShift_add]⟩

/-- The path of places `P` in the first half of the time, then the path `P'` for the handles in the
order `π`. -/
def joinPlaces (π : Equiv.Perm (Fin n)) (P P' : I → Fin n → ℝ × ℝ) (τ : I) (i : Fin n) : ℝ × ℝ :=
  if (τ : ℝ) ≤ 1 / 2 then P (projIcc 0 1 zero_le_one (2 * τ)) i
  else P' (projIcc 0 1 zero_le_one (2 * τ - 1)) (π i)

variable {P P' : I → Fin n → ℝ × ℝ} {φ φ' : standardSurface n ≃ₜ standardSurface n}

/-- **One slide after another** is a slide. -/
theorem SlidesAlong.trans (h : SlidesAlong P φ) (h' : SlidesAlong P' φ') (h1 : P 1 = rowPlaces π) :
    SlidesAlong (joinPlaces π P P') (φ.trans φ') := by
  obtain ⟨Φ, hΦ, hΦ0, hφ⟩ := h
  obtain ⟨Ψ, hΨ, hΨ0, hφ'⟩ := h'
  refine ⟨⟨fun z => Ψ (projIcc 0 1 zero_le_one (2 * z.1 - 1),
    Φ (projIcc 0 1 zero_le_one (2 * z.1), z.2)), by fun_prop⟩,
    fun τ => ?_, fun p => ?_, fun q => ?_⟩
  · by_cases hτ : (τ : ℝ) ≤ 1 / 2
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * τ - 1) = 0 := projIcc_of_le_left _ (by linarith)
      have e' : joinPlaces π P P' τ = P (projIcc 0 1 zero_le_one (2 * τ)) :=
        funext fun i => if_pos hτ
      simp only [ContinuousMap.coe_mk, e, hΨ0, e']
      exact hΦ _
    · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * τ) = 1 := projIcc_of_right_le _ (by linarith)
      have e' : joinPlaces π P P' τ = fun i => P' (projIcc 0 1 zero_le_one (2 * τ - 1)) (π i) :=
        funext fun i => if_neg hτ
      simp only [ContinuousMap.coe_mk, e, e']
      exact MovesHandles.comp (h1 ▸ hΦ 1) (hΨ _)
  · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * (0 : I) - 1) = 0 :=
      projIcc_of_le_left _ (by norm_num)
    have e' : projIcc (0 : ℝ) 1 zero_le_one (2 * (0 : I)) = 0 := projIcc_of_le_left _ (by norm_num)
    simp only [ContinuousMap.coe_mk, e, e', hΨ0, hΦ0]
  · have e : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : I) - 1) = 1 :=
      projIcc_of_right_le _ (by norm_num)
    have e' : projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : I)) = 1 :=
      projIcc_of_right_le _ (by norm_num)
    simp only [ContinuousMap.coe_mk, e, e']
    exact (hφ' (φ q)).trans (congrArg _ (hφ q))

end FurtherTheory

end
