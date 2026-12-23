/-
Isotopies of the front face that keep the heights and move only a layer above the floor.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardFeet

/-!
# Motions of the levels of the front face

A family of diffeomorphisms of the plane moves all levels of the front face at once, up to a cut-off
function of the height.

## Main definitions

* `FurtherNotions.KirbySteps.levelMotion`: this motion.

## Main results

* `FurtherNotions.KirbySteps.isFaceIsotopy_levelMotion`: it is an isotopy of the front face when it
  rests over the handles on the floor and near the ceiling.
-/

open Set Function Metric Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

open RelativeHandlebody RelativeHandlebody.Handlebody

variable {O : Set (ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {χ : ℝ → ℝ}

/-- The motion of space that moves the level of height `z` by the stage `u * χ z` of a family of
maps of the plane. -/
def levelMotion (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (u : ℝ) (p : Space) : Space :=
  !₂[(Θ (u * χ (p 2)) (p 0, p 1)).1, (Θ (u * χ (p 2)) (p 0, p 1)).2, p 2]

/-- A point that the stage of its level does not move stays where it is. -/
theorem levelMotion_of_eq {u : ℝ} {p : Space} (h : Θ (u * χ (p 2)) (p 0, p 1) = (p 0, p 1)) :
    levelMotion Θ χ u p = p := by
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · rfl

/-- The motion of the levels is smooth in the parameter and the point. -/
theorem contDiff_levelMotion (hΘ : ContDiff ℝ ∞ (uncurry Θ)) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : ℝ × Space => levelMotion Θ χ q.1 q.2 := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (contDiff_piLp_apply (i := i) 2).comp contDiff_snd
  have h : ContDiff ℝ ∞ fun q : ℝ × Space => Θ (q.1 * χ (q.2 2)) (q.2 0, q.2 1) :=
    hΘ.comp ((contDiff_fst.mul (hχ.comp (hp 2))).prodMk ((hp 0).prodMk (hp 1)))
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · exact h.fst
  · exact h.snd
  · exact hp 2

/-- **Motions of levels are isotopies of the front face** when they rest over the handles on the
floor and near the ceiling. -/
theorem isFaceIsotopy_levelMotion {s t : ℕ} {h : ℝ} (hΘ : IsSupportedFamily O Θ)
    (hχ : ContDiff ℝ ∞ χ) (h0 : ∀ z ≤ 0, χ z = 0) (h1 : ∀ z, h - 1 / 4 ≤ z → χ z = 0)
    (hO : ∀ x ∈ O, 2 * s ≤ x.1) : IsFaceIsotopy s t h h (levelMotion Θ χ) where
  contDiff := contDiff_levelMotion hΘ.1 hχ
  zero := funext fun p => levelMotion_of_eq (by rw [zero_mul, hΘ.2.1])
  exists_inverse u := by
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨levelMotion Θ' χ u, (contDiff_levelMotion hΘ'.1 hχ).comp
      (contDiff_const.prodMk contDiff_id), fun p => ?_, fun p => ?_⟩
    · ext i
      have := (hinv (u * χ (p 2)) (p 0, p 1)).1
      fin_cases i
      · exact congrArg Prod.fst this
      · exact congrArg Prod.snd this
      · rfl
    · ext i
      have := (hinv (u * χ (p 2)) (p 0, p 1)).2
      fin_cases i
      · exact congrArg Prod.fst this
      · exact congrArg Prod.snd this
      · rfl
  floor u p hp := by
    obtain hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩ := hp
    · exact levelMotion_of_eq (by rw [h0 _ hp, mul_zero, hΘ.2.1])
    · refine levelMotion_of_eq (hΘ.eq_of_notMem _ fun hO' => ?_)
      have h2 := hO _ hO'
      have h3 := abs_le.1 (abs_apply_le hv 0)
      have h4 : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
      cases b
      · change 2 * (s : ℝ) ≤ 2 * i + 1 / 2 + v 0 / 8 at h2
        linarith
      · change 2 * (s : ℝ) ≤ 2 * i + 3 / 2 - v 0 / 8 at h2
        linarith
  ceiling := by
    refine ⟨fun _ => 0, (sub_self h).symm, fun u p hp => ?_⟩
    rw [raise_zero]
    refine levelMotion_of_eq ?_
    rw [h1, mul_zero, hΘ.2.1]
    obtain hp | ⟨_, ⟨i, hi, rfl⟩, b, v, hv, rfl⟩ := hp
    · change h ≤ p 2 at hp
      linarith
    · have h3 := abs_le.1 (abs_apply_le hv 2)
      have h4 : standardFoot i h b v 2 = h + v 2 / 8 := by cases b <;> rfl
      rw [h4]
      linarith

end FurtherNotions.KirbySteps

end
