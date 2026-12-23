/-
Motions of the levels of the box of a framed tangle.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Motions of the levels of a box

A family of diffeomorphisms of the plane moves all levels of a box, each of them by the stage that a
function of the height tells.

## Main definitions

* `FurtherNotions.KirbySteps.boxMotion`: this map.
-/

open Set Function Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

variable {O : Set (ℝ × ℝ)} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {χ : ℝ → ℝ}

/-- The map of space that moves the level of height `z` by the stage `χ z` of a family of maps of
the plane. -/
def boxMotion (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) (χ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((Θ (χ p.2.2) (p.1, p.2.1)).1, (Θ (χ p.2.2) (p.1, p.2.1)).2, p.2.2)

/-- A point that the stage of its level does not move stays where it is. -/
theorem boxMotion_of_eq {p : ℝ × ℝ × ℝ} (h : Θ (χ p.2.2) (p.1, p.2.1) = (p.1, p.2.1)) :
    boxMotion Θ χ p = p :=
  Prod.ext (Prod.ext_iff.1 h).1 (Prod.ext (Prod.ext_iff.1 h).2 rfl)

/-- A point that the stage of its level moves by `e` is moved by `e` within its level. -/
theorem boxMotion_of_eq_add {p : ℝ × ℝ × ℝ} {e : ℝ × ℝ}
    (h : Θ (χ p.2.2) (p.1, p.2.1) = (p.1, p.2.1) + e) :
    boxMotion Θ χ p = p + (e.1, e.2, 0) :=
  Prod.ext (Prod.ext_iff.1 h).1 (Prod.ext (Prod.ext_iff.1 h).2 (add_zero _).symm)

/-- The motion of the levels is smooth. -/
theorem contDiff_boxMotion (hΘ : ContDiff ℝ ∞ (uncurry Θ)) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (boxMotion Θ χ) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Θ (χ p.2.2) (p.1, p.2.1) :=
    hΘ.comp ((hχ.comp contDiff_snd.snd).prodMk (contDiff_fst.prodMk contDiff_snd.fst))
  exact h.fst.prodMk (h.snd.prodMk contDiff_snd.snd)

/-- The motion of the levels has a smooth left inverse. -/
theorem exists_inverse_boxMotion (hΘ : IsSupportedFamily O Θ) (hχ : ContDiff ℝ ∞ χ) :
    ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Ψ ∧ LeftInverse Ψ (boxMotion Θ χ) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨boxMotion Θ' χ, contDiff_boxMotion hΘ'.1 hχ, fun p => ?_⟩
  have h := (hinv (χ p.2.2) (p.1, p.2.1)).1
  exact Prod.ext (Prod.ext_iff.1 h).1 (Prod.ext (Prod.ext_iff.1 h).2 rfl)

/-- The motion of the levels is injective. -/
theorem injective_boxMotion (hΘ : IsSupportedFamily O Θ) (hχ : ContDiff ℝ ∞ χ) :
    Injective (boxMotion Θ χ) :=
  let ⟨_, _, h⟩ := exists_inverse_boxMotion hΘ hχ
  h.injective

/-- The differential of the motion of the levels is injective. -/
theorem injective_fderiv_boxMotion (hΘ : IsSupportedFamily O Θ) (hχ : ContDiff ℝ ∞ χ)
    (p : ℝ × ℝ × ℝ) : Injective (fderiv ℝ (boxMotion Θ χ) p) := by
  obtain ⟨Ψ, hΨ, h⟩ := exists_inverse_boxMotion hΘ hχ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have e : (fderiv ℝ Ψ (boxMotion Θ χ p)).comp (fderiv ℝ (boxMotion Θ χ) p) =
      ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp p (hΨ.differentiable hn _)
      ((contDiff_boxMotion hΘ.1 hχ).differentiable hn p), h.comp_eq_id, fderiv_id]
  exact LeftInverse.injective (g := fderiv ℝ Ψ (boxMotion Θ χ p)) fun v => DFunLike.congr_fun e v

/-- Where a segment is moved by a translation, so is its direction. -/
theorem fderiv_boxMotion_apply (hΘ : IsSupportedFamily O Θ) (hχ : ContDiff ℝ ∞ χ)
    {p v w : ℝ × ℝ × ℝ} (h : ∀ᶠ r : ℝ in nhds 0, boxMotion Θ χ (p + r • v) = p + r • v + w) :
    fderiv ℝ (boxMotion Θ χ) p v = v := by
  have h1 : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    rwa [one_smul] at h0
  have h2 : HasFDerivAt (boxMotion Θ χ) (fderiv ℝ (boxMotion Θ χ) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((contDiff_boxMotion hΘ.1 hχ).differentiable (by simp) p).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  exact h3.unique (HasDerivAt.congr_of_eventuallyEq (h1.add_const w) h)

end FurtherNotions.KirbySteps

end
