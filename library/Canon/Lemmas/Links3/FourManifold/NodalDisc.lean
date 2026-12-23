/-
A disc of the complex plane which crosses itself once.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The nodal disc

The nodal cubic `x ↦ (x², x³ - x / 4)` of `ℂ × ℂ` is an immersed disc that crosses itself once,
transversally: it passes through the point `(1 / 4, 0)` at `x = 1 / 2` and at `x = -1 / 2`.

## Main definitions and results

* `Published3.FourManifold.nodalTube`: the nodal disc with its normal planes.
* `Published3.FourManifold.nodalTube_eq_iff`: the disc has one double point.
* `Published3.FourManifold.bijective_mfderiv_nodalTube`: the thickened disc is immersed near the
  disc.
* `Published3.FourManifold.exists_mfderiv_nodalTube_add`: the two sheets are transverse.
-/

open Function Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace Published3.FourManifold

/-- The nodal disc with its normal planes. -/
def nodalTube (p : ℂ × ℂ) : ℂ × ℂ := (p.1 ^ 2 + 4 * p.2, p.1 ^ 3 - p.1 / 4 + 6 * p.1 * p.2)

/-- Two different points of the plane have the same image exactly when they are `1 / 2` and
`-1 / 2`. -/
theorem nodalTube_eq_iff {x y : ℂ} (hne : x ≠ y) :
    nodalTube (x, 0) = nodalTube (y, 0) ↔ x = 1 / 2 ∧ y = -1 / 2 ∨ x = -1 / 2 ∧ y = 1 / 2 := by
  simp only [nodalTube, mul_zero, add_zero, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain rfl : y = -x := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1.symm with h | h
      exacts [absurd h.symm hne, h]
    have hx : x ≠ 0 := fun hx => hne (by simp [hx])
    have h3 : (x - 1 / 2) * (x + 1 / 2) = 0 := by
      refine (mul_eq_zero.1 (?_ : 2 * x * ((x - 1 / 2) * (x + 1 / 2)) = 0)).resolve_left
        (by simp [hx])
      linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · left
      rw [sub_eq_zero.1 h]
      norm_num
    · right
      rw [eq_neg_of_add_eq_zero_left h]
      norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- The thickened disc is smooth. -/
theorem contDiff_nodalTube : ContDiff ℝ ∞ nodalTube := by
  unfold nodalTube
  fun_prop

/-- The differential of the thickened disc. -/
theorem mfderiv_nodalTube (p v : ℂ × ℂ) : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) nodalTube p v =
    (2 * p.1 * v.1 + 4 * v.2, (3 * p.1 ^ 2 - 1 / 4 + 6 * p.2) * v.1 + 6 * p.1 * v.2) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h : HasFDerivAt nodalTube _ p := ((h1.pow 2).add (h2.const_mul 4)).prodMk
    (((h1.pow 3).sub (h1.mul_const (1 / 4))).add ((h1.const_mul 6).mul h2) |>.congr_of_eventuallyEq
      (.of_forall fun p => by simp; ring))
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ nodalTube p v = _
  rw [h.fderiv]
  refine Prod.ext ?_ ?_
  · simp
  · simp
    ring

/-- The thickened disc is immersed where the fibre has radius `1 / 24`. -/
theorem bijective_mfderiv_nodalTube {p : ℂ × ℂ} (hp : p.2 ∈ ball (0 : ℂ) (1 / 24)) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) nodalTube p) := by
  have hdet : 1 - 24 * p.2 ≠ 0 := fun h => by
    have h1 : p.2 = 1 / 24 := by linear_combination -(1 / 24) * h
    rw [h1, mem_ball_zero_iff] at hp
    norm_num at hp
  have h : Bijective fun v : ℂ × ℂ =>
      (2 * p.1 * v.1 + 4 * v.2, (3 * p.1 ^ 2 - 1 / 4 + 6 * p.2) * v.1 + 6 * p.1 * v.2) := by
    refine bijective_iff_has_inverse.2 ⟨fun w => ((6 * p.1 * w.1 - 4 * w.2) / (1 - 24 * p.2),
      (2 * p.1 * w.2 - (3 * p.1 ^ 2 - 1 / 4 + 6 * p.2) * w.1) / (1 - 24 * p.2)),
      fun v => Prod.ext ((div_eq_iff hdet).2 (by ring)) ((div_eq_iff hdet).2 (by ring)),
      fun w => Prod.ext ?_ ?_⟩ <;>
    · simp only
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact (div_eq_iff hdet).2 (by ring)
  rwa [← funext (mfderiv_nodalTube p)] at h

/-- The two sheets at the double point are transverse. -/
theorem exists_mfderiv_nodalTube_add {x y : ℂ} (h : x = 1 / 2 ∧ y = -1 / 2 ∨ x = -1 / 2 ∧ y = 1 / 2)
    (w : ℂ × ℂ) : ∃ u v : ℂ,
    (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) nodalTube (x, 0) (u, 0)) +
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) nodalTube (y, 0) (v, 0)) = w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨w.2 + w.1 / 2, w.2 - w.1 / 2, ?_⟩
    rw [mfderiv_nodalTube, mfderiv_nodalTube]
    refine Prod.ext ?_ ?_ <;> (simp; ring)
  · refine ⟨w.2 - w.1 / 2, w.2 + w.1 / 2, ?_⟩
    rw [mfderiv_nodalTube, mfderiv_nodalTube]
    refine Prod.ext ?_ ?_ <;> (simp; ring)

end Published3.FourManifold
