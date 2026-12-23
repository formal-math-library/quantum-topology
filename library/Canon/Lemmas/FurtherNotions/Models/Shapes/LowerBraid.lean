/-
Braids below the real axis.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidStack
import Canon.Models.StraightBraid

/-!
# Braids below the axis

The arcs of born annuli lie above the real axis of the disc.  Every permutation of the copies is
that of a braid which rests at both ends and meets the axis only at the places of the strands, so
that it passes by these arcs.

## Main results

* `Lasagna.exists_lowerBraid`: such a braid.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set

noncomputable section

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Every permutation of the copies is that of a braid below the axis** that rests before the
first and after the last time and is on the axis only at the places of strands of its component. -/
theorem exists_lowerBraid (σ : CablePerm k) :
    ∃ b : CableBraid k, b.perm = σ ∧ IsFlatBraid σ b.path ∧ ∀ a ρ,
      (b.path a ρ).im < 0 ∨ ∃ a' : Strand k, a'.1 = a.1 ∧ b.path a ρ = a'.point := by
  obtain ⟨R, hR, hle⟩ := exists_norm_point_le (k := k)
  let e := Fintype.equivFin (Strand k)
  let η : ℝ := (1 - R) / (Fintype.card (Strand k) + 1)
  have hη : 0 < η := div_pos (by linarith) (by positivity)
  -- the depth of each strand
  let depth : Strand k → ℝ := fun a => η * ((e a : ℕ) + 1)
  have hdepth : ∀ a, 0 < depth a ∧ depth a < 1 - R := fun a => by
    have h1 : ((e a : ℕ) : ℝ) + 1 ≤ (Fintype.card (Strand k) : ℝ) := by exact_mod_cast (e a).2
    refine ⟨by positivity, ?_⟩
    have h2 : η * ((Fintype.card (Strand k) : ℝ) + 1) = 1 - R :=
      div_mul_cancel₀ _ (by positivity)
    show η * _ < _
    nlinarith
  let s : ℝ → ℝ := fun ρ => 2 * ρ - 1
  let dip : ℝ → ℝ := fun ρ => s ρ * (1 - s ρ)
  let x : Strand k → ℝ → ℝ := fun a ρ =>
    (1 - s ρ) * a.point.re + s ρ * (σ.onStrands a).point.re
  let γ : Strand k → ℝ → ℂ := fun a ρ => ⟨x a ρ, -(depth a * dip ρ)⟩
  have hreal : ∀ a : Strand k, a.point = (a.point.re : ℂ) := fun a => by
    obtain ⟨j, n | n⟩ := a <;> simp [Strand.point]
  have hsc : ContDiff ℝ ∞ s := (contDiff_const.mul contDiff_id).sub contDiff_const
  have hγ : ∀ a, ContDiff ℝ ∞ (γ a) := fun a =>
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((((contDiff_const.sub hsc).mul contDiff_const).add (hsc.mul contDiff_const)).prodMk
        (contDiff_const.mul (hsc.mul (contDiff_const.sub hsc))).neg)
  have hunit : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, s ρ ∈ Icc (0 : ℝ) 1 := fun ρ hρ => by
    simp only [s, mem_Icc]
    constructor <;> linarith [hρ.1, hρ.2]
  have hpath : IsBraidPath σ γ := by
    refine ⟨hγ, fun a => ⟨?_, ?_⟩, fun a ρ hρ => ?_, fun a b ρ hρ hab h => ?_⟩
    · conv_rhs => rw [hreal a]
      apply Complex.ext <;> simp [γ, x, dip, s]
    · conv_rhs => rw [hreal (σ.onStrands a)]
      apply Complex.ext <;> norm_num [γ, x, dip, s]
    · obtain ⟨h0, h1⟩ := hunit ρ hρ
      have hd : 0 ≤ dip ρ ∧ dip ρ ≤ 1 := ⟨mul_nonneg h0 (by linarith), by
        simp only [dip]; nlinarith⟩
      have hx : |x a ρ| ≤ R := by
        have ha := (Complex.abs_re_le_norm _).trans (hle a)
        have hb := (Complex.abs_re_le_norm _).trans (hle (σ.onStrands a))
        rw [abs_le] at ha hb ⊢
        constructor <;> simp only [x] <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      show |x a ρ| + |-(depth a * dip ρ)| < 1
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hdepth a).1.le hd.1)]
      nlinarith [(hdepth a).1, (hdepth a).2, hd.1, hd.2]
    · obtain ⟨h0, h1⟩ := hunit ρ hρ
      have hre : x a ρ = x b ρ := congrArg Complex.re h
      rcases eq_or_ne (dip ρ) 0 with hd | hd
      · rcases mul_eq_zero.1 hd with hs | hs
        · refine Strand.point_injective hab ?_
          rw [hreal a, hreal b]
          simp only [x, hs] at hre
          simpa using hre
        · refine σ.onStrands.injective (Strand.point_injective ?_ ?_)
          · rw [(BraidShell.onStrands_fst σ a).1, (BraidShell.onStrands_fst σ b).1, hab]
          · rw [hreal (σ.onStrands a), hreal (σ.onStrands b)]
            simp only [x, show s ρ = 1 by linarith] at hre
            simpa using hre
      · have him : depth a * dip ρ = depth b * dip ρ := neg_injective (congrArg Complex.im h)
        have := mul_left_cancel₀ hη.ne' (mul_right_cancel₀ hd him)
        exact e.injective (Fin.ext (by exact_mod_cast add_right_cancel this))
  refine ⟨⟨σ, flattenPath γ, hpath.isFlatBraid_flattenPath.1⟩, rfl,
    hpath.isFlatBraid_flattenPath, fun a ρ => ?_⟩
  obtain ⟨h0, h1⟩ := hunit _ (flatTime_mem ρ)
  show (γ a (flatTime ρ)).im < 0 ∨ ∃ a' : Strand k, a'.1 = a.1 ∧ γ a (flatTime ρ) = a'.point
  rcases h0.eq_or_lt with hs | hs
  · refine .inr ⟨a, rfl, ?_⟩
    rw [hreal a]
    apply Complex.ext <;> simp [γ, x, dip, ← hs]
  rcases h1.eq_or_lt with hs' | hs'
  · refine .inr ⟨σ.onStrands a, (BraidShell.onStrands_fst σ a).1, ?_⟩
    rw [hreal (σ.onStrands a)]
    apply Complex.ext <;> simp [γ, x, dip, hs']
  · exact .inl (neg_neg_iff_pos.2 (mul_pos (hdepth a).1 (mul_pos hs (sub_pos.2 hs'))))

end Lasagna

end
