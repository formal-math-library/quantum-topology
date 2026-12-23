/-
The winding numbers of loops of points around the axis.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Winding
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.FurtherProofs.SkeinCount.Meridian

/-!
# The winding numbers of loops

The framed link drawn by a loop of `n` points in the half-plane winds `n` times around the axis of
the thickened annulus.

## Main result

* `SkeinCount.hasWinding_curves`: the statement above.
-/

noncomputable section

namespace SkeinCount

open Set Homfly Homfly.AnnulusLoop Braid Braid.ClosedBraid
open scoped ContDiff Real

variable {n : ℕ} {π' : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The curves of a loop of `n` points in the half-plane wind `n` times around the axis. -/
theorem hasWinding_curves (h : IsConfLoop π' r z) {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ k : Fin n, ∃! c : Fin m, π'.SameCycle (f c) k)
    (hT : IsSurfaceTangle Annulus.region ∅ ∅ (curves π' r z f)) :
    HasWinding ⟨curves π' r z f, hT⟩ n := by
  have hj : ∀ j, ∫ t in (0 : ℝ)..1, deriv (fun t => shadow (((curves π' r z f).2.2.2 j).1 t)) t /
      shadow (((curves π' r z f).2.2.2 j).1 t) =
        2 * π * Complex.I * (Function.minimalPeriod π' (f j) : ℤ) := fun j => by
    set P : ℝ → ℝ := fun t => (squashPos r z (f j) (turnSpeed π' (f j) * t)).1 with hP
    have hpos : ∀ t, 0 < P t := fun t => squashPos_pos h _ _
    have hPs : ContDiff ℝ 1 P := ((contDiff_fst.comp (contDiff_squashPos h (f j))).comp
      (contDiff_const.mul contDiff_id)).of_le (by norm_cast)
    have he : ∀ t, Complex.exp (Real.log (P t) + (turnSpeed π' (f j) * t : ℝ) * Complex.I) =
        shadow (((curves π' r z f).2.2.2 j).1 t) := fun t => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t)]
      apply Complex.ext
      · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
        rfl
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        rfl
    rw [integral_deriv_div_eq ?_ he]
    · have h01 : P 1 = P 0 := by
        have h1 := congrArg (fun p => ‖shadow p‖) ((hT.2.1 j).2.2.1 0)
        simp only [zero_add] at h1
        rw [← he, ← he, Complex.norm_exp, Complex.norm_exp] at h1
        simpa [hpos, Real.exp_log] using h1
      rw [h01, turnSpeed]
      push_cast
      ring
    · exact (Complex.ofRealCLM.contDiff.comp (hPs.log fun t => (hpos t).ne')).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  rw [HasWinding, Finset.sum_congr rfl fun j _ => hj j, ← Finset.mul_sum]
  congr 1
  exact_mod_cast Braid.sum_minimalPeriod π' f hf

end SkeinCount
