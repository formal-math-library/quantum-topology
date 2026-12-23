import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.WindowFlag
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese
import Canon.Lemmas.Links3.TotalPositivity.Frame
import Canon.Published3.HigherTeichmuller.VeroneseFlag
import Canon.Published3.TotalPositivity

/-!
# Total positivity in the dynamics of positive representations

The proofs on positive representations use their own versions of the totally positive elements of
`PGL_m(ℝ)`, of the totally nonnegative flags and of the Veronese map. They agree with the official
ones. A flag is nonnegative there when the minors of its frames on the first `k` columns never take
both signs; the official definition asks for one frame with nonnegative minors.
-/

open FockGoncharov GarsideBaxter.HigherTeichmuller
open Published3.TotalPositivity

namespace Published3.Links.TotalPositivity

variable {m : ℕ}

/-- **A class with a totally positive lift is a totally positive element of `PGL_m(ℝ)`.** -/
theorem hasPositiveLift_iff (P : RealPGL m) : HasPositiveLift P ↔ IsTotallyPositive P :=
  Iff.rfl

/-- **The non-negative flags are the totally nonnegative flags.** -/
theorem isNonnegFlag_iff (F : RealFlag m) : IsNonnegFlag F ↔ IsTotallyNonnegative F := by
  classical
  constructor
  · intro h
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective F
    -- one factor for each number of columns makes the minors of `A` nonnegative
    obtain ⟨B, hB, hBs⟩ := exists_frame_sign A (fun k => if ∃ (hk : k ≤ m) (r : Fin k → Fin m),
      StrictMono r ∧ frameMinor (A : Matrix (Fin m) (Fin m) ℝ) hk r < 0 then -1 else 1)
      (fun k => by split_ifs <;> norm_num) (if_neg fun ⟨_, _, _, h0⟩ => by
        rw [Published3.TotalPositivity.frameMinor, Matrix.det_fin_zero] at h0
        exact one_pos.not_gt h0)
    refine ⟨B, hB, fun k hk r hr => (hBs k hk r).ge.trans' ?_⟩
    split_ifs with hs
    · obtain ⟨_, r₀, hr₀, h0⟩ := hs
      rw [mul_neg_one, neg_nonneg]
      exact nonpos_of_mul_nonneg_left ((isNonnegFlag_mk_iff A).1 h k hk r r₀ hr hr₀) h0
    · rw [mul_one]
      exact not_lt.1 fun h0 => hs ⟨hk, r, hr, h0⟩
  · rintro ⟨A, rfl, hA⟩
    exact (isNonnegFlag_mk_iff A).2 fun k hk r r' hr hr' =>
      mul_nonneg (hA k hk r hr) (hA k hk r' hr')

/-- **The two Veronese maps agree.** -/
theorem veroneseFlag_eq :
    GarsideBaxter.HigherTeichmuller.veroneseFlag = Published3.HigherTeichmuller.veroneseFlag m := by
  funext x
  induction x using Projectivization.ind with
  | h v hv => rfl

end Published3.Links.TotalPositivity
