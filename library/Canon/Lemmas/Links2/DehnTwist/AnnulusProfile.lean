/-
The values of the standard angle function of a Dehn twist.
-/
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# The standard angle function

## Main result

* `Published2.DehnTwist.exists_annulusProfile_eq`: the angle function of the standard twist of the
  annulus takes every value between zero and one.
-/

namespace Published2.DehnTwist

open Set

/-- The angle function of the standard twist of the annulus takes every value between zero and
one. -/
theorem exists_annulusProfile_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, Surface.AnnulusTwist.profile t = s :=
  intermediate_value_Icc (zero_le_one' ℝ)
    Surface.AnnulusTwist.contDiff_profile.continuous.continuousOn (by
      rwa [Surface.AnnulusTwist.profile_of_le (by norm_num),
        Surface.AnnulusTwist.profile_of_ge (by norm_num)])

end Published2.DehnTwist
