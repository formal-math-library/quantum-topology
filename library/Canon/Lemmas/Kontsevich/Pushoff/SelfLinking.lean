/-
The self-linking number of a framed knot as a linking integral with its push-offs.
-/
import Canon.Knot.FramedPushoff
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.Shift

/-!
# The self-linking number through the push-offs to a fixed distance

The self-linking number `w` of a framed knot is defined by its copies moved along the field by `ε`
times the vectors of the field. The copies moved by the distance `ε` along the field have the same
Gauss linking integral with the knot, `4π w`
(`Kontsevich.Pushoff.exists_pos_forall_linkingIntegral_shiftPoint`).
-/

noncomputable section

namespace Kontsevich

namespace Pushoff

/-- For small `ε > 0` the Gauss linking integral of a framed knot with its copy at the distance `ε`
along the framing is `4π` times the self-linking number. -/
theorem exists_pos_forall_linkingIntegral_shiftPoint
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {w : ℤ} (hw : K.IsSelfLinkingNumber w) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      Knot.linkingIntegral (K.toFun 0) (K.shiftPoint ε) = 4 * Real.pi * w := by
  obtain ⟨ε₁, hε₁, h1⟩ := hw
  obtain ⟨ε₂, hε₂, h2⟩ := K.exists_pos_forall_linkingIntegral_shift
  obtain ⟨k, ε₃, hε₃, h3⟩ := K.exists_int_forall_linkingIntegral_pushoff
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), fun ε hε hle => ?_⟩
  obtain ⟨P, hP0, hP1, hP⟩ := h1 ε hε (hle.trans (min_le_left _ _))
  have h4 := (h3 ε hε (hle.trans ((min_le_right _ _).trans (min_le_right _ _))) 0).1
  have h5 : Knot.linkingIntegral (K.toFun 0) (K.shiftPoint ε) =
      Knot.linkingIntegral (K.toFun 0) (K.pushoff 0 ε) :=
    (h2 ε hε (hle.trans ((min_le_right _ _).trans (min_le_left _ _))) 0).1
  have h6 : P 1 = K.pushoff 0 ε := hP1
  have h7 : k 0 = w := by
    rw [← hP, Knot.Link.linkingNumber, if_neg (by decide), Knot.curveLinkingNumber, hP0, h6, h4,
      mul_div_cancel_left₀ _ (by positivity), round_intCast]
  rw [h5, h4, h7]

end Pushoff

end Kontsevich

end
