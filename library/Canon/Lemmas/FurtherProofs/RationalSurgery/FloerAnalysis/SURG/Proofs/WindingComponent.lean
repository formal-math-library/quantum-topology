/-
The conformal triangles beside a generator of the winding diagram.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingFrame

/-!
# Conformal triangles beside a generator

Each triangle beside a generator of the winding diagram is conformally a disc in the strip over
its band, also the one that winds round the band of the meridian.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

/-- Between `0` and `2 π` the height of a translate has negative difference quotient at `π`. -/
theorem dslope_translateHeight_neg {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) :
    dslope translateHeight π s < 0 := by
  rcases eq_or_ne s π with rfl | hne
  · rw [dslope_same, show deriv translateHeight π = Real.cos π / 4 from
      ((Real.hasDerivAt_sin π).div_const 4).deriv, Real.cos_pi]
    norm_num
  · rw [dslope_of_ne _ hne, slope_def_field, translateHeight, translateHeight, Real.sin_pi,
      zero_div, sub_zero]
    rcases lt_or_gt_of_ne hne with h | h
    · exact div_neg_of_pos_of_neg (div_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 h) (by norm_num))
        (by linarith)
    · refine div_neg_of_neg_of_pos (div_neg_of_neg_of_pos ?_ (by norm_num)) (by linarith)
      rw [show s = (s - 2 * π) + 2 * π by ring, Real.sin_add_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
