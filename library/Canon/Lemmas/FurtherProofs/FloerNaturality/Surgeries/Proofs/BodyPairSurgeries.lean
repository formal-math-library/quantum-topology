/-
Surgeries of pairs of handlebodies as a theory.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CommonWindings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel

/-!
# The surgeries of pairs of handlebodies

Surgeries on either side of a pair of handlebodies with torsion Chern classes have the laws of a
theory of surgeries.  At two circles that are dual to each other no new windings die on both sides.

## Main definitions

* `FurtherProofs.FloerNaturality.BodyPair.IsSquare`: surgeries on either side that commute.
* `FurtherProofs.FloerNaturality.bodySurgeries`: the surgeries.
-/

noncomputable section

open Set Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

namespace BodyPair

/-- Surgeries on either side, from `P` to `Q` and `Q'` and from `P` to `P'` and `Q'`, such that no
new windings die on both sides for a moment. -/
structure IsSquare (P Q P' Q' : BodyPair F) : Prop where
  isUpperSurgery : Q.IsUpperSurgery Q'
  left : Q.lower.CommonFrom Q.upper P.lower Q'.upper
  right : P'.lower.windings ⊓ P'.upper.windings ≤ Q'.lower.windings

variable {K L : Cut F} {θ : Diffeo K.base L.base}

/-- The exchange of a dual circle for the circle of a cut. -/
theorem isUpperSurgery_bend_sum (e : L.Dual) {Q : BodyPair L.base} (h : (Q.bend L e).IsTorsion)
    (h' : (Q.sum L).IsTorsion) : (Q.bend L e).IsUpperSurgery (Q.sum L) :=
  ⟨rfl, h, h', (IsSurgery.refl _ Q.exists_upper).addDual_addCut e⟩

/-- Windings that die on both sides of a bend die in the first handlebody with the other circle of
the handle, too. -/
theorem inf_windings_bend_le (hθ : K.IsCrossed L θ) (Q : BodyPair K.base) :
    (Q.bend K hθ.dual).lower.windings ⊓ (Q.bend K hθ.dual).upper.windings ≤
      ((Q.move θ).sum L).lower.windings := by
  refine (Cut.inf_windings_addDual_le hθ.dual Q.lower Q.upper).trans (inf_le_right.trans ?_)
  rw [← hθ.addCut_map]
  rfl

/-- **The two circles of a handle** are exchanged before or after a surgery without the handle. -/
theorem isSquare_handle (hθ : K.IsCrossed L θ) {P Q : BodyPair K.base} (h : P.IsUpperSurgery Q) :
    IsSquare (P.bend K hθ.dual) ((P.move θ).sum L) (Q.bend K hθ.dual) ((Q.move θ).sum L) where
  isUpperSurgery := (h.move θ).sum L
  left := by
    have h₁ := Cut.commonFrom_addDual hθ.dual P.lower P.upper Q.upper
    rwa [← hθ.addCut_map, ← hθ.addCut_map, ← hθ.addCut_map] at h₁
  right := inf_windings_bend_le hθ Q

end BodyPair

open BodyPair

/-- **The surgeries of pairs of handlebodies.** -/
def bodySurgeries : PairSurgeries bodyPairs where
  Upper := IsUpperSurgery
  upper_symm h := h.symm
  upper_move g _ _ h := h.move g
  upper_bend K e _ _ h := h.bend K e
  upper_sum K _ _ h := h.sum K
  upper_neck e _ _ h := ((IsUpperSurgery.refl h.right).bend_sum _ e).symm
  Lower := IsLowerSurgery
  lower_symm h := h.symm
  lower_move g _ _ h := h.move g
  lower_bend K e _ _ h := h.bend K e
  lower_crossed hθ _ _ h := isLowerSurgery_crossed hθ h.right
  Square := IsSquare
  upper_of_square h := h.isUpperSurgery
  square_move g _ _ _ _ h :=
    ⟨h.isUpperSurgery.move g, h.left.map g, Body.inf_windings_map_le h.right g⟩
  square_crossed {_ _ _ θ} hθ e _ Q h _ h'' :=
    { isUpperSurgery := isUpperSurgery_bend_sum e (Q := Q.move θ) h.right h''.right
      left := .of_le ((Cut.inf_windings_addDual_le e _ _).trans inf_le_left)
      right := inf_windings_bend_le hθ Q }
  square_handle hθ _ _ h := isSquare_handle hθ h

end FurtherProofs.FloerNaturality

end
