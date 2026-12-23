/-
The loop of the full turn generates the fundamental group of the rotation group.
-/
import Canon.Lemmas.Bordism.GluckTwistLoop
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.HigherFusion.Ribbon.FullTurnLoop

/-!
# The loop of the full turn generates the loops of rotations

The fundamental group of the rotations of space has two elements, and the loop of rotations of the
full turn is not null-homotopic.  So it is the generating loop, which induces the twist of a ribbon
category.

## Main results

* `FurtherNotions.homotopic_refl_or_fullTurnLoop`: every loop of rotations at the identity is homotopic
  to the constant loop or to the loop of the full turn.
* `FurtherNotions.exists_generatingLoop_fullTurnPicture`: the rotations of the picture of the full turn
  run through a generating loop.
-/

open HigherFusion Matrix

namespace FurtherNotions

/-- **The full turn generates the loops of rotations**: every loop of rotations at the identity is
homotopic, relative to its ends, to the constant loop or to the loop of the full turn. -/
theorem homotopic_refl_or_fullTurnLoop (γ : Path (1 : rotationGroup 3) 1) :
    γ.Homotopic (Path.refl 1) ∨ γ.Homotopic fullTurnLoop := by
  obtain ⟨-, -, hcard, -⟩ := BordismB.exists_loop_axialRotation
  let e : rotationGroup 3 ≃ₜ specialOrthogonalGroup (Fin 3) ℝ :=
    { toFun := fun g => ⟨g.1.1, mem_specialOrthogonalGroup_iff.2 ⟨g.1.2, g.2⟩⟩
      invFun := fun M => ⟨⟨M.1, (mem_specialOrthogonalGroup_iff.1 M.2).1⟩,
        (mem_specialOrthogonalGroup_iff.1 M.2).2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have h2 : Nat.card (FundamentalGroup (rotationGroup 3) 1) = 2 :=
    (Nat.card_congr
      (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv 1).toEquiv).trans hcard
  have eq_iff (δ δ' : Path (1 : rotationGroup 3) 1) :
      FundamentalGroup.fromPath (.mk δ) = FundamentalGroup.fromPath (.mk δ') ↔ δ.Homotopic δ' :=
    Path.Homotopic.Quotient.eq
  refine or_iff_not_imp_left.2 fun h => (eq_iff _ _).1 ?_
  exact ((Nat.card_eq_two_iff' (FundamentalGroup.fromPath (.mk (Path.refl 1)))).1 h2).unique
    (fun k => h ((eq_iff _ _).1 k)) fun k => not_homotopic_fullTurnLoop ((eq_iff _ _).1 k)

/-- **The picture of the full turn is the generating loop of rotations**: along the interval of
parameters its rotations are a loop at the identity that is not null-homotopic, and every loop of
rotations at the identity is homotopic to the constant loop or to this one. -/
theorem exists_generatingLoop_fullTurnPicture :
    ∃ δ : Path (1 : rotationGroup 3) 1, (∀ t, δ t = fullTurnPicture.rot (edgePoint t)) ∧
      ¬ δ.Homotopic (Path.refl 1) ∧
      ∀ γ : Path (1 : rotationGroup 3) 1, γ.Homotopic (Path.refl 1) ∨ γ.Homotopic δ :=
  ⟨fullTurnLoop, fun _ => rfl, not_homotopic_fullTurnLoop, homotopic_refl_or_fullTurnLoop⟩

end FurtherNotions
