/-
Framed paths of chords that are adapted to a field on space.
-/
import Canon.Lemmas.KnotContact.DualField.BoundaryTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles

/-!
# Adapted framed paths

If the rays of a field miss a chord, then the complex part of the frames of the field has a
continuous logarithm along the chord.  Among the framed paths with given ends there is one for
which its values at the ends are those that the coordinates of the ends give.

## Main results

* `KnotContact.LinkCoordinates.IsFrameLog.exists_framedPath`
-/

open Complex Metric Quaternion Set
open scoped Quaternion Real

noncomputable section

namespace KnotContact

/-- A function without zeros on an interval has a continuous logarithm with a given initial
value. -/
theorem exists_continuousOn_log {f : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, f t ≠ 0) {a : ℂ} (ha : exp a = f 0) :
    ∃ ℓ : ℝ → ℂ, ContinuousOn ℓ (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, exp (ℓ t) = f t) ∧ ℓ 0 = a := by
  have hc : Continuous fun t => f (projIcc 0 T hT t) :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => Subtype.coe_prop _
  have hp : ∀ t ∈ Icc 0 T, (projIcc 0 T hT t : ℝ) = t := fun t ht => by
    rw [projIcc_of_mem hT ht]
  obtain ⟨ℓ, ⟨hℓ0, hℓ⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨_, hc⟩ (a₀ := (0 : ℝ)) (show exp a = f (projIcc 0 T hT 0) by rw [hp 0 ⟨le_rfl, hT⟩, ha])
    fun t => h0 _ (Subtype.coe_prop _)
  refine ⟨ℓ, ℓ.continuous.continuousOn, fun t ht => ?_, hℓ0⟩
  have h1 : exp (ℓ t) = f (projIcc 0 T hT t) := congrFun hℓ t
  rw [h1, hp t ht]

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {Q : Space → sphere (0 : ℍ[ℝ]) 1}
  {L : ℝ × ℝ → ℂ}

/-- **Adapted framed paths exist.** -/
theorem IsFrameLog.exists_framedPath (hL : S.IsFrameLog Q L) (hQ : Continuous Q) {c : ReebChord K}
    {a b : ℝ × ℝ} (ha : torusPoint K S.normal a.1 a.2 = c.start)
    (hb : torusPoint K S.normal b.1 b.2 = c.finish)
    (h0 : ∀ g : sphere (0 : ℍ[ℝ]) 1, (adPair g).1 = imQuat c.start.2 → ∀ τ ∈ Icc 0 c.length,
      complexPart (star (g : ℍ[ℝ]) * Q (c.start.1 + τ • c.start.2)) ≠ 0) :
    ∃ γ : FramedPath K S.normal c, γ.startCoord = a ∧ γ.finishCoord = b ∧
      (γ.framedChord S).IsAdapted Q L := by
  obtain ⟨t, ht⟩ : ∃ t, S.frame a = S.frame b * halfTurn t := exists_eq_mul_halfTurn (by
    rw [S.isTorusFrame.adPair_eq, S.isTorusFrame.adPair_eq, ha, hb]
    rfl)
  let left (t : ℝ) : Fin 3 → ℝ := ![b.1, b.2, (a.1 - b.1 + (a.2 - b.2) + t) / 2]
  have hframe : S.frameAt (left t) = S.frameAt ![a.1, a.2, 0] := by
    have h1 : b.1 + b.2 + 2 * ((a.1 - b.1 + (a.2 - b.2) + t) / 2) = t + (a.1 + a.2 + 2 * 0) := by
      ring
    show S.frame b * halfTurn (b.1 + b.2 + 2 * ((a.1 - b.1 + (a.2 - b.2) + t) / 2)) =
      S.frame a * halfTurn (a.1 + a.2 + 2 * 0)
    rw [h1, halfTurn_add, ← mul_assoc, ← ht]
  have hg : (adPair (S.frameAt ![a.1, a.2, 0])).1 = imQuat c.start.2 := by
    rw [adPair_frameAt, ← ha]
    rfl
  let q (s : ℝ) : Space := c.start.1 + (s / π * c.length) • c.start.2
  have hlen := c.length_pos
  obtain ⟨ℓ, hℓ, hℓe, hℓ0⟩ := exists_continuousOn_log Real.pi_pos.le
    (f := fun s => complexPart (star (S.frameAt ![a.1, a.2, 0] : ℍ[ℝ]) * Q (q s)))
    (Continuous.continuousOn (continuous_complexPart.comp (continuous_const.mul
      (continuous_subtype_val.comp (hQ.comp (by fun_prop))))))
    (fun s hs => h0 _ hg _ ⟨by have := hs.1; positivity, by
      have := div_le_one_of_le₀ hs.2 Real.pi_pos.le
      nlinarith⟩) (a := logAt L ![a.1, a.2, 0]) (by
        rw [hL.exp_logAt]
        have h1 : K 0 a.1 = q 0 := (congrArg Prod.fst ha).trans (by simp [q])
        exact congrArg (fun x => complexPart (star (S.frameAt ![a.1, a.2, 0] : ℍ[ℝ]) * Q x)) h1)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ℓ π = logAt L (left t) + n * (2 * π * I) := by
    refine exp_eq_exp_iff_exists_int.1 ?_
    have h1 : q π = K 0 b.1 := Eq.trans (by simp [q, ReebChord.finish, reebFlow])
      (congrArg Prod.fst hb).symm
    rw [hL.exp_logAt, hframe, hℓe π ⟨Real.pi_pos.le, le_rfl⟩, h1]
    rfl
  obtain ⟨γ, rfl, rfl, hγ⟩ := S.isTorusFrame.exists_framedPath ha hb (t := t - n * (4 * π)) (by
    rw [ht]
    exact congrArg _ (halfTurn_eq_iff.2 ⟨-n, by push_cast; ring⟩))
  refine ⟨γ, rfl, rfl, ℓ, hℓ, hℓe, hℓ0, ?_⟩
  have h1 : (γ.framedChord S).left = ![γ.finishCoord.1, γ.finishCoord.2,
      (γ.startCoord.1 - γ.finishCoord.1 + (γ.startCoord.2 - γ.finishCoord.2) + γ.jump 2) / 2] := rfl
  rw [hn, h1, hγ]
  simp only [logAt, left, Matrix.cons_val]
  push_cast
  ring

end LinkCoordinates

end KnotContact
