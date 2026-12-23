/-
The crossing of orbits with a level: the notions of the proofs and the official ones.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LevelProjection
import Canon.Published2.Morse.LevelProjection

/-!
# The crossing of orbits with a level

The proofs read the point at which an orbit crosses a level of a function in a parametrisation of
that level.  It is the official projection along the orbits to the level, and the time of crossing
is the official one, for all points whose orbit meets the level.

## Main results

* `Published2.Links.Morse.levelTime_eq`: the time of crossing.
* `Published2.Links.Morse.levelCrossing_eq_iff`: the point of crossing.
-/

open Set Function

namespace Published2.Links.Morse

variable {M N : Type*} {f : M → ℝ} {φ : ℝ → M → M} {c : ℝ} {x : M}

/-- The time at which an orbit meets the level `c` of `f` is its official crossing time with this
level, for all orbits that meet it. -/
theorem levelTime_eq (hx : x ∈ Canon.levelReach f φ c) :
    Canon.levelTime f φ c x = Published2.Morse.crossingTime φ (f ⁻¹' {c}) x := by
  have hx' : ∃ t, f (φ t x) = c := hx
  rw [Published2.Morse.crossingTime, dif_pos (show ∃ t, φ t x ∈ f ⁻¹' {c} from hx'),
    Canon.levelTime, Classical.epsilon, Classical.strongIndefiniteDescription, dif_pos hx']
  rfl

/-- The crossing of the proofs is the parameter of the official projection along the orbits to the
level `c` of `f`, for all injective parametrisations `ι` of this level and all orbits that meet
it. -/
theorem levelCrossing_eq_iff [Nonempty N] {ι : N → M} (hι : Injective ι)
    (hr : range ι = f ⁻¹' {c}) (hx : x ∈ Canon.levelReach f φ c) {y : N} :
    Canon.levelCrossing f φ c ι x = y ↔
      Published2.Morse.levelProjection φ (f ⁻¹' {c}) x = ι y := by
  have h : φ (Canon.levelTime f φ c x) x ∈ range ι := hr ▸ Canon.apply_levelTime hx
  rw [Published2.Morse.levelProjection, ← levelTime_eq hx, Canon.levelCrossing, ← hι.eq_iff,
    invFun_eq h]

end Published2.Links.Morse
