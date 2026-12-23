/-
Satellite functors of all framed tangles.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.BirthSquares
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloFunctor
import Canon.Lemmas.FoamCategories.Kirby.Windows.ZigzagBirths

/-!
# Every framed tangle has a satellite functor

Every marking has a family of turns alone that keeps the laws up to units, so every framed tangle
has a satellite functor and annuli are essential in every marking.

## Main results

* `FoamCat.TangleMarking.soloFamily_keepsLaws`: the laws in every marking.
* `FoamCat.exists_isSatelliteFunctor`: the functor of every framed tangle.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool}

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (k : Type) [Field k]

/-- **The family of turns alone keeps the laws up to units** in every marking. -/
theorem soloFamily_keepsLaws : (M.soloFamily k).IsExactUpToUnits k :=
  M.isExactUpToUnits_soloFamily k exists_pairMoves_hasBirthSquares
    fun hb t G H => M.eqUpToUnit_cupPart_mixed hb t G H

/-- **Annuli are essential** in every marking. -/
theorem hasEssentialAnnuli [CharZero k] : M.HasEssentialAnnuli k :=
  M.hasEssentialAnnuli_of_solo (M.soloFamily_keepsLaws k)

end TangleMarking

variable (k : Type) [Field k] [CharZero k]

/-- **Every framed tangle has a satellite functor.** -/
theorem exists_isSatelliteFunctor (T : FramedTangle r u v) :
    ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
      IsSatelliteFunctor T Φ := by
  obtain ⟨M⟩ := T.nonempty_marking
  exact M.exists_isSatelliteFunctor_of_solo (M.soloFamily_keepsLaws k)

end FoamCat

end
