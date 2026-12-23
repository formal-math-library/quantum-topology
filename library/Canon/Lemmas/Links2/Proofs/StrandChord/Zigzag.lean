import Canon.Lemmas.FurtherTheory.StrandClosure
import Canon.Lemmas.Links2.Proofs.StrandChord.Join
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnDoubling

/-!
# The strand with one minimum and one maximum

For a series `Φ` in two variables, evaluated on the chords of three strands, the proofs give to an
upward strand with one maximum and one minimum the series `Canon.FiniteType.zigzagSeries Φ`. Turned
upside down it is the official composite value of the strand with one minimum and one maximum, whose
inverse is the official series `ν` of the unknot (`FiniteTypeFoundations.nu`).

## Main statements

* `Published2.Links.StrandWords.chordSeriesEquiv_zigzagSeries`: the composite value.
* `Published2.Links.StrandWords.nu_eq_inverse_zigzagSeries`, `chordSeriesEquiv_eq_nu`: the series
  `ν` is the inverse of the series of the proofs, turned upside down, and gives it back.
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord FiniteTypeFoundations
open StrandChord.CompletedChordAlgebra (glue)
open Canon (FreeSeries)
open Canon.FiniteType (ChordSeries onThreeStrands toChordSeries zigzagSeries)

variable {R : Type*} [CommRing R] (Φ : FreeSeries R (Fin 2))

/-- The series of the proofs joins the three strands of `Φ`, the last one first. -/
theorem chordSeriesEquiv_zigzagSeries_eq_zigzag :
    chordSeriesEquiv R 1 (zigzagSeries Φ) =
      StrandChord.zigzag R (chordSeriesEquiv R 3 (toChordSeries (onThreeStrands Φ))) := by
  have hq : Canon.FiniteType.Gluing.IsGluing
      (![[(2, true), (1, false), (0, true)]] : Fin 1 → List (Fin 3 × Bool)) :=
    fun s => by revert s; decide
  have h1 : toChordSeries (Canon.FiniteType.StrandBlocks.assoc {2} {1} {0} Φ) =
      ChordSeries.extendStrands (Equiv.swap (0 : Fin 3) 2).toEmbedding
        (toChordSeries (onThreeStrands Φ)) :=
    (Canon.FiniteType.extendStrands_toChordSeries _ _ (by decide) _).symm
  rw [zigzagSeries, h1, Canon.FiniteType.join_extendStrands_of_comp _ hq _ (by decide),
    chordSeriesEquiv_join R (p := ![(0, 2), (0, 1), (0, 0)]) (r := ![false, true, false])
      (by unfold IsPlacement; decide), StrandChord.zigzag]

variable [Algebra ℚ R]

/-- **The series of the proofs is the official composite value** of the strand with one minimum and
one maximum, turned upside down. -/
theorem chordSeriesEquiv_zigzagSeries :
    chordSeriesEquiv R 1 (zigzagSeries Φ) = glue R (fun s => (s, 0)) (fun _ => true)
      (QTangleDecomposition.zigzag.compositeValue
        (chordSeriesEquiv R 3 (toChordSeries (onThreeStrands Φ)))) := by
  rw [chordSeriesEquiv_zigzagSeries_eq_zigzag, FurtherTheory.compositeValue_zigzag]
  exact (CompletedChordAlgebra.glue_glue R (by decide) (fun _ _ h => (Prod.mk.inj h).1) _ _
    (by decide) (by decide) (by decide) (by decide) _).symm

/-- The official series `ν` of the unknot is the inverse of the series of the proofs, turned upside
down. -/
theorem nu_eq_inverse_zigzagSeries :
    nu (chordSeriesEquiv R 3 (toChordSeries (onThreeStrands Φ))) = Ring.inverse
      (glue R (fun s => (s, 0)) (fun _ => true) (chordSeriesEquiv R 1 (zigzagSeries Φ))) := by
  rw [chordSeriesEquiv_zigzagSeries, FurtherTheory.glue_turned_turned, nu_eq]

/-- **The inverse of the series of the proofs is the official series `ν` of the unknot**, turned
upside down. -/
theorem chordSeriesEquiv_eq_nu {ν : ChordSeries R 1} (h : ν * zigzagSeries Φ = 1) :
    chordSeriesEquiv R 1 ν = glue R (fun s => (s, 0)) (fun _ => true)
      (nu (chordSeriesEquiv R 3 (toChordSeries (onThreeStrands Φ)))) := by
  have hc : zigzagSeries Φ * ν = 1 := by
    have h1 := Canon.FiniteType.ChordSeries.commute_extendStrands_pullStrands id
      (Function.Embedding.refl (Fin 1)) 0 (fun a => Subsingleton.elim a 0) ν (zigzagSeries Φ)
    rw [ChordSeries.extendStrands_refl, ChordSeries.pullStrands_id] at h1
    exact h1.eq.symm.trans h
  let u : (CompletedChordAlgebra R (Fin 1))ˣ :=
    ⟨chordSeriesEquiv R 1 (zigzagSeries Φ), chordSeriesEquiv R 1 ν,
      by rw [← map_mul, hc, map_one], by rw [← map_mul, h, map_one]⟩
  rw [nu_eq_inverse_zigzagSeries, ← CompletedChordAlgebra.glue_turnAll_inverse u.isUnit,
    FurtherTheory.glue_turned_turned, Ring.inverse_unit]
  rfl

end Published2.Links.StrandWords
