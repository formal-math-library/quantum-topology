/-
The increases of a domain with given chords across the ends at the puncture.
-/
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.ChordDomain

/-!
# The sum over the ends for domains with chords

The multiplicities of a domain with given chords count, in a sector at the puncture, the chords that
cover the sector.  So the sum of the increases across the ends of side one is minus half the sum
over the chords of the change of side.

## Main results

* `BorderedFloer.IsChordDomain.two_mul_endSum`: the sum over the ends in terms of the chords.
-/

open scoped Topology Real
open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.IsChordDomain

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- In the sector `j` the domain counts the chords over it. -/
theorem sectorPoint (h : IsChordDomain H x y n ρs) (j : Fin (4 * k + 1)) :
    n (H.sectorPoint j) = ∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)],
      if (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2 then 1 else 0 := by
  obtain ⟨hanti, hI⟩ := H.angle_spec
  set U : ℝ := if h : (j : ℕ) = 0 then 0 else H.angle ⟨j - 1, by omega⟩ with hU
  set L : ℝ := if h : (j : ℕ) = 4 * k then -(2 * π) else H.angle ⟨j, by omega⟩ with hL
  set t := (U + L) / 2 with ht
  have hbd : L < U ∧ U ≤ 0 ∧ -(2 * π) ≤ L := by
    rw [hU, hL]
    split_ifs with h1 h2
    · exact ⟨neg_lt_zero.2 (by positivity), le_rfl, le_rfl⟩
    · exact ⟨(hI _).1, (hI _).2.le, le_rfl⟩
    · exact ⟨(hI _).2, le_rfl, (hI _).1.le⟩
    · exact ⟨hanti (Fin.mk_lt_mk.2 (by omega)), (hI _).2.le, (hI _).1.le⟩
  have hord : ∀ p : Fin (4 * k),
      ((p : ℕ) < j → t < H.angle p) ∧ ((j : ℕ) ≤ p → H.angle p < t) := by
    refine fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · have : U ≤ H.angle p := by
        rw [hU, dif_neg (by omega)]
        exact hanti.antitone (show (p : ℕ) ≤ (j : ℕ) - 1 by omega)
      linarith [hbd.1]
    · have : H.angle p ≤ L := by
        rw [hL, dif_neg (by omega)]
        exact hanti.antitone (show (j : ℕ) ≤ p from hp)
      linarith [hbd.1]
  have hoff : ∀ p, t ≠ H.angle p := fun p => by
    rcases Nat.lt_or_ge (p : ℕ) j with hp | hp
    · exact ((hord p).1 hp).ne
    · exact ((hord p).2 hp).ne'
  have hs : H.sectorPoint j =
      H.endChart.symm (((1 / 2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    simp only [AnalyticBorderedDiagram.sectorPoint, ← hU, ← hL, ht]
    norm_num
  rw [hs, h.eq_chordCount _ (by norm_num)
    t ⟨by linarith [hbd.1, hbd.2.2], by linarith [hbd.1, hbd.2.1]⟩ hoff, EastInfinity.chordCount,
    ← List.ofFn_getElem_eq_map, List.sum_ofFn, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h2, h1⟩
    exact ⟨Nat.lt_of_not_le fun hle => ((hord c.1).2 hle).not_ge h1,
      Nat.le_of_not_lt fun hlt => ((hord c.2).1 hlt).not_ge h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨((hord c.2).2 h2).le, ((hord c.1).1 h1).le⟩

/-- **The sum over the ends.** -/
theorem two_mul_endSum (h : IsChordDomain H x y n ρs) :
    2 * endSum H n =
      -∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)], (endSign Z c.2 - endSign Z c.1) := by
  simp only [endSum, h.sectorPoint, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hone : ∀ q : Fin (4 * k),
      ((if (c.1 : ℕ) < q.succ ∧ (q.succ : ℕ) ≤ c.2 then 1 else 0 : ℤ) -
        if (c.1 : ℕ) < q.castSucc ∧ (q.castSucc : ℕ) ≤ c.2 then 1 else 0) =
      (if q = c.1 then 1 else 0) - if q = c.2 then 1 else 0 := fun q => by
    have hc' : (c.1 : ℕ) < c.2 := h.lt_of_mem _ (List.getElem_mem _) c hc
    simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  simp only [hone, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and]
  rcases endSign_eq (Z := Z) c.1 with e | e <;> rcases endSign_eq (Z := Z) c.2 with e' | e' <;>
    simp [e, e']

end BorderedFloer.IsChordDomain
