/-
Rigid domains of a bordered diagram and their counts.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.SingleLevels
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.CountModule.CurveClasses
import Canon.Lemmas.FloerTheory.BorderedNice.Cell

/-!
# Rigid domains

A rigid domain from `x` to `y` with chords `ρs` is a positive domain of index one that meets the
puncture in the sectors covered by the chords.  It is read off the regions alone, its values on
the curves being zero.  In a nice diagram the counted curves have at most one chord and, where
these domains are cells, are counted by them (Lipshitz, Ozsváth and Thurston, Proposition 8.4).

## Main definitions

* `FloerTheory.BorderedPairing.rigidDomains`: the rigid domains with given ends and chords.
* `FloerTheory.BorderedPairing.CountsRigid`: the counts of curves are those of rigid domains.

## Main results

* `FloerTheory.BorderedPairing.sectorProfile_singleton`: the sectors of one chord.
* `FloerTheory.BorderedPairing.embeddedIndex_singleton`: the index with one chord.
-/

open BorderedFloer Set

noncomputable section

namespace FloerTheory.BorderedPairing

/-- The number of the chords of a sequence that cover a sector at the puncture, the sector `j`
lying between the ends `j - 1` and `j`. -/
def sectorProfile {n : ℕ} (ρs : List (Finset (Fin n × Fin n))) (j : Fin (n + 1)) : ℕ :=
  (ρs.map fun ρ => (ρ.filter fun c => (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2).card).sum

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The rigid domains from `x` to `y` with the chords `ρs`, zero on the curves. -/
def rigidDomains (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    Set (H.Surface → ℤ) :=
  {n | (∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0) ∧ Boundedness.IsPositiveDomain H x y n ∧
    (∀ j, n (H.sectorPoint j) = sectorProfile ρs j) ∧
    H.embeddedIndex x y n ρs = 1}

/-- The curves counted for the structure have at most one set of chords, and where all rigid
domains are cells their number, without chords or with one chord, is the number of rigid domains,
modulo two. -/
structure CountsRigid (J : H.StructureFamily) : Prop where
  /-- A counted curve has at most one set of chords. -/
  short : ∀ x y ρs, H.curveCount J x y ρs ≠ 0 → ρs.length ≤ 1
  /-- The curves without chords. -/
  nil : ∀ x y, (∀ n ∈ rigidDomains H x y [], Nonempty (BorderedNice.Cell H x y [] n)) →
    H.curveCount J x y [] = (rigidDomains H x y []).ncard
  /-- The curves with one chord. -/
  chord : ∀ x y c, c.1 < c.2 →
    (∀ n ∈ rigidDomains H x y [{c}], Nonempty (BorderedNice.Cell H x y [{c}] n)) →
    H.curveCount J x y [{c}] = (rigidDomains H x y [{c}]).ncard

variable {H}

/-- No chord covers no sector. -/
theorem sectorProfile_nil {n : ℕ} (j : Fin (n + 1)) :
    sectorProfile ([] : List (Finset (Fin n × Fin n))) j = 0 :=
  rfl

/-- The sectors of one chord. -/
theorem sectorProfile_singleton {n : ℕ} (c : Fin n × Fin n) (j : Fin (n + 1)) :
    sectorProfile [{c}] j = if (c.1 : ℕ) < j ∧ (j : ℕ) ≤ c.2 then 1 else 0 := by
  rw [sectorProfile, List.map_cons, List.map_nil, List.sum_singleton, Finset.filter_singleton]
  split_ifs <;> rfl

/-- The sectors of a chord read from the other side are those of the reversed chord. -/
theorem sectorProfile_rev {n : ℕ} (c : Fin n × Fin n) (j : Fin (n + 1)) :
    sectorProfile [{(c.2.rev, c.1.rev)}] j.rev = sectorProfile [{c}] j := by
  rw [sectorProfile_singleton, sectorProfile_singleton]
  refine if_congr ?_ rfl rfl
  have := c.1.2
  have := c.2.2
  have := j.2
  simp only [Fin.val_rev]
  omega

/-- A chord is determined by its sectors. -/
theorem eq_of_sectorProfile_eq {n : ℕ} {c d : Fin n × Fin n} (hc : c.1 < c.2) (hd : d.1 < d.2)
    (h : ∀ j, sectorProfile [{c}] j = sectorProfile [{d}] j) : c = d := by
  have := c.2.2
  have := d.2.2
  have hc' : (c.1 : ℕ) < c.2 := hc
  have hd' : (d.1 : ℕ) < d.2 := hd
  have key : ∀ j : ℕ, j ≤ n → (((c.1 : ℕ) < j ∧ j ≤ c.2) ↔ ((d.1 : ℕ) < j ∧ j ≤ d.2)) := by
    intro j hj
    have e := h ⟨j, by omega⟩
    rw [sectorProfile_singleton, sectorProfile_singleton] at e
    split_ifs at e with h1 h2 h2
    exacts [iff_of_true h1 h2, iff_of_false h1 h2]
  have h1 := key c.2 (by omega)
  have h2 := key d.2 (by omega)
  have h3 := key (c.1 + 1) (by omega)
  have h4 := key (d.1 + 1) (by omega)
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> omega

/-- The Maslov component of one chord. -/
theorem twiceIotaSequence_singleton {n : ℕ} {c : Fin n × Fin n} (hc : c.1 < c.2) :
    twiceIotaSequence [{c}] = -1 := by
  simp [twiceIotaSequence, twiceIota, twiceMultiplicity, hc.ne]

/-- Without chords the index is the Euler measure with the two point measures. -/
theorem embeddedIndex_nil (x y : H.Generator) (n : H.Surface → ℤ) :
    H.embeddedIndex x y n [] = H.eulerMeasure n +
      (∑ᶠ a ∈ x.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n a) +
      ∑ᶠ a ∈ y.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n a := by
  simp [AnalyticBorderedDiagram.embeddedIndex, twiceIotaSequence]

/-- One chord adds one half to the index. -/
theorem embeddedIndex_singleton (x y : H.Generator) (n : H.Surface → ℤ)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) :
    H.embeddedIndex x y n [{c}] = H.embeddedIndex x y n [] + 1 / 2 := by
  rw [embeddedIndex_nil, AnalyticBorderedDiagram.embeddedIndex, twiceIotaSequence_singleton hc]
  push_cast
  simp only [List.length_singleton]
  ring

variable {J : H.StructureFamily}

/-- A sequence of single chords that counts has at most one chord. -/
theorem CountsRigid.length_le (h : CountsRigid H J) (x y : H.Generator)
    (cs : List (Fin (4 * k) × Fin (4 * k)))
    (hcs : H.curveCount J x y (cs.map fun c => {c}) ≠ 0) : cs.length ≤ 1 := by
  simpa using h.short _ _ _ hcs

end FloerTheory.BorderedPairing
