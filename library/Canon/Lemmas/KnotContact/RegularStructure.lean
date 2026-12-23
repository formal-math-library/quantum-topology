/-
Regular structures and those that are standard far away in three-space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.SameDiscs

/-!
# Regular structures

A regular structure is standard far away in `ℝ³`, or it is lifted from the cotangent bundle of the
sphere and then has the discs of a regular structure that is standard far away.

## Main results

* `KnotContact.IsRegularStructure.exists_isStandardRegular`: the statement.
* `KnotContact.IsRegularStructure.exists_isConormalDifferential`: regular data have a differential.
* `KnotContact.IsConormalDifferential.exists_isFramedDifferential`: a differential is one by frames
  for some structure.
* `KnotContact.IsRegularStructure.hasSign_of_isSame`: discs that are the same up to symmetries have
  the same sign.
-/

open ComplementaryLemmas Supplements

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- **A regular structure is standard far away in `ℝ³`, or it has the discs of one that is.** -/
theorem IsRegularStructure.exists_isStandardRegular (h : IsRegularStructure K J) :
    ∃ J', IsStandardRegular K J' ∧ (J' = J ∨ HaveSameDiscs K J J') := by
  obtain ⟨R, hR⟩ | ⟨h1, R, hR⟩ := h.standard
  · exact ⟨J, ⟨h.transverse, h.cylindrical, R, fun x => hR x trivial⟩, .inl rfl⟩
  · obtain ⟨J', hJ', hs⟩ := (h.cylindrical.isLineStructure h1).exists_haveSameDiscs K ⟨R, hR⟩
    exact ⟨J', ⟨hs.isTransverse h.cylindrical hJ'.1 h.transverse, hJ'⟩, .inr hs⟩

/-- **Regular data have a differential.** -/
theorem IsRegularStructure.exists_isConormalDifferential (h : IsRegularStructure K J) :
    ∃ d, IsConormalDifferential K J d := by
  obtain ⟨J', hJ', rfl | hs⟩ := h.exists_isStandardRegular
  · exact hJ'.exists_isConormalDifferential
  · obtain ⟨d, hd⟩ := hJ'.exists_isConormalDifferential
    exact ⟨d, hd.of_haveSameDiscs hs.symm hJ'.admissible.1 h.cylindrical h⟩

/-- **A differential is one by frames** in the variables `U / λ` and `U / μ`, for some structure. -/
theorem IsConormalDifferential.exists_isFramedDifferential (h : IsConormalDifferential K J d) :
    ∃ J', IsFramedDifferential K J' fun c => turnWords (d c) := by
  obtain ⟨J', hJ', rfl | hs⟩ := h.1.exists_isStandardRegular
  · exact ⟨_, h.isFramedDifferential hJ'⟩
  · exact ⟨J', (h.of_haveSameDiscs hs h.1.cylindrical hJ'.admissible.1
      hJ'.isRegularStructure).isFramedDifferential hJ'⟩

/-- **Discs that are the same up to symmetries have the same sign.** -/
theorem IsRegularStructure.hasSign_of_isSame (h : IsRegularStructure K J)
    {cap : ∀ c : ReebChord K, CappingOperator J c} {D E : ConeDisc K J} (hD : D.IsRigid)
    (hE : D.IsSame E) {σ : ℤˣ} (hσ : D.HasSign cap σ) : E.HasSign cap σ := by
  obtain ⟨cap, hcap⟩ := exists_framedCapping h.transverse.1.hasMorseChords cap
  rw [hcap] at hσ ⊢
  obtain ⟨J', hJ', rfl | hs⟩ := h.exists_isStandardRegular
  · exact hσ.of_isSame hJ' hD hE
  · have hc := hJ'.admissible.1
    obtain ⟨cap', h'⟩ := hs.exists_framedCappings hc cap
    have hD' : (hs.disc hc D).IsRigid := hD
    have hE' : (hs.disc hc D).IsSame (hs.disc hc E) := hE
    exact hs.symm.hasSign_disc h.cylindrical (fun c => (h' c).symm)
      ((hs.hasSign_disc hc h' hσ).of_isSame hJ' hD' hE')

end KnotContact
