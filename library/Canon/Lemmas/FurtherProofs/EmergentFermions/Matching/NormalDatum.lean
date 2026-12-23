import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Normal

/-!
# Normalised data

The scalars of data that match a normalised cocycle are one as soon as an element is trivial.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.IsNormal`: normalised data.
-/

open HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The charges and the scalars are trivial when an element is. -/
structure FermionDatum.IsNormal (d : FermionDatum) : Prop where
  cochain : d.cochain.IsNormal
  scalar_first (l m n : d.group) : d.scalar 1 l m n = 1
  scalar_second (k m n : d.group) : d.scalar k 1 m n = 1
  scalar_third (k l n : d.group) : d.scalar k l 1 n = 1
  scalar_fourth (k l m : d.group) : d.scalar k l m 1 = 1

/-- Data of a normalised cocycle are normalised. -/
theorem Matches.isNormal_datum {S : FiniteSupergroup.{0}} {y : Supersimplex S.carrier}
    {d : FermionDatum} (h : Matches y d.cochain d.scalar) (hy : IsNormalised y) : d.IsNormal where
  cochain := h.isNormal hy
  scalar_first l m n := by
    obtain ⟨p, i, -, h⟩ := h
    have hz := hy.pullback p
    rw [h.phase 1 l m n 1]
    simp [trivialisationRoot, closedFermion, hz.phase, hz.fermion, hz.majorana,
      twist_self hz.parity, lift_zero, root_zero]
  scalar_second k m n := (h.scalar_one hy k m n).1
  scalar_third k l n := (h.scalar_one hy k l n).2
  scalar_fourth k l m := by
    obtain ⟨p, i, -, h⟩ := h
    have hz := hy.pullback p
    rw [h.phase k l m 1 1]
    simp [trivialisationRoot, closedFermion, hz.phase, hz.fermion, hz.majorana,
      h.stepBit_self hz, lift_zero, root_zero]

end FurtherProofs.EmergentFermions
