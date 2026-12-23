/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentRoots

/-!
# Long roots

A simple group has a root whose pairings with all roots but its negative are at least `-1`.

## Main results

* `RootPairing.exists_long_root`, `HopfAlgebra.CellDatum.exists_long_root`
-/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **A longest root** has pairings at least `-1` with all roots but its negative. -/
theorem RootPairing.exists_long_root {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι]
    [Nonempty ι] (P : RootPairing ι ℤ X Y) :
    ∃ i, ∀ j, j ≠ P.reflectionPerm i i → -1 ≤ P.pairing j i := by
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => B.rootLength i
  refine ⟨i, fun j hj => not_lt.1 fun h => (hi j).not_gt ?_⟩
  have h1 : P.pairingIn ℤ j i = P.pairing j i := P.algebraMap_pairingIn ℤ j i
  refine B.rootLength_lt_of_pairingIn_notMem (fun h2 => ?_)
    (fun h2 => hj (P.root.injective (h2.trans (by simp)))) ?_
  · rw [P.root.injective h2, P.pairing_same] at h
    norm_num at h
  · rw [h1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

/-- **A long root** of a simple group. -/
theorem exists_long_root [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] :
    ∃ i : ι, ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i := by
  have h1 : Finite ι := Set.finite_univ_iff.1 ((D.lneg ++ D.lpos).finite_toSet.subset fun i _ =>
    List.mem_append.2 ((em (i ∈ D.lpos)).symm.imp (D.mem_lneg_iff i).2 id))
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with h | h
  · refine (LieAlgebra.IsSimple.non_abelian ℂ (L := PointDerivation ℂ H) ⟨fun ξ ξ' => ?_⟩).elim
    obtain ⟨l, c, rfl⟩ := D.exists_eq_torusLie_add ξ
    obtain ⟨l', c', rfl⟩ := D.exists_eq_torusLie_add ξ'
    simp [lie_torusLie_torusLie]
  · exact D.P.exists_long_root

end HopfAlgebra.CellDatum
