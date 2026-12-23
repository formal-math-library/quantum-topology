/-
Weight families: the classes of the grid complex with the powers of one variable inverted.
-/
import Canon.Lemmas.Grid.Complex
import Canon.Lemmas.Grid.Concordance.FamilyMap

/-!
# Weight families

The invariant `Υ` of a knot is read off the levels that carry the generator of the homology of
`CFK^∞`, and the part of such a level in each power of `U` is a level of the Alexander filtration.
A weight family is the same for a marked diagram with clusters: a sequence of families, the
coefficients of the powers `u^(k - p)`, that differs from a minus family shifted by `p` by the
defect of some sequence, and whose `k`-th member has level `L + j k`.  The offsets `j` describe
the part of the plane of the two filtrations that is allowed; maps of families carry weight
families with `L` shifted, so `L` changes along movies as the level of cluster families does.

## Main definitions

* `Grid.Diagram.seqDiff`: the defects of the members of a sequence, each with the one before it
  as correction.
* `Grid.Diagram.shiftSeq`: a sequence moved up by `p` places.
* `Grid.Diagram.HasWeightFamily`: some weight family of a level exists.

## Main results

* `Grid.Diagram.seqDiff_seqDiff`: applying the defect twice gives zero.
* `Grid.Diagram.IsFamilyMap.hasWeightFamily`: maps of families carry weight families.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {n n' l l' : ℕ}

/-- The member before the `k`-th of a sequence of families, zero for the first. -/
def prevFamily {V : Type*} [Zero V] (v : ℕ → V) : ℕ → V
  | 0 => 0
  | k + 1 => v k

/-- The defect of the `k`-th member of a sequence with the one before it as correction. -/
noncomputable def seqDiff (G : Diagram n) (m : Fin l → Fin n)
    (v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) (k : ℕ) :
    Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
  G.familyDiff m (v k) (prevFamily v k)

/-- The sequence moved up by `p` places. -/
def shiftSeq {V : Type*} [Zero V] (p : ℕ) (v : ℕ → V) (k : ℕ) : V :=
  if p ≤ k then v (k - p) else 0

/-- The diagram has a weight family for the shift `p` and the offsets `j`, of level `L`: a minus
family of some level, shifted by `p` and changed by the defect of a sequence, has its `k`-th
member in the levels `L + j k - #T`. -/
def HasWeightFamily (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) (p : ℕ) (j : ℕ → ℤ)
    (L : ℤ) : Prop :=
  ∃ L₀ v h, G.IsMinusFamily m cl L₀ v ∧
    (∀ (k : ℕ) T, h k T ∈
      G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) + (2 * (k - p) + 1) - T.card)) ∧
    ∀ (k : ℕ) T, shiftSeq p v k T + G.seqDiff m h k T ∈ G.totalLevel (L + j k - T.card)

variable {G : Diagram n} {m : Fin l → Fin n}

/-- The defects of a sum of sequences. -/
theorem seqDiff_add (v w : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀
    MvPolynomial (Fin n) (ZMod 2)) :
    G.seqDiff m (v + w) = G.seqDiff m v + G.seqDiff m w := by
  funext k
  rw [seqDiff, Pi.add_apply, Pi.add_apply, seqDiff, seqDiff, ← familyDiff_add]
  cases k <;> simp [prevFamily]

/-- **Applying the defect twice gives zero.** -/
theorem seqDiff_seqDiff (v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀
    MvPolynomial (Fin n) (ZMod 2)) : G.seqDiff m (G.seqDiff m v) = 0 := by
  funext k
  have h : prevFamily (G.seqDiff m v) k =
      G.familyDiff m (prevFamily v k) (prevFamily (prevFamily v) k) := by
    rcases k with - | k
    · exact (G.familyDiff_zero m).symm
    · rfl
  rw [seqDiff, h]
  exact G.familyDiff_familyDiff m _ _ _

/-- Moving a sequence commutes with the defects. -/
theorem seqDiff_shiftSeq (p : ℕ) (v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀
    MvPolynomial (Fin n) (ZMod 2)) :
    G.seqDiff m (shiftSeq p v) = shiftSeq p (G.seqDiff m v) := by
  funext k
  by_cases hk : p ≤ k
  · have h : prevFamily (shiftSeq p v) k = prevFamily v (k - p) := by
      rcases k with - | k
      · rw [Nat.zero_sub]; rfl
      · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · rw [Nat.sub_self]
          exact if_neg (by omega)
        · rw [Nat.succ_sub (Nat.le_of_lt_succ hlt)]
          exact if_pos (Nat.le_of_lt_succ hlt)
    rw [seqDiff, h, shiftSeq, shiftSeq, if_pos hk, if_pos hk, seqDiff]
  · have h : prevFamily (shiftSeq p v) k = 0 := by
      rcases k with - | k
      · rfl
      · exact if_neg fun h => hk (h.trans (Nat.le_succ k))
    rw [seqDiff, h, shiftSeq, shiftSeq, if_neg hk, if_neg hk, familyDiff_zero]

/-- The defects of a minus family vanish. -/
theorem IsMinusFamily.seqDiff_eq_zero {cl : Fin l → ℕ} {L : ℤ}
    {v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsMinusFamily m cl L v) : G.seqDiff m v = 0 := by
  funext k
  rw [seqDiff, Pi.zero_apply, ← familyBoundary_iff]
  rcases k with - | k
  · exact hv.zero.familyBoundary
  · exact hv.boundary k

/-- The defects lower the grading by one. -/
theorem seqDiff_mem_maslovPiece {e : ℤ}
    {h : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hh : ∀ (k : ℕ) T, h k T ∈ G.maslovPiece (ZMod 2) (e + 2 * k + 1 - T.card)) (k : ℕ)
    (T : Finset (Fin l)) : G.seqDiff m h k T ∈ G.maslovPiece (ZMod 2) (e + 2 * k - T.card) := by
  refine add_mem ?_ (Submodule.sum_mem _ fun t ht => ?_)
  · convert G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) (hh k T) using 2
    ring
  · have hc : ((T.erase t).card : ℤ) = T.card - 1 := by
      have := Finset.card_erase_add_one ht
      omega
    refine add_mem ?_ ?_
    · convert G.X_smul_mem_maslovPiece (ZMod 2) (m t) (hh k (T.erase t)) using 2
      rw [hc]
      ring
    · rcases k with - | k
      · exact zero_mem _
      · show h k (T.erase t) ∈ _
        convert hh k (T.erase t) using 2
        rw [hc]
        push_cast
        ring

/-- The members of a shifted minus family are homogeneous. -/
theorem IsMinusFamily.shiftSeq_mem_maslovPiece {cl : Fin l → ℕ} {L : ℤ}
    {v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G.IsMinusFamily m cl L v) (p k : ℕ) (T : Finset (Fin l)) :
    shiftSeq p v k T ∈
      G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) + 2 * (k - p) - T.card) := by
  by_cases hk : p ≤ k
  · rw [shiftSeq, if_pos hk]
    convert hv.degree (k - p) T using 2
    rw [Nat.cast_sub hk]
  · rw [shiftSeq, if_neg hk]
    exact zero_mem _

namespace IsFamilyMap

variable {G' : Diagram n'} {m' : Fin l' → Fin n'} {cl : Fin l → ℕ} {cl' : Fin l' → ℕ} {δ L : ℤ}
  {Φ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →
    Finset (Fin l') → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}

/-- **A map of families carries weight families.** -/
theorem hasWeightFamily (h : IsFamilyMap G G' m m' cl cl' δ Φ) {p : ℕ} {j : ℕ → ℤ}
    (hF : G.HasWeightFamily m cl p j L) : G'.HasWeightFamily m' cl' p j (L + δ) := by
  obtain ⟨L₀, v, g, hv, hg, hl⟩ := hF
  refine ⟨L₀ + δ, fun k => Φ (v k), fun k => Φ (g k), h.isMinusFamily hv,
    fun k => h.degree (g k) (2 * (k - p) + 1) (hg k), fun k T => ?_⟩
  have hshift : shiftSeq p (fun i => Φ (v i)) k = Φ (shiftSeq p v k) := by
    unfold shiftSeq
    split_ifs
    · rfl
    · exact h.map_zero.symm
  have hprev : prevFamily (fun i => Φ (g i)) k = Φ (prevFamily g k) := by
    cases k
    · exact h.map_zero.symm
    · rfl
  rw [hshift, seqDiff, hprev, h.commutes, ← Pi.add_apply, ← h.map_add]
  rw [show L + δ + j k = L + j k + δ by ring]
  exact h.level _ (L + j k) (hl k) T

end IsFamilyMap

end Diagram

end Grid
