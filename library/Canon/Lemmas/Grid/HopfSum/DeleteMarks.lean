/-
Lemmas only: the avoiding complexes of the states through a point with four marked cells.
-/
import Canon.Lemmas.Dowlin.DeletePoint
import Canon.Lemmas.Grid.StabilizationDefs
import Canon.Lemmas.Grid.HopfSum.RowUnit

/-!
# Deleting a point with four marked cells

On the states through a lattice point all four cells of which are marked, the complex of the
rectangles avoiding the marks is that of the grid with the two lines through the point deleted,
a cell being marked when it is merged from a marked one
(`Grid.avoidingBoundary_mapDomain_insertPoint`).  With the independence of the signs this carries
exactness up (`Grid.isExactWithin_image_insertPoint`).
-/

open Finsupp

namespace Grid

variable {n : ℕ} {k : Type*} [CommRing k]

/-- **The complex on the states through a point** with four marked cells is that of the merged
grid. -/
theorem avoidingBoundary_mapDomain_insertPoint {c j : Fin n} {S : SignAssignment n}
    {S' : SignAssignment (n + 1)} (hS : IsSignRestriction c.succ j.succ S.sign S'.sign)
    {Q' : Set (Fin (n + 1) × Fin (n + 1))}
    (hblock : ∀ p : Fin (n + 1) × Fin (n + 1), (p.1 = c.castSucc ∨ p.1 = c.succ) →
      (p.2 = j.castSucc ∨ p.2 = j.succ) → p ∈ Q')
    (z : Equiv.Perm (Fin n) →₀ k) :
    avoidingBoundary k S'.sign Q' (mapDomain (insertPoint c.succ j.succ) z) =
      mapDomain (insertPoint c.succ j.succ)
        (avoidingBoundary k S.sign ((fun p => (c.predAbove p.1, j.predAbove p.2)) '' Q') z) := by
  classical
  set Q := (fun p => (c.predAbove p.1, j.predAbove p.2)) '' Q' with hQdef
  set w' : Fin (n + 1) × Fin (n + 1) → k := fun p => if p ∈ Q' then 0 else 1 with hw'
  set w : Fin n × Fin n → k := fun p => if p ∈ Q then 0 else 1 with hw
  have hmem : ∀ p, p ∈ ({(c.succ, j.succ), (predCircle c.succ, predCircle j.succ),
      (predCircle c.succ, j.succ), (c.succ, predCircle j.succ)} :
        Finset (Fin (n + 1) × Fin (n + 1))) ↔
      (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) := by
    rintro ⟨a, b⟩
    simp only [predCircle_succ, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  have hbig : avoidingBoundary k S'.sign Q' = blockOp S' w' (c.succ, j.succ) 0 :=
    (blockOp_zero_eq_avoidingBoundary S' (by have := c.isLt; omega)
      (fun p hp => hblock p ((hmem p).1 hp).1 ((hmem p).1 hp).2) (fun p hp => if_pos hp)
      fun p hp => if_neg hp).symm
  have hsmall : rectCount S (fun r => if r.rect.chain (c, j) = 0 then
      cellWeight (mergeWeight c j w') r.rect.chain else 0) = avoidingBoundary k S.sign Q := by
    have hcj : (c, j) ∈ Q := ⟨(c.castSucc, j.castSucc), hblock _ (.inl rfl) (.inl rfl), by simp⟩
    rw [← weightedBoundary_eq_avoidingBoundary S (w := w) (fun p hp => if_pos hp)
      (fun p hp => if_neg hp), weightedBoundary]
    congr 1
    funext r
    split_ifs with h0
    · refine Finset.prod_congr rfl fun q _ => ?_
      by_cases hq : q = (c, j)
      · simp [hq, h0]
      congr 1
      rw [hw]
      simp only
      split_ifs with hqQ
      · obtain ⟨p, hp, rfl⟩ := hqQ
        refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ p, rfl⟩) ?_
        rw [offBlock, if_neg fun hb => hq ?_, hw']
        · exact if_pos hp
        · obtain ⟨a, b⟩ := p
          rcases (hmem _).1 hb with ⟨rfl | rfl, rfl | rfl⟩ <;> simp
      · refine Finset.prod_eq_one fun p hp => ?_
        rw [offBlock]
        split_ifs
        · rfl
        · exact if_neg fun hp' => hqQ ⟨p, hp', (Finset.mem_filter.1 hp).2⟩
    · refine (Finset.prod_eq_zero (Finset.mem_univ (c, j)) ?_).symm
      rw [hw]
      simp only [if_pos hcj]
      rw [zero_pow]
      have := r.rect.chain_nonneg (c, j)
      omega
  have h := LinearMap.congr_fun (rectCount_zero_comp_insertState hS w') z
  rw [hsmall, ← hbig] at h
  exact h

/-- **Exactness on the states through a point** follows from exactness in the merged grid, for
any signs. -/
theorem isExactWithin_image_insertPoint {c j : Fin n} {S : EmptyRectB n → ℤˣ}
    {S' : EmptyRectB (n + 1) → ℤˣ} (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    {Q' : Set (Fin (n + 1) × Fin (n + 1))}
    (hblock : ∀ p : Fin (n + 1) × Fin (n + 1), (p.1 = c.castSucc ∨ p.1 = c.succ) →
      (p.2 = j.castSucc ∨ p.2 = j.succ) → p ∈ Q') {A : Set (Equiv.Perm (Fin n))}
    (h : IsExactWithin
      (avoidingBoundary k S ((fun p => (c.predAbove p.1, j.predAbove p.2)) '' Q')) A) :
    IsExactWithin (avoidingBoundary k S' Q') (insertPoint c.succ j.succ '' A) := by
  obtain ⟨T, T', hT⟩ := exists_signAssignment_isSignRestriction n c.succ j.succ
  exact isExactWithin_avoidingBoundary_of_isSignFunction (.inr ⟨T', rfl⟩) hS'
    ((isExactWithin_avoidingBoundary_of_isSignFunction hS (.inr ⟨T, rfl⟩) h).image
      (Function.LeftInverse.injective (removePoint_insertPoint c.succ j.succ)) (avoidingBoundary_mapDomain_insertPoint hT hblock))

end Grid
