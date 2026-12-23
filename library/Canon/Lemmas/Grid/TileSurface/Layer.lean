/-
Lemmas only: exactness descends along a layer of tiles, and a criterion from signed counts.
-/
import Canon.Lemmas.Grid.TileSurface.Acyclic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Layers of tiles

Let `Q` be a set of cells with all decorations and `C` a set of states closed under the rectangles
avoiding `Q`.  A *layer* (`Grid.IsLayer`) is a family of signed tiles with free interiors whose
signed corners vanish outside `Q`, with weights making every corner outside `Q` positive.  Its
*top states* have one point in every positive and none in every negative tile.  If the complex of
`C` is exact, so is the complex of the top states for the rectangles avoiding `Q` and the corners
(`Grid.Diagram.isExactAt_topStates`): the states of extreme layer grading form a summand, in
which the states outside the top ones are crowded, those of lower weight forming an exact
subcomplex and those of higher weight an exact quotient.

An exact complex has vanishing signed count of states
(`Grid.Diagram.sum_negOnePow_eq_zero_of_isExactAt`), so a set of top states of nonzero signed
count makes the tilde homology nontrivial.
-/

open Finsupp

namespace Grid

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The signed tiles `T`, `σ` with weights `a` form a layer over the forbidden cells `Q`. -/
structure IsLayer (Q : Set (Fin n × Fin n)) (T : ι → RectB n) (σ : ι → ℤˣ) (a : ι → ℤ) : Prop where
  /-- The interiors are free of forbidden cells and corners. -/
  blocks : BlocksFree Q T
  /-- The signed corners vanish outside the forbidden cells. -/
  balanced : ∀ p, p ∉ Q → ∑ t, (σ t : ℤ) * cornerChain (T t) p = 0
  /-- The weighted corners are positive outside the forbidden cells. -/
  weights : ∀ p ∈ cornerCells T, p ∉ Q → 0 < ∑ t, a t * cornerChain (T t) p

/-- The states of `C` with one point in every positive tile and none in every negative one. -/
def topStates (T : ι → RectB n) (σ : ι → ℤˣ) (C : Set (Equiv.Perm (Fin n))) :
    Set (Equiv.Perm (Fin n)) :=
  {x | x ∈ C ∧ ∀ t, (tileColumns (T t) x).card = if σ t = 1 then 1 else 0}

omit [Fintype ι] in
/-- A cell that is no corner of a tile has no corner sign. -/
theorem cornerChain_eq_zero {T : RectB n} {p : Fin n × Fin n} (h : ¬ IsTileCorner T p) :
    cornerChain T p = 0 := by
  unfold IsTileCorner at h
  push Not at h
  simp [cornerChain, cornerSum, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2]

/-- The weighted number of points in the tiles drops across a rectangle by the weighted corners
on it. -/
theorem EmptyRectB.sum_mul_card_src_sub_tgt (r : EmptyRectB n) (T : ι → RectB n) (a : ι → ℤ) :
    ∑ t, a t * (tileColumns (T t) r.src).card - ∑ t, a t * (tileColumns (T t) r.tgt).card =
      ∑ p, r.rect.chain p * ∑ t, a t * cornerChain (T t) p := by
  rw [← Finset.sum_sub_distrib]
  have h : ∀ t, a t * ((tileColumns (T t) r.src).card : ℤ) -
      a t * (tileColumns (T t) r.tgt).card = ∑ p, r.rect.chain p * (a t * cornerChain (T t) p) := by
    intro t
    rw [← mul_sub, r.tileCount_src_sub_tgt, cornerSum_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_comm]
  simp only [Finset.mul_sum]

variable {Q : Set (Fin n × Fin n)} {T : ι → RectB n} {σ : ι → ℤˣ} {a : ι → ℤ}

/-- The layer grading is constant along the rectangles avoiding `Q`. -/
theorem IsLayer.sum_sign_card_eq (hL : IsLayer Q T σ a) (r : EmptyRectB n) (hr : r.rect.Avoids Q) :
    ∑ t, (σ t : ℤ) * (tileColumns (T t) r.src).card =
      ∑ t, (σ t : ℤ) * (tileColumns (T t) r.tgt).card := by
  rw [← sub_eq_zero, r.sum_mul_card_src_sub_tgt T fun t => (σ t : ℤ)]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ Q
  · rw [hr p hp, zero_mul]
  · rw [hL.balanced p hp, mul_zero]

/-- The weighted number of points is a corner drop. -/
theorem IsLayer.isCornerDrop (hL : IsLayer Q T σ a) :
    IsCornerDrop Q T fun x => ∑ t, a t * (tileColumns (T t) x).card := by
  intro r hr
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · exact Finset.sum_congr rfl fun t _ => by rw [r.card_tileColumns_eq hc t]
  · rw [← sub_pos, r.sum_mul_card_src_sub_tgt T a]
    obtain ⟨p, hp, hne⟩ : ∃ p ∈ cornerCells T, r.rect.chain p ≠ 0 := by
      simpa [RectB.Avoids] using hc
    have hout : ∀ p, p ∉ cornerCells T → ∑ t, a t * cornerChain (T t) p = 0 := fun p hp =>
      Finset.sum_eq_zero fun t _ => by
        rw [cornerChain_eq_zero (fun h => hp ⟨t, h⟩), mul_zero]
    refine Finset.sum_pos' (fun q _ => ?_) ⟨p, Finset.mem_univ p, ?_⟩
    · by_cases hq : r.rect.chain q = 0
      · rw [hq, zero_mul]
      by_cases hq' : q ∈ cornerCells T
      · exact mul_nonneg (r.rect.chain_nonneg q) (hL.weights q hq' fun h => hq (hr q h)).le
      · rw [hout q hq', mul_zero]
    · exact mul_pos (lt_of_le_of_ne (r.rect.chain_nonneg p) hne.symm)
        (hL.weights p hp fun h => hne (hr p h))

/-- A state outside the top states of the extreme layer grading is crowded. -/
theorem isCrowded_of_not_top {x : Equiv.Perm (Fin n)}
    (hA : ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card =
      ((Finset.univ.filter fun t => σ t = 1).card : ℤ))
    (hx : ¬ ∀ t, (tileColumns (T t) x).card = if σ t = 1 then 1 else 0) : IsCrowded T x := by
  by_contra hc
  have h1 : ∀ t, (tileColumns (T t) x).card ≤ 1 := fun t => by
    by_contra h
    exact hc ⟨t, by omega⟩
  rw [Finset.natCast_card_filter] at hA
  have hle : ∀ t, (σ t : ℤ) * (tileColumns (T t) x).card ≤ if σ t = 1 then 1 else 0 := fun t => by
    have := h1 t
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e, this]
  refine hx fun t => ?_
  have := (Finset.sum_eq_sum_iff_of_le fun t _ => hle t).1 hA t (Finset.mem_univ t)
  rcases Int.units_eq_one_or (σ t) with e | e
  · rw [e] at this ⊢
    simpa using this
  · rw [e] at this ⊢
    simpa using this

namespace Diagram

variable {G : Diagram n}

/-- A set containing the decorations still does after adding cells. -/
theorem ContainsMarks.union (hQ : G.ContainsMarks Q) (Q' : Set (Fin n × Fin n)) :
    G.ContainsMarks (Q ∪ Q') := fun i => ⟨Or.inl (hQ i).1, Or.inl (hQ i).2⟩

omit [Fintype ι] in
/-- The top states are closed under the rectangles avoiding `Q` and the corners. -/
theorem isClosedUnder_topStates {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder Q C) :
    IsClosedUnder (Q ∪ cornerCells T) (topStates T σ C) := by
  intro r hr
  obtain ⟨h1, h2⟩ := RectB.avoids_union.1 hr
  simp only [topStates, Set.mem_ofPred_eq, hC r h1, r.card_tileColumns_eq h2]

variable {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **Exactness descends to the top states of a layer.** -/
theorem isExactAt_topStates (hG : ∀ i j, G.comp i = G.comp j) (hQ : G.ContainsMarks Q)
    (hS : IsSignFunction k S) (hL : IsLayer Q T σ a) {C : Set (Equiv.Perm (Fin n))}
    (hC : IsClosedUnder Q C) {d : ℤ} (hex : G.IsExactAt k S Q C d) :
    G.IsExactAt k S (Q ∪ cornerCells T) (topStates T σ C) d := by
  classical
  intro z hz hdz
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- without tiles nothing changes
    have hQ' : Q ∪ cornerCells T = Q := Set.union_eq_left.2 fun p ⟨t, _⟩ => isEmptyElim t
    have hC' : topStates T σ C = C := by
      ext x
      simp [topStates]
    rw [hC'] at hz
    rw [hQ'] at hdz ⊢
    rw [hC']
    exact hex z hz hdz
  set P : ℤ := ((Finset.univ.filter fun t => σ t = 1).card : ℤ)
  set A : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, (σ t : ℤ) * (tileColumns (T t) x).card with hA
  set Ψ : Equiv.Perm (Fin n) → ℤ := fun x => ∑ t, a t * (tileColumns (T t) x).card with hΨdef
  set ψ : ℤ := ∑ t, a t * if σ t = 1 then 1 else 0
  have hΨ : IsCornerDrop Q T Ψ := hL.isCornerDrop
  set L : Set (Equiv.Perm (Fin n)) := {x | x ∈ C ∧ A x = P ∧ Ψ x < ψ} with hLdef
  set U : Set (Equiv.Perm (Fin n)) := {x | x ∈ C ∧ A x = P ∧ ψ < Ψ x} with hUdef
  set W : Set (Equiv.Perm (Fin n)) := {x | x ∈ C ∧ A x = P ∧ Ψ x ≤ ψ} with hWdef
  have hstep : ∀ r : EmptyRectB n, r.rect.Avoids Q →
      (r.src ∈ C ↔ r.tgt ∈ C) ∧ A r.tgt = A r.src ∧ Ψ r.tgt ≤ Ψ r.src ∧
        (r.rect.Avoids (cornerCells T) → Ψ r.tgt = Ψ r.src) := by
    intro r hr
    refine ⟨hC r hr, (hL.sum_sign_card_eq r hr).symm, ?_, (hΨ r hr).1⟩
    by_cases hc : r.rect.Avoids (cornerCells T)
    · exact ((hΨ r hr).1 hc).le
    · exact ((hΨ r hr).2 hc).le
  have htopval : ∀ x ∈ topStates T σ C, A x = P ∧ Ψ x = ψ := by
    rintro x ⟨-, hx⟩
    refine ⟨?_, Finset.sum_congr rfl fun t _ => by simp only [hx t, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]⟩
    simp only [hA, P, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hx t]
    rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]
  have hcrowd : ∀ x, x ∈ C → A x = P → Ψ x ≠ ψ → IsCrowded T x := fun x hxC hxA hxΨ =>
    isCrowded_of_not_top hxA fun h => hxΨ (htopval x ⟨hxC, h⟩).2
  have hlow : ∀ x ∈ topStates T σ C, ∀ r : EmptyRectB n, r.rect.Avoids Q →
      ¬ r.rect.Avoids (cornerCells T) → r.src = x → r.tgt ∈ L := by
    intro x hx r hr hc hs
    obtain ⟨hA', hΨ'⟩ := htopval x hx
    obtain ⟨h1, h2, -, -⟩ := hstep r hr
    refine ⟨h1.1 (hs ▸ hx.1), by rw [h2, hs, hA'], ?_⟩
    have := (hΨ r hr).2 hc
    rwa [hs, hΨ'] at this
  -- the two differentials differ, on the top states, by lower states
  have hdiff : ∀ {e : ℤ} (v : Equiv.Perm (Fin n) →₀ k),
      v ∈ supported k k (G.degreePart (topStates T σ C) e) →
        avoidingBoundary k S Q v - avoidingBoundary k S (Q ∪ cornerCells T) v ∈
          supported k k (G.degreePart L (e - 1)) := by
    intro e v hv
    rw [supported_eq_span_single] at hv
    refine Submodule.span_induction (p := fun v _ => avoidingBoundary k S Q v -
      avoidingBoundary k S (Q ∪ cornerCells T) v ∈ supported k k (G.degreePart L (e - 1)))
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨x, ⟨hxC, hxd⟩, rfl⟩
      rw [avoidingBoundary_single, avoidingBoundary_single,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun r : EmptyRectB n =>
          r.src = x ∧ r.rect.Avoids Q) (fun r => r.rect.Avoids (cornerCells T)),
        Finset.filter_filter, Finset.filter_filter]
      have hsame : Finset.univ.filter (fun r : EmptyRectB n =>
          (r.src = x ∧ r.rect.Avoids Q) ∧ r.rect.Avoids (cornerCells T)) =
          Finset.univ.filter fun r : EmptyRectB n =>
            r.src = x ∧ r.rect.Avoids (Q ∪ cornerCells T) := by
        ext r
        simp [RectB.avoids_union, and_assoc]
      rw [hsame, add_sub_cancel_left]
      refine Submodule.sum_mem _ fun r hr => single_mem_supported k _ ?_
      obtain ⟨⟨hs, hrQ⟩, hc⟩ := (Finset.mem_filter.1 hr).2
      exact ⟨hlow x hxC r hrQ hc hs, by rw [(hQ.grading_tgt r hrQ).1, hs, hxd]⟩
    · simp
    · intro u v _ _ hu hv
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv
    · intro c v _ hv
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ c hv
  -- a cycle through `z`
  have hdzL : avoidingBoundary k S Q z ∈ supported k k (G.degreePart L (d - 1)) := by
    have := hdiff z hz
    rwa [hdz, sub_zero] at this
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ supported k k (G.degreePart L d),
      avoidingBoundary k S Q u = avoidingBoundary k S Q z := by
    obtain ⟨u, hu, hu'⟩ := exists_boundary_mod_of_crowded (B := L) (N := ∅) hG hQ hL.blocks hΨ hS
      (Set.disjoint_empty _) (fun x hx => hcrowd x hx.1 hx.2.1 hx.2.2.ne)
      (fun r hr hc => by
        obtain ⟨h1, h2, -, h4⟩ := hstep r hr
        simp only [hLdef, Set.mem_ofPred_eq, h1, h2, h4 hc])
      (fun r hr h => Or.inl (by
        obtain ⟨h1, h2, h3, -⟩ := hstep r hr
        exact ⟨h1.1 h.1, h2.trans h.2.1, lt_of_le_of_lt h3 h.2.2⟩))
      (fun r _ h => absurd h (Set.notMem_empty _)) hdzL
      (by rw [avoidingBoundary_avoidingBoundary G hS fun i => (hQ i).1]; exact Submodule.zero_mem _)
    rw [show G.degreePart (∅ : Set (Equiv.Perm (Fin n))) (d - 1) = ∅ by
      ext x; simp [degreePart], supported_empty] at hu'
    exact ⟨u, by rwa [sub_add_cancel] at hu, sub_eq_zero.1 hu'⟩
  have hsub₁ : G.degreePart (topStates T σ C) d ⊆ G.degreePart C d := fun x hx => ⟨hx.1.1, hx.2⟩
  have hsub₂ : G.degreePart L d ⊆ G.degreePart C d := fun x hx => ⟨hx.1.1, hx.2⟩
  obtain ⟨w, hw, hwz⟩ := hex (z - u)
    (Submodule.sub_mem _ (supported_mono hsub₁ hz) (supported_mono hsub₂ hu))
    (by rw [map_sub, hu', sub_self])
  -- keep the part of extreme layer grading
  set wA := w.filter fun x => A x = P with hwA
  set wU := wA.filter fun x => ψ < Ψ x with hwU
  have hwA_mem : wA ∈ supported k k (G.degreePart {x | x ∈ C ∧ A x = P} (d + 1)) := by
    intro x hx
    rw [hwA, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    show (x ∈ C ∧ A x = P) ∧ G.maslov x = d + 1
    exact ⟨⟨(hw hx.1).1, hx.2⟩, (hw hx.1).2⟩
  have hzuA : ∀ x, (z - u) x ≠ 0 → A x = P := by
    intro x hx
    by_contra hne
    have h1 : z x = 0 := by_contra fun h =>
      hne (htopval x (hz (Finsupp.mem_support_iff.2 h)).1).1
    have h2 : u x = 0 := by_contra fun h => hne (hu (Finsupp.mem_support_iff.2 h)).1.2.1
    exact hx (by rw [Finsupp.sub_apply, h1, h2, sub_zero])
  have hdwA : avoidingBoundary k S Q wA = z - u := by
    set wB := w.filter fun x => ¬ A x = P with hwB
    have hsplit : wA + wB = w := w.filter_add_filter_not _
    have hB : avoidingBoundary k S Q wB ∈
        supported k k (G.degreePart {x | A x ≠ P} (d + 1 - 1)) := by
      refine avoidingBoundary_mem hQ S (C := {x | A x ≠ P}) (fun r hr h => ?_) (fun x hx => ?_)
      · simpa [(hstep r hr).2.1] using h
      · rw [hwB, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
        exact ⟨hx.2, (hw hx.1).2⟩
    have hA' : avoidingBoundary k S Q wA ∈
        supported k k (G.degreePart {x | x ∈ C ∧ A x = P} (d + 1 - 1)) :=
      avoidingBoundary_mem hQ S (C := {x | x ∈ C ∧ A x = P}) (C' := {x | x ∈ C ∧ A x = P})
        (fun r hr h => ⟨(hstep r hr).1.1 h.1, (hstep r hr).2.1.trans h.2⟩)
        hwA_mem
    have hz0 : avoidingBoundary k S Q wB = 0 := by
      ext x
      by_contra hne
      have hxB := (hB (Finsupp.mem_support_iff.2 hne)).1
      have hxA : avoidingBoundary k S Q wA x = 0 := by
        by_contra h
        exact hxB (hA' (Finsupp.mem_support_iff.2 h)).1.2
      have htot : (z - u) x = avoidingBoundary k S Q wA x + avoidingBoundary k S Q wB x := by
        rw [← hwz, ← hsplit, map_add, Finsupp.add_apply]
      refine hxB (hzuA x ?_)
      rw [htot, hxA, zero_add]
      exact hne
    rw [← hwz, ← hsplit, map_add, hz0, add_zero]
  have hWW : ∀ r : EmptyRectB n, r.rect.Avoids Q → r.src ∈ W → r.tgt ∈ W := fun r hr h => by
    obtain ⟨h1, h2, h3, -⟩ := hstep r hr
    exact ⟨h1.1 h.1, h2.trans h.2.1, h3.trans h.2.2⟩
  have hwU_mem : wU ∈ supported k k (G.degreePart U (d + 1)) := by
    intro x hx
    rw [hwU, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    obtain ⟨⟨hxC, hxA⟩, hxd⟩ := hwA_mem hx.1
    exact ⟨⟨hxC, hxA, hx.2⟩, hxd⟩
  set wL := wA.filter fun x => ¬ ψ < Ψ x with hwL
  have hwL_mem : wL ∈ supported k k (G.degreePart W (d + 1)) := by
    intro x hx
    rw [hwL, Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    obtain ⟨⟨hxC, hxA⟩, hxd⟩ := hwA_mem hx.1
    exact ⟨⟨hxC, hxA, not_lt.1 hx.2⟩, hxd⟩
  have hsplit' : wU + wL = wA := wA.filter_add_filter_not _
  obtain ⟨v, -, hv'⟩ := exists_boundary_mod_of_crowded (B := U) (N := W) hG hQ hL.blocks hΨ hS
    (Set.disjoint_left.2 fun x hx hx' => absurd hx.2.2 (not_lt.2 hx'.2.2))
    (fun x hx => hcrowd x hx.1 hx.2.1 hx.2.2.ne')
    (fun r hr hc => by
      obtain ⟨h1, h2, -, h4⟩ := hstep r hr
      simp only [hUdef, Set.mem_ofPred_eq, h1, h2, h4 hc])
    (fun r hr h => by
      obtain ⟨h1, h2, -, -⟩ := hstep r hr
      by_cases h5 : ψ < Ψ r.tgt
      · exact Or.inl ⟨h1.1 h.1, h2.trans h.2.1, h5⟩
      · exact Or.inr ⟨h1.1 h.1, h2.trans h.2.1, not_lt.1 h5⟩)
    hWW hwU_mem (by
      have e : avoidingBoundary k S Q wU = (z - u) - avoidingBoundary k S Q wL := by
        rw [← hdwA, ← hsplit', map_add, add_sub_cancel_right]
      rw [e]
      refine Submodule.sub_mem _ (Submodule.sub_mem _
        (supported_mono (fun x hx => ?_) hz) (supported_mono (fun x hx => ?_) hu))
        (avoidingBoundary_mem hQ S hWW hwL_mem)
      · exact ⟨⟨hx.1.1, (htopval x hx.1).1, (htopval x hx.1).2.le⟩, by rw [hx.2]; ring⟩
      · exact ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.le⟩, by rw [hx.2]; ring⟩)
  set w₁ := wL - (avoidingBoundary k S Q v - wU) with hw₁
  have hw₁_mem : w₁ ∈ supported k k (G.degreePart W (d + 1)) :=
    Submodule.sub_mem _ hwL_mem hv'
  have hdw₁ : avoidingBoundary k S Q w₁ = z - u := by
    rw [hw₁, map_sub, map_sub, avoidingBoundary_avoidingBoundary G hS fun i => (hQ i).1,
      zero_sub, sub_neg_eq_add, ← map_add, add_comm, hsplit', hdwA]
  -- project to the top states
  set p : Equiv.Perm (Fin n) → Prop := fun x => x ∈ topStates T σ C
  have hproj : ∀ y ∈ supported k k (G.degreePart W (d + 1)),
      (avoidingBoundary k S Q y).filter p =
        avoidingBoundary k S (Q ∪ cornerCells T) (y.filter p) := by
    intro y hy
    rw [supported_eq_span_single] at hy
    refine Submodule.span_induction (p := fun y _ => (avoidingBoundary k S Q y).filter p =
      avoidingBoundary k S (Q ∪ cornerCells T) (y.filter p)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, ⟨⟨hxC, hxA, hxΨ⟩, hxd⟩, rfl⟩
      by_cases hx : p x
      · rw [Finsupp.filter_single_of_pos _ hx]
        have hl := hdiff (e := d + 1) (single x (1 : k))
          (single_mem_supported k _ ⟨hx, hxd⟩)
        have hkeep := avoidingBoundary_mem (k := k) (hQ.union (cornerCells T)) S
          (C := topStates T σ C) (fun r hr h => (isClosedUnder_topStates hC r hr).1 h)
          (z := single x (1 : k)) (single_mem_supported k _ ⟨hx, hxd⟩)
        ext y
        by_cases hy' : p y
        · rw [Finsupp.filter_apply_pos _ _ hy']
          by_contra hne
          have : y ∈ G.degreePart L (d + 1 - 1) := hl (Finsupp.mem_support_iff.2 (by
            rw [Finsupp.sub_apply]; exact sub_ne_zero.2 hne))
          exact this.1.2.2.ne (htopval y hy').2
        · rw [Finsupp.filter_apply_neg _ _ hy']
          by_contra hne
          exact hy' (hkeep (Finsupp.mem_support_iff.2 (Ne.symm hne))).1
      · rw [Finsupp.filter_single_of_neg _ hx, map_zero, Finsupp.filter_eq_zero_iff]
        intro y hy'
        rw [avoidingBoundary_single, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun r hr => Finsupp.single_eq_of_ne fun e => ?_
        obtain ⟨hs, hrQ⟩ := (Finset.mem_filter.1 hr).2
        obtain ⟨hA'', hΨ''⟩ := htopval y hy'
        by_cases hc : r.rect.Avoids (cornerCells T)
        · refine hx ?_
          have := (isClosedUnder_topStates (T := T) (σ := σ) hC r
            (RectB.avoids_union.2 ⟨hrQ, hc⟩)).2 (e ▸ hy')
          rwa [hs] at this
        · have h := (hΨ r hrQ).2 hc
          rw [← e, hs, hΨ''] at h
          exact absurd hxΨ (not_le.2 h)
    · rw [map_zero, Finsupp.filter_zero, map_zero]
    · intro u' v' _ _ hu' hv''
      rw [map_add, Finsupp.filter_add, Finsupp.filter_add, map_add, hu', hv'']
    · intro c v' _ hv''
      rw [map_smul, Finsupp.filter_smul, Finsupp.filter_smul, map_smul, hv'']
  refine ⟨w₁.filter p, fun x hx => ?_, ?_⟩
  · rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    exact ⟨hx.2, (hw₁_mem hx.1).2⟩
  · rw [← hproj w₁ hw₁_mem, hdw₁, Finsupp.filter_sub,
      (Finsupp.filter_eq_self_iff p z).2 fun x hx => (hz (Finsupp.mem_support_iff.2 hx)).1,
      (Finsupp.filter_eq_zero_iff p u).2 fun x hx => by_contra fun h =>
        (hu (Finsupp.mem_support_iff.2 h)).1.2.2.ne (htopval x hx).2, sub_zero]

open Classical in
/-- **An exact complex has vanishing signed count of states.** -/
theorem sum_negOnePow_eq_zero_of_isExactAt [IsDomain k] (hQ : G.ContainsMarks Q)
    (hS : IsSignFunction k S) {C : Set (Equiv.Perm (Fin n))} (hC : IsClosedUnder Q C)
    (hex : ∀ d, G.IsExactAt k S Q C d) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), ((G.maslov x).negOnePow : ℤ) = 0 := by
  set f : ℤ → ((Equiv.Perm (Fin n) →₀ k) →ₗ[k] (Equiv.Perm (Fin n) →₀ k)) :=
    fun _ => avoidingBoundary k S Q with hf
  set i : ℤ → ℕ := fun d =>
    Module.finrank k ((supported k k (G.degreePart C d)).map (f d)) with hi
  -- rank and nullity in each degree
  have hrk : ∀ d, Nat.card (G.degreePart C d) = i d + i (d + 1) := by
    intro d
    set g : supported k k (G.degreePart C d) →ₗ[k] (Equiv.Perm (Fin n) →₀ k) :=
      (avoidingBoundary k S Q).domRestrict _ with hg
    have h1 : Module.finrank k (supported k k (G.degreePart C d)) =
        Nat.card (G.degreePart C d) := by
      rw [(Finsupp.supportedEquivFinsupp (G.degreePart C d)).finrank_eq,
        Nat.card_eq_fintype_card, Module.finrank_finsupp_self]
    have : Module.Finite k (supported k k (G.degreePart C d)) :=
      Module.Finite.equiv (Finsupp.supportedEquivFinsupp (G.degreePart C d)).symm
    have h2 := Submodule.finrank_quotient_add_finrank (R := k)
      (M := supported k k (G.degreePart C d)) (LinearMap.ker g)
    have e := (LinearMap.quotKerEquivRange (R := k) (M := supported k k (G.degreePart C d))
      g).finrank_eq
    rw [e, h1] at h2
    have h3 : LinearMap.range g = (supported k k (G.degreePart C d)).map (f d) := by
      rw [hg, LinearMap.range_domRestrict]
    have h4 : (LinearMap.ker g).map (supported k k (G.degreePart C d)).subtype =
        (supported k k (G.degreePart C (d + 1))).map (f (d + 1)) := by
      ext v
      constructor
      · rintro ⟨⟨v, hv⟩, hk, rfl⟩
        exact hex d v hv hk
      · rintro ⟨w, hw, rfl⟩
        have := avoidingBoundary_mem hQ S (fun r hr h => (hC r hr).1 h) hw
        rw [add_sub_cancel_right] at this
        exact ⟨⟨_, this⟩, LinearMap.mem_ker.2 (avoidingBoundary_avoidingBoundary G hS
          (fun j => (hQ j).1) w), rfl⟩
    rw [h3] at h2
    have h5 : Module.finrank k (LinearMap.ker g) = i (d + 1) := by
      show _ = Module.finrank k ((supported k k (G.degreePart C (d + 1))).map (f (d + 1)))
      rw [← h4]
      exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
    rw [h5] at h2
    exact h2.symm
  obtain ⟨b, hb⟩ := (Finset.univ.image fun x => |G.maslov x|).bddAbove
  have hbd : ∀ x, -|b| ≤ G.maslov x ∧ G.maslov x ≤ |b| := fun x => by
    have := hb (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun x => |G.maslov x|)
      (Finset.mem_univ x)))
    exact abs_le.1 (this.trans (le_abs_self b))
  have hzero : ∀ d, (d < -|b| ∨ |b| < d) → i d = 0 := fun d hd => by
    have : G.degreePart C d = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have := hbd x
      rw [hx.2] at this
      omega
    show Module.finrank k ((supported k k (G.degreePart C d)).map (f d)) = 0
    rw [this, supported_empty, Submodule.map_bot, finrank_bot]
  have hfib : ∀ d, ∑ x ∈ (Finset.univ.filter fun x => x ∈ C).filter (fun x => G.maslov x = d),
      ((G.maslov x).negOnePow : ℤ) = (d.negOnePow : ℤ) * (i d + i (d + 1) : ℕ) := by
    intro d
    rw [← hrk, Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [Finset.filter_filter, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [degreePart])
  rw [← Finset.sum_fiberwise_of_maps_to (g := G.maslov) (t := Finset.Icc (-|b| - 1) |b|)
    (fun x _ => Finset.mem_Icc.2 ⟨by have := (hbd x).1; omega, (hbd x).2⟩),
    Finset.sum_congr rfl fun d _ => hfib d]
  have htel : ∀ d ∈ Finset.Icc (-|b| - 1) |b|, (d.negOnePow : ℤ) * (i d + i (d + 1) : ℕ) =
      (d.negOnePow : ℤ) * i d - ((d + 1).negOnePow : ℤ) * i (d + 1) := fun d _ => by
    rw [Int.negOnePow_succ]
    push_cast
    ring
  rw [Finset.sum_congr rfl htel, Finset.sum_sub_distrib, sub_eq_zero]
  have hl : ∑ d ∈ Finset.Icc (-|b| - 1) |b|, ((d + 1).negOnePow : ℤ) * i (d + 1) =
      ∑ d ∈ Finset.Icc (-|b|) (|b| + 1), (d.negOnePow : ℤ) * i d := by
    refine Finset.sum_bij' (fun d _ => d + 1) (fun d _ => d - 1) ?_ ?_ ?_ ?_ ?_ <;>
      intro d hd <;> simp only [Finset.mem_Icc] at * <;> omega
  rw [hl]
  have hs1 : ∑ d ∈ Finset.Icc (-|b|) |b|, (d.negOnePow : ℤ) * i d =
      ∑ d ∈ Finset.Icc (-|b| - 1) |b|, (d.negOnePow : ℤ) * i d := by
    refine Finset.sum_subset (fun d hd => ?_) (fun d hd hd' => ?_)
    · simp only [Finset.mem_Icc] at *
      omega
    · simp only [Finset.mem_Icc] at *
      rw [hzero d (Or.inl (by omega))]
      simp
  have hs2 : ∑ d ∈ Finset.Icc (-|b|) |b|, (d.negOnePow : ℤ) * i d =
      ∑ d ∈ Finset.Icc (-|b|) (|b| + 1), (d.negOnePow : ℤ) * i d := by
    refine Finset.sum_subset (fun d hd => ?_) (fun d hd hd' => ?_)
    · simp only [Finset.mem_Icc] at *
      omega
    · simp only [Finset.mem_Icc] at *
      rw [hzero d (Or.inr (by omega))]
      simp
  rw [← hs1, hs2]

end Diagram

end Grid
