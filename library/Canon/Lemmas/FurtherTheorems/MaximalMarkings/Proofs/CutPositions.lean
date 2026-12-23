/-
The positions of a new cut in a piece of a marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CommonCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawCuts
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnMove
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.GapMap
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.FixedChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Size
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Same
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TwoPieces

/-!
# The positions of cuts

In a disc with a row of holes a round circle surrounds some neighbouring holes.  Such a circle is a
new cut of a piece, and its position determines the finer marking.  Two cuts may be drawn together
if one is inside or outside the other, or if they lie in different pieces.

## Main definitions

* `FurtherTheorems.MaximalMarkings.Refines`: refinements by one cut.
* `FurtherTheorems.MaximalMarkings.HasCutAt`: refinements by a cut in a given position.

## Main results

* `FurtherTheorems.MaximalMarkings.HasCutAt.exists_nested`, `HasCutAt.exists_disjoint` and
  `HasCutAt.exists_of_ne`: common refinements.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The circle over an interval surrounds those over smaller intervals. -/
theorem abs_add_lt_of_interval {x y x' y' : ℝ} (h : x < x') (h' : y' < y) :
    |(x' + y') / 2 - (x + y) / 2| + (y' - x') / 2 < (y - x) / 2 := by
  rcases abs_cases ((x' + y') / 2 - (x + y) / 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- Circles over disjoint intervals are outside each other. -/
theorem add_lt_abs_of_interval {x y x' y' : ℝ} (h : y < x') :
    (y - x) / 2 + (y' - x') / 2 < |(x' + y') / 2 - (x + y) / 2| :=
  lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The holes to the left of a circle and inside it are among all holes. -/
theorem card_leftHoles_add_le (a : Finset ℂ) (b r : ℝ) :
    (leftHoles a b r).card + (innerHoles a b r).card ≤ a.card := by
  rw [← Finset.card_union_of_disjoint]
  · exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))).trans Finset.card_image_le
  · exact Finset.disjoint_filter.2 fun y _ hy hy' => hy.2.not_gt hy'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M M' N N' : Marking X} {R R' : ℝ} {a a' : Finset ℂ} {φ φ' : ℂ → S}
  {i j i' j' : ℕ}

/-- An F-move leads from `N` to `M`, up to isotopies and the distinguished edges. -/
def Refines (N M : Marking X) : Prop :=
  ∃ N' M', IsSame N N' ∧ IsFMove N' M' ∧ IsSame M' M

/-- The marking `N` has one cut more than `M`.  In the chart `φ` of a piece of `M` it is a round
circle with `i` holes to the left and `j` holes inside. -/
def HasCutAt (M : Marking X) (R : ℝ) (a : Finset ℂ) (φ : ℂ → S) (i j : ℕ) (N : Marking X) : Prop :=
  ∃ b r N', IsDrawnCut R a φ b r N' M ∧ IsSame N N' ∧ (leftHoles a b r).card = i ∧
    (innerHoles a b r).card = j

/-- A marking is the same as itself. -/
theorem IsSame.refl (M : Marking X) : IsSame M M :=
  isSame_of_equiv (Setoid.refl M)

/-- An F-move is a refinement. -/
theorem Refines.of_isFMove (h : IsFMove N M) : Refines N M :=
  ⟨N, M, .refl N, h, .refl M⟩

/-- The chart draws the edges of the given marking below. -/
theorem HasCutAt.isLowerChart (h : HasCutAt M R a φ i j N) : IsLowerChart M R a φ := by
  obtain ⟨b, r, N₁, h₁, -⟩ := h
  exact h₁.isLowerChart

/-- There are at least as many holes as to the left of the circle and inside it. -/
theorem HasCutAt.add_le (h : HasCutAt M R a φ i j N) : i + j ≤ a.card := by
  obtain ⟨b, r, N₁, -, -, rfl, rfl⟩ := h
  exact card_leftHoles_add_le a b r

/-- Cuts occur in all positions. -/
theorem IsLowerChart.exists_hasCutAt (hφ : IsLowerChart M R a φ) (h : i + j ≤ a.card) :
    ∃ N, HasCutAt M R a φ i j N := by
  obtain ⟨g, hg⟩ := hφ.isRowDisc.exists_gapMap
  obtain ⟨-, h₁, h₂, h₃⟩ := hg i (i + j) 0 (by norm_num) (1 / 2) (by norm_num)
    (by push_cast; linarith [j.cast_nonneg (α := ℝ)]) h
  obtain ⟨N, hN⟩ := hφ.exists_isDrawnCut h₁
  exact ⟨N, _, _, N, hN, .refl N, h₂, by omega⟩

variable [FiniteDimensional ℝ E]

/-- Refinements between markings which agree up to isotopy and the distinguished edges. -/
theorem Refines.congr (h : Refines N M) (hN : IsSame N' N) (hM : IsSame M' M) : Refines N' M' := by
  obtain ⟨N₁, M₁, h₁, h₂, h₃⟩ := h
  exact ⟨N₁, M₁, hN.trans h₁, h₂, h₃.trans hM.symm⟩

/-- The size after one more cut. -/
theorem HasCutAt.size_add (h : HasCutAt M R a φ i j N) :
    size N + (a.card - 2) = size M + (j - 2) + (a.card - j - 1) := by
  obtain ⟨b, r, N₁, h₁, hN, -, rfl⟩ := h
  have h₂ := h₁.size_add
  have h₃ := h₁.isRoundCut.card_add_card
  have h₄ : 0 < (outerHoles a b r).card := Finset.card_pos.2 ⟨b, Finset.mem_insert_self _ _⟩
  rw [size_eq_of_isSame hN]
  omega

/-- A drawn cut is a refinement. -/
theorem IsDrawnCut.refines {b r : ℝ} (h : IsDrawnCut R a φ b r N M) : Refines N M :=
  h.exists_isFMove

namespace HasCutAt

/-- The marking with one more cut refines the given one. -/
theorem refines (h : HasCutAt M R a φ i j N) : Refines N M := by
  obtain ⟨b, r, N₁, h₁, hN, -⟩ := h
  exact h₁.refines.congr hN (.refl M)

/-- The position determines the marking. -/
theorem isSame (h : HasCutAt M R a φ i j N) (h' : HasCutAt M R a φ i j N') : IsSame N N' := by
  obtain ⟨b, r, N₁, h₁, hN, rfl, rfl⟩ := h
  obtain ⟨b', r', N₁', h₁', hN', hl, hi⟩ := h'
  exact (hN.trans (h₁.isSame h₁' hl.symm hi.symm)).trans hN'.symm

/-- **Cuts may be drawn in any chart** of their piece. -/
theorem exists_hasCutAt (hN : HasCutAt M R a φ i j N) (hφ : IsLowerChart M R' a' φ')
    (hU : φ '' openHoledDisc R a = φ' '' openHoledDisc R' a') :
    ∃ i' j', HasCutAt M R' a' φ' i' j' N := by
  obtain ⟨b, r, N₁, h, e, -⟩ := hN
  obtain ⟨b', r', N₂, h', e'⟩ := h.exists_isSame hφ hU
  exact ⟨_, _, b', r', N₂, h', e.trans e', rfl, rfl⟩

variable [T2Space S]

/-- **One cut inside the other.**  Both may be drawn together.  The last lines say when the other
cut still leaves at least three boundary circles on both sides. -/
theorem exists_nested (hN : HasCutAt M R a φ i j N)
    (hN' : HasCutAt M R a φ i' j' N') (h : i ≤ i') (h' : i' + j' ≤ i + j) :
    ∃ K, Refines K N ∧ Refines K N' ∧ (2 ≤ j' → j' < j → size K < size N) ∧
      (j' < j → j < a.card → size K < size N') := by
  have hφ := hN.isLowerChart
  have hp := hN.add_le
  obtain ⟨g, hg⟩ := hφ.isRowDisc.exists_gapMap
  have hi : (i : ℝ) ≤ i' := by exact_mod_cast h
  have hj : (i' + j' : ℝ) ≤ i + j := by exact_mod_cast h'
  have hj0 := j'.cast_nonneg (α := ℝ)
  obtain ⟨-, h₁, h₂, h₃⟩ := hg i (i + j) 0 (by norm_num) (3 / 4) (by norm_num)
    (by push_cast; linarith) hp
  obtain ⟨-, h₁', h₂', h₃'⟩ := hg i' (i' + j') (1 / 4) (by norm_num) (1 / 2) (by norm_num)
    (by push_cast; linarith) (h'.trans hp)
  have hl := (hg i i' 0 (by norm_num) (1 / 4) (by norm_num) (by linarith) (by omega)).1
  have hr := (hg (i' + j') (i + j) (1 / 2) (by norm_num) (3 / 4) (by norm_num)
    (by push_cast; linarith) hp).1
  obtain ⟨N₁, N₁', K, hN₁, hN₁', ⟨_, _, _, _, _, hK, hc⟩, ⟨_, _, _, _, _, hK', hc'⟩⟩ :=
    hφ.exists_common h₁ h₁' (.inl (abs_add_lt_of_interval hl hr))
  have e : IsSame N N₁ := hN.isSame ⟨_, _, N₁, hN₁, .refl _, h₂, by omega⟩
  have e' : IsSame N' N₁' := hN'.isSame ⟨_, _, N₁', hN₁', .refl _, h₂', by omega⟩
  have hc := hc.1 (abs_add_lt_of_interval hl hr)
  have hc' := hc'.2.1 (by rw [abs_sub_comm]; exact abs_add_lt_of_interval hl hr)
  have hout := h₁.card_add_card
  refine ⟨K, hK.refines.congr (.refl K) e, hK'.refines.congr (.refl K) e', fun h2 hlt => ?_,
    fun hlt hp => ?_⟩
  · rw [size_eq_of_isSame e]
    refine hK.size_lt (by omega) (hc.2 ▸ Nat.succ_le_succ (Finset.card_pos.2
      (Finset.sdiff_nonempty.2 fun hs => ?_)))
    have := Finset.card_le_card hs
    omega
  · rw [size_eq_of_isSame e']
    refine hK'.size_lt (hc'.1 ▸ Nat.succ_le_succ (Finset.card_pos.2
      (Finset.sdiff_nonempty.2 fun hs => ?_))) (by omega)
    have := Finset.card_le_card hs
    omega

/-- **Cuts outside each other** may be drawn together. -/
theorem exists_disjoint (hN : HasCutAt M R a φ i j N)
    (hN' : HasCutAt M R a φ i' j' N') (h : i + j ≤ i') :
    ∃ K, Refines K N ∧ Refines K N' ∧ (2 ≤ j' → size K < size N) ∧ (2 ≤ j → size K < size N') := by
  have hφ := hN.isLowerChart
  have hp := hN'.add_le
  obtain ⟨g, hg⟩ := hφ.isRowDisc.exists_gapMap
  have hi : (i + j : ℝ) ≤ i' := by exact_mod_cast h
  have hj0 := j.cast_nonneg (α := ℝ)
  have hj0' := j'.cast_nonneg (α := ℝ)
  obtain ⟨hl, h₁, h₂, h₃⟩ := hg i (i + j) 0 (by norm_num) (1 / 4) (by norm_num)
    (by push_cast; linarith) (by omega)
  obtain ⟨hr, h₁', h₂', h₃'⟩ := hg i' (i' + j') (1 / 2) (by norm_num) (3 / 4) (by norm_num)
    (by push_cast; linarith) hp
  have hm := (hg (i + j) i' (1 / 4) (by norm_num) (1 / 2) (by norm_num)
    (by push_cast; linarith) (by omega)).1
  obtain ⟨N₁, N₁', K, hN₁, hN₁', ⟨_, _, _, _, _, hK, hc⟩, ⟨_, _, _, _, _, hK', hc'⟩⟩ :=
    hφ.exists_common h₁ h₁' (.inr (.inr (add_lt_abs_of_interval hm)))
  have e : IsSame N N₁ := hN.isSame ⟨_, _, N₁, hN₁, .refl _, h₂, by omega⟩
  have e' : IsSame N' N₁' := hN'.isSame ⟨_, _, N₁', hN₁', .refl _, h₂', by omega⟩
  have hc := hc.2.2 (add_lt_abs_of_interval hm)
  have hc' := hc'.2.2 (by rw [abs_sub_comm, add_comm]; exact add_lt_abs_of_interval hm)
  refine ⟨K, hK.refines.congr (.refl K) e, hK'.refines.congr (.refl K) e',
    fun h2 => ?_, fun h2 => ?_⟩
  · rw [size_eq_of_isSame e]
    exact hK.size_lt (by omega) hc.2
  · rw [size_eq_of_isSame e']
    exact hK'.size_lt (by omega) hc'.2

/-- **Cuts in different pieces** may be drawn together. -/
theorem exists_of_ne (hN : HasCutAt M R a φ i j N) (hN' : HasCutAt M R' a' φ' i' j' N')
    (hU : φ '' openHoledDisc R a ≠ φ' '' openHoledDisc R' a') :
    ∃ K, Refines K N ∧ Refines K N' ∧ (2 ≤ j' → j' < a'.card → size K < size N) ∧
      (2 ≤ j → j < a.card → size K < size N') := by
  obtain ⟨b, r, N₁, h, e, -, rfl⟩ := hN
  obtain ⟨b', r', N₁', h', e', -, rfl⟩ := hN'
  obtain ⟨K, hK, hK'⟩ := h.exists_common_of_ne h' hU
  have := h.isRoundCut.card_add_card
  have := h'.isRoundCut.card_add_card
  refine ⟨K, hK.refines.congr (.refl K) e, hK'.refines.congr (.refl K) e', fun h₁ h₂ => ?_,
    fun h₁ h₂ => ?_⟩
  · exact size_eq_of_isSame e ▸ hK.size_lt h₁ (by omega)
  · exact size_eq_of_isSame e' ▸ hK'.size_lt h₁ (by omega)

end HasCutAt

end FurtherTheorems.MaximalMarkings
