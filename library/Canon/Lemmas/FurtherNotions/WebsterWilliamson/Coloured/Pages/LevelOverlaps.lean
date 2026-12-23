import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LowerClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebComplex

/-!
# Overlaps of the open cells for neighbouring levels

If the level of a letter of a coloured diagram grows by one, then the minors of both levels are
invertible on an open part of the cell for the first levels. There the map of a negative letter can
be computed from cohomology classes on the closed part where the first columns of the square blocks
vanish.

## Main definitions

* `WebsterWilliamson.toNextLevelCell`: the inclusion of the overlap in the cell for the next levels.
* `WebsterWilliamson.nextCharacter`: the character of the index that is moved.

## Main results

* `WebsterWilliamson.lower_move_eq`: the map of a negative letter.
-/

open CategoryTheory FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

universe v

namespace WebsterWilliamson

open QuotientStack Soergel Braid.BraidGroup

namespace Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {I J : ι → ℕ} {t : ι}

/-- If one level grows by one, then the first columns of the square blocks get one more index. -/
theorem mem_levelColumns_of_next (hJ : J t = I t + 1) (h : ∀ s ≠ t, J s = I s) (ht : I t < m t)
    {a : W.Vertex} {q : Fin N} : q ∈ levelColumns κ J a ↔
      q ∈ levelColumns κ I a ∨ a = (κ t).vertex ∧ q = (κ t).col ⟨I t, ht⟩ := by
  constructor
  · rintro ⟨s, hs, j, hj, rfl⟩
    obtain rfl | hst := eq_or_ne s t
    · rw [hJ, Nat.lt_succ_iff] at hj
      obtain hj | hj := hj.lt_or_eq
      · exact .inl ⟨s, hs, j, hj, rfl⟩
      · exact .inr ⟨hs.symm, congrArg _ (Fin.ext hj)⟩
    · exact .inl ⟨s, hs, j, hj.trans_eq (h s hst), rfl⟩
  · rintro (⟨s, hs, j, hj, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨s, hs, j, hj.trans_le ?_, rfl⟩
      obtain rfl | hst := eq_or_ne s t
      exacts [hJ ▸ Nat.le_succ _, (h s hst).ge]
    · exact ⟨t, rfl, ⟨I t, ht⟩, hJ ▸ Nat.lt_succ_self _, rfl⟩

end Web

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The rows of the square block of a letter are not among the first columns. -/
theorem row_notMem_levelColumns {I : Fin w.length → ℕ} (hI : ∀ t, I t ≤ maxLevel μ w t)
    (t : Fin w.length) (i : Fin _) :
    (letterCorner μ w t).row i ∉ Web.levelColumns (letterCorner μ w) I (letterMiddle w t) := by
  rw [mem_levelColumns_letterMiddle hI]
  refine fun h ↦ h.2.not_ge ?_
  have h₁ := (hI t).trans (min_le_left _ _)
  change _ ≤ ∑ r ∈ Finset.Iio (hi n w[t].1), Singular.endColours (w.take t) μ r + i
  rw [sum_Iio_hi]
  lia

theorem isFlag_toLevelWeb (I : Levels μ w) : (toLevelWeb I).IsFlag where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ h :=
    (refinedBlocks_eq_iff _ _).2 ((wordWeb_vertex_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).1 h)
  injective_edge _ := Function.injective_id

variable {I J : Levels μ w} {t : Fin w.length} (h : I.IsNext t J)

theorem index_notMem_levelColumns : (LevelWebs.closed.move h).index ∉
    Web.levelColumns (letterCorner μ w) (fun t ↦ (I t : ℕ)) (letterMiddle w t) := by
  rw [mem_levelColumns_letterMiddle fun t ↦ Nat.lt_succ_iff.1 (I t).2]
  exact fun h ↦ h.2.ne rfl

theorem mem_levelColumns_iff (a : (colouredWeb μ w).Vertex) (q : Fin (∑ r, μ r)) :
    q ∈ Web.levelColumns (letterCorner μ w) (fun t ↦ (J t : ℕ)) a ↔
      q ∈ Web.levelColumns (letterCorner μ w) (fun t ↦ (I t : ℕ)) a ∨
        a = letterMiddle w t ∧ q = (LevelWebs.closed.move h).index := by
  have ht := (LevelWebs.lt_maxLevel h).trans_le (min_le_right _ _)
  have e : (letterCorner μ w t).col ⟨I t, ht⟩ = (LevelWebs.closed.move h).index := Fin.ext <|
    congrArg (· + (I t : ℕ)) (sum_Iio_lo w[t].1 fun _ hr hr' ↦
      congrArg _ (Singular.adjSwap_apply_of_ne w[t].1 hr hr'))
  exact (Web.mem_levelColumns_of_next h.1 h.2 ht).trans (by rw [e]; rfl)

section Overlap

variable (k : Type) [Field k]

/-- The inclusion of the overlap in the open substack for the next levels. -/
def toNextLevelCell : Map (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k))
    ((levelCut J).cell k) :=
  (LevelWebs.closed.move h).toNextCell (levelCut J) (toLevelWeb I) k (index_notMem_levelColumns h)
    (mem_levelColumns_iff h)

/-- The character of the next index on the edge on the right. -/
def nextCharacter :
    Character (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k)) :=
  ((colouredWeb μ w).flags.strandCharacter k ((colouredWeb μ w).right (letterMiddle w t))
    (LevelWebs.closed.move h).index fun _ ↦ id).pullback
      ((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k)

theorem isSmooth_toNextLevelCell : (toNextLevelCell h k).IsSmooth :=
  (LevelWebs.closed.move h).isSmooth_toNextCell (toLevelWeb I) (index_notMem_levelColumns h)
    (mem_levelColumns_iff h)

variable {k}

/-- The first columns of the square blocks for the next levels vanish on block diagonal matrices. -/
theorem overlapEquations_eq_top {σ : Fin w.length → ℤˣ} {s : ℤˣ} {A : Type} [CommRing A]
    [Algebra k A]
    {x : (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k)).Points A}
    (hx : ((toKernelWeb J).map k).onPoints
      (((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k).onPoints x) ∈
        (levelOpen k (injective_letterCorner μ w) σ (fun t ↦ J t) s).1 A) :
    ((LevelWebs.closed.move h).overlapEquations (toLevelWeb I) k).ideal x = ⊤ := by
  refine top_le_iff.1 (Eq.trans_le (Eq.symm hx) (Ideal.span_mono ?_))
  rintro _ ⟨a, p, ⟨t', rfl, ⟨i, hi⟩, j, hj, hj'⟩, rfl⟩
  refine ⟨_, p, fun h' ↦ ?_, rfl⟩
  have key := (refinedBlocks_eq_iff _ _).1 ((LevelWebs.closed.move h).vertex_eq_of_cutPivot
    (h' := levelCut J) (toLevelWeb I) (mem_levelColumns_iff h) h')
  refine row_notMem_levelColumns (fun t ↦ Nat.lt_succ_iff.1 (J t).2) t' i (hi ▸ key.2.2 ?_)
  exact ⟨t', rfl, j, hj.trans_le (Set.indicator_le_self _ _ t'), hj'⟩

section Cohomology

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{v} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{v} k F ℓ) {b : ℤ} {ε : ℕ} (hε : ε ≤ 1)

include hε in
/-- **The map of a negative letter from classes on overlaps.** -/
theorem lower_move_eq {σ : Fin w.length → ℤˣ} {s : ℤˣ}
    {U : OpenPart (Weil.openSubstack ((LevelWebs.closed.move h).overlap (toLevelWeb I) k))}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, ((toKernelWeb J).map k).onPoints
      (((LevelWebs.closed.move h).ofOverlap (toLevelWeb I) k).onPoints x) ∈
        (levelOpen k (injective_letterCorner μ w) σ (fun t ↦ J t) s).1 A)
    (hs : ((levelMap I k).comp
      ((LevelWebs.closed.move h).overlap (toLevelWeb I) k).inclusion).IsSmooth)
    (hs' : ((levelMap J k).comp (toNextLevelCell h k)).IsSmooth)
    {y : ⨁ n, Piece F ℓ ((LevelWebs.closed.web I).stack k) b ε n}
    {y' : Fin (LevelWebs.closed.move h).rank →
      ⨁ n, Piece F ℓ ((LevelWebs.closed.web J).stack k) b ε n}
    (H : pullSum F ℓ hs b ε y - ∑ i : Fin _, (c.mulSum (nextCharacter h k) ^ (i : ℕ))
      (pullSum F ℓ hs' b ε (y' i)) ∈ QuotientStack.vanishing F ℓ b ε U) :
    (LevelWebs.closed.move h).lower (c.flagTheory b hε) y =
      y' ⟨(LevelWebs.closed.move h).rank - 1,
        Nat.sub_lt (LevelWebs.closed.move h).rank_pos one_pos⟩ :=
  have hv (a : Fin (2 * w.length + 1)) : (LevelWebs.closed.move h).vertex a = a := rfl
  have he (x : Fin (2 * w.length + 1)) : (LevelWebs.closed.move h).edge x = x := rfl
  (LevelWebs.closed.move h).lower_eq_of_mem_vanishing c hε (g' := toLevelWeb J)
    (isFlag_toLevelWeb I) (index_notMem_levelColumns h) (mem_levelColumns_iff h) hv he
    (fun A _ _ x hx ↦ overlapEquations_eq_top h (hU A x hx)) (fun _ _ _ _ ↦ rfl) hs hs' H

end Cohomology

end Overlap

end WebsterWilliamson
