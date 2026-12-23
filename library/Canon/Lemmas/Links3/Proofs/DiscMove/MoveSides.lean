import Canon.Bridge.Proofs.BarNatan.BigonSides
import Canon.Bridge.Proofs.BarNatan.TriangleFootprint

/-!
# The sides of a drawn Reidemeister move

A Reidemeister move between two drawings over a set of the plane says the same about each of them:
which crossings and which edges are drawn over the set.

## Main definitions

* `Published3.Links.DiscMove.HasSides`.

## Main results

* `Published3.Links.DiscMove.hasSides_old`, `Published3.Links.DiscMove.hasSides_new`.
-/

noncomputable section

open Set
open Canon (LinkDiagram Link)
open Canon.LinkHomology (ReidemeisterMove ReidemeisterOneData ReidemeisterTwoData)

namespace Published3.Links.DiscMove

/-- What a drawn Reidemeister move says about one of its drawings: the crossings over the closure
of `U` are those in `I`, and they are over `U`; the sides, given by the slots at their ends, join
such crossings and are drawn over `U`, and no other edge at these crossings is drawn over the
closure of `U`; a side does not go on as a side through a crossing. -/
structure HasSides {D : LinkDiagram} {L : Link} (V : D.Drawing L) (U : Set (ℝ × ℝ))
    (I : Finset (Fin D.numCrossings)) (S : Fin D.numCrossings × Fin 4 → Prop) : Prop where
  /-- The crossings over the closure are in `I`. -/
  mem_of_closure : ∀ d, V.crossingPoint d ∈ closure U → d ∈ I
  /-- The crossings in `I` are over the set. -/
  mem : ∀ d ∈ I, V.crossingPoint d ∈ U
  /-- The sides are at crossings in `I`. -/
  mem_of_side : ∀ x, S x → x.1 ∈ I
  /-- The sides are drawn over the set. -/
  inside : ∀ x, S x → V.EdgeInside x U
  /-- The edges drawn over the closure are sides. -/
  of_inside : ∀ x, x.1 ∈ I → V.EdgeInside x (closure U) → S x
  /-- No side goes on as a side through a crossing. -/
  not_opposite : ∀ x, S x → ¬ S (D.opposite x)

variable {D D' : LinkDiagram} {m : ReidemeisterMove D D'}

/-- Every crossing after a move is one of the move or comes from a crossing before it. -/
theorem exists_outerCrossing (m : ReidemeisterMove D D') {d : Fin D'.numCrossings}
    (hd : d ∉ m.innerNew) : ∃ e, e ∉ m.innerOld ∧ m.outerCrossing e = d := by
  cases m with
  | one M =>
    have hne : (d : ℕ) ≠ D.numCrossings := fun e => hd (by
      simp [ReidemeisterMove.innerNew, ReidemeisterOneData.crossing, Fin.ext_iff, e])
    have h₁ := d.isLt
    have h₂ := M.numCrossings_eq
    exact ⟨⟨d, by omega⟩, by simp [ReidemeisterMove.innerOld], rfl⟩
  | two M =>
    have hne : (d : ℕ) ≠ D.numCrossings ∧ (d : ℕ) ≠ D.numCrossings + 1 := by
      refine ⟨fun e => hd ?_, fun e => hd ?_⟩ <;>
        simp [ReidemeisterMove.innerNew, ReidemeisterTwoData.crossingA,
          ReidemeisterTwoData.crossingB, Canon.LinkHomology.newCrossing, Fin.ext_iff, e]
    have h₁ := d.isLt
    have h₂ := M.numCrossings_eq
    exact ⟨⟨d, by omega⟩, by simp [ReidemeisterMove.innerOld], rfl⟩
  | three M =>
    refine ⟨Fin.cast M.numCrossings_eq.symm d, fun he => hd ?_, rfl⟩
    simpa [ReidemeisterMove.innerOld, ReidemeisterMove.innerNew,
      Canon.LinkHomology.ReidemeisterThreeData.samePlace, Fin.ext_iff] using he
  | mirrorThree M =>
    refine ⟨Fin.cast M.numCrossings_eq.symm d, fun he => hd ?_, rfl⟩
    have hc : ∀ k : Fin D.numCrossings, Fin.cast M.numCrossings_eq.symm d = k →
        d = M.samePlace k := fun k hk => by rw [← hk]; rfl
    exact Finset.mem_insert.2 ((Finset.mem_insert.1 he).imp (hc _) fun he =>
      Finset.mem_insert.2 ((Finset.mem_insert.1 he).imp (hc _) fun he =>
        Finset.mem_singleton.2 (hc _ (Finset.mem_singleton.1 he))))

/-- A side before a move does not go on as a side through a crossing. -/
theorem not_isOldSide_opposite (m : ReidemeisterMove D D') {x : Fin D.numCrossings × Fin 4}
    (hx : m.IsOldSide x) : ¬ m.IsOldSide (D.opposite x) := by
  have hslide : Nonempty m.Slide → ¬ m.IsOldSide (D.opposite x) := fun ⟨S⟩ => by
    rw [S.isOldSide_iff] at hx ⊢
    exact S.triangle.not_isSide_opposite hx
  cases m with
  | one M | two M => exact absurd hx (by simp [ReidemeisterMove.IsOldSide,
      ReidemeisterMove.oldSides])
  | three M => exact hslide (ReidemeisterMove.exists_slide (.inl ⟨M, rfl⟩))
  | mirrorThree M => exact hslide (ReidemeisterMove.exists_slide (.inr ⟨M, rfl⟩))

/-- A side after a move does not go on as a side through a crossing. -/
theorem not_isNewSide_opposite (m : ReidemeisterMove D D') {x : Fin D'.numCrossings × Fin 4}
    (hx : m.IsNewSide x) : ¬ m.IsNewSide (D'.opposite x) := by
  have hslide : Nonempty m.Slide → ¬ m.IsNewSide (D'.opposite x) := fun ⟨S⟩ => by
    obtain ⟨y, rfl⟩ := (S.crossing.surjective.prodMap Function.surjective_id) x
    have he : D'.opposite (Prod.map S.crossing id y) = Prod.map S.crossing id (D.opposite y) := rfl
    rw [S.isNewSide_iff] at hx
    rw [he, S.isNewSide_iff]
    exact S.triangle.not_isSide_opposite hx
  cases m with
  | one M =>
    have hk : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
    have hiff : ∀ y, (ReidemeisterMove.one M).IsNewSide y ↔
        y = (M.crossing, M.s) ∨ y = (M.crossing, M.s + 1) := fun y => by
      simp only [ReidemeisterMove.IsNewSide, ReidemeisterMove.newSides, List.mem_singleton]
      refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
      · rw [← hk, ← h, D'.edge_edge]
      · rw [h, ← hk, D'.edge_edge]
    have h4 : ∀ s : Fin 4, s + 2 ≠ s ∧ s + 2 ≠ s + 1 ∧ s + 1 + 2 ≠ s ∧ s + 1 + 2 ≠ s + 1 := by
      decide
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h4 M.s
    rw [hiff] at hx ⊢
    rcases hx with rfl | rfl <;>
      simp [Canon.UnorientedDiagram.opposite, h₁, h₂, h₃, h₄]
  | two M =>
    have hab : M.crossingA ≠ M.crossingB := M.isBigon.1
    have h4 : ∀ s : Fin 4, s + 2 ≠ s ∧ s + 2 ≠ s + 3 ∧ s + 3 + 2 ≠ s ∧ s + 3 + 2 ≠ s + 3 ∧
        s + 2 ≠ s + 1 ∧ s + 1 + 2 ≠ s ∧ s + 1 + 2 ≠ s + 1 := by
      decide
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h4 M.s
    obtain ⟨k₁, -, -, -, k₂, k₃, k₄⟩ := h4 M.t
    rw [M.isNewSide_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [Canon.UnorientedDiagram.opposite, ReidemeisterTwoData.IsInner, hab, hab.symm, h₁, h₂,
        h₃, h₄, k₁, k₂, k₃, k₄]
  | three M => exact hslide (ReidemeisterMove.exists_slide (.inl ⟨M, rfl⟩))
  | mirrorThree M => exact hslide (ReidemeisterMove.exists_slide (.inr ⟨M, rfl⟩))

/-- The sides before a move are at its crossings. -/
theorem mem_innerOld_of_isOldSide (m : ReidemeisterMove D D') {x : Fin D.numCrossings × Fin 4}
    (hx : m.IsOldSide x) : x.1 ∈ m.innerOld := by
  have hslide : Nonempty m.Slide → x.1 ∈ m.innerOld := fun ⟨S⟩ =>
    (S.mem_innerOld _).2 (S.triangle.isCorner ((S.isOldSide_iff x).1 hx))
  cases m with
  | one M | two M => exact absurd hx (by simp [ReidemeisterMove.IsOldSide,
      ReidemeisterMove.oldSides])
  | three M => exact hslide (ReidemeisterMove.exists_slide (.inl ⟨M, rfl⟩))
  | mirrorThree M => exact hslide (ReidemeisterMove.exists_slide (.inr ⟨M, rfl⟩))

/-- The sides after a move are at its crossings. -/
theorem mem_innerNew_of_isNewSide (m : ReidemeisterMove D D') {x : Fin D'.numCrossings × Fin 4}
    (hx : m.IsNewSide x) : x.1 ∈ m.innerNew := by
  have hslide : Nonempty m.Slide → x.1 ∈ m.innerNew := fun ⟨S⟩ => by
    obtain ⟨y, rfl⟩ := (S.crossing.surjective.prodMap Function.surjective_id) x
    exact (S.mem_innerNew _).2 (S.triangle.isCorner ((S.isNewSide_iff y).1 hx) :)
  cases m with
  | one M =>
    have hk : D'.edge (M.crossing, M.s) = (M.crossing, M.s + 1) := M.isKink
    rcases hx with hx | hx <;> rw [ReidemeisterMove.newSides, List.mem_singleton] at hx
    · exact Finset.mem_singleton.2 (congrArg Prod.fst hx)
    · rw [← D'.edge_edge x, hx]
      exact Finset.mem_singleton.2 (congrArg Prod.fst hk)
  | two M =>
    rcases (M.isNewSide_iff x).1 hx with rfl | rfl | rfl | rfl <;>
      simp [ReidemeisterMove.innerNew]
  | three M => exact hslide (ReidemeisterMove.exists_slide (.inl ⟨M, rfl⟩))
  | mirrorThree M => exact hslide (ReidemeisterMove.exists_slide (.inr ⟨M, rfl⟩))

variable {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'} {U : Set (ℝ × ℝ)}

/-- The drawing before a drawn move. -/
theorem hasSides_old (h : m.IsDrawnOver V V' U) : HasSides V U m.innerOld m.IsOldSide := by
  obtain ⟨⟨hout, hin, -⟩, hold, -, hold', -⟩ := (ReidemeisterMove.isDrawnOver_iff_footprint m).1 h
  exact ⟨fun d hd => by_contra fun hn => (hout d hn).2.1 hd, hin,
    fun x => mem_innerOld_of_isOldSide m, hold, fun x hx => hold' x (hin _ hx),
    fun x => not_isOldSide_opposite m⟩

/-- The drawing after a drawn move. -/
theorem hasSides_new (h : m.IsDrawnOver V V' U) : HasSides V' U m.innerNew m.IsNewSide := by
  obtain ⟨⟨hout, -, hin, -⟩, -, hnew, -, hnew'⟩ :=
    (ReidemeisterMove.isDrawnOver_iff_footprint m).1 h
  refine ⟨fun d hd => by_contra fun hn => ?_, hin, fun x => mem_innerNew_of_isNewSide m, hnew,
    fun x hx => hnew' x (hin _ hx), fun x => not_isNewSide_opposite m⟩
  obtain ⟨e, he, rfl⟩ := exists_outerCrossing m hn
  obtain ⟨-, h₁, h₂⟩ := hout e he
  exact h₁ (h₂ ▸ hd)

end Published3.Links.DiscMove
