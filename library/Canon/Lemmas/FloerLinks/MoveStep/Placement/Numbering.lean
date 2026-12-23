/-
Numberings of the arcs of a move and what pictures say in them.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightPictures

/-!
# Numbered arcs of a move

The arcs in a disc can be numbered by segments on them and alike on the two sides of a move; in a
picture arcs and times tell how crossings lie.

## Main results

* `FloerLinks.MovePlacement.exists_numbering`, `…exists_aligned`: the numberings.
* `FloerLinks.MovePlacement.IsArcPicture.sameArc_iff`, `…precedes_iff`: reading pictures.
* `FloerLinks.MovePlacement.setOf_crossings_eq`: the crossings in the disc, listed.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {a m k : ℕ} {L L' : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {g' : Fin a → ℕ → Fin D'.numEdges}

/-- The crossings in the disc are any `k` different ones of them. -/
theorem setOf_crossings_eq (hn : D.numCrossings = m + k) {F : Fin k → Fin D.numCrossings}
    (hF : Function.Injective F) (hm : ∀ i, m ≤ (F i : ℕ)) :
    {x : Fin D.numCrossings | m ≤ (x : ℕ)} = range F := by
  refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 hm)
  have hx' : m ≤ (x : ℕ) := hx
  set G : Fin k → Fin k := fun i => ⟨F i - m, by have := (F i).isLt; have := hm i; omega⟩ with hG
  have hGi : Function.Injective G := fun i j e => by
    have e' := congrArg Fin.val e
    simp only [hG] at e'
    refine hF (Fin.ext ?_)
    have := hm i
    have := hm j
    omega
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hGi) ⟨x - m, by have := x.isLt; omega⟩
  have e' := congrArg Fin.val hi
  simp only [hG] at e'
  refine ⟨i, Fin.ext ?_⟩
  have := hm i
  omega

/-- Being on one arc is symmetric. -/
theorem sameArc_symm {e e' : Fin D.numEdges} (h : SameArc D U e e') : SameArc D U e' e := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

/-- Arcs may be numbered by segments on different arcs. -/
theorem exists_numbering (hD : IsMoveShape D U m a k) (e : Fin a → Fin D.numEdges)
    (he : ∀ i, InDisc D U (e i)) (hne : ∀ i j, i ≠ j → ¬SameArc D U (e i) (e j)) :
    ∃ L g, ∃ _ : IsArcIndex D U L g, ∀ i, SameArc D U (g i 0) (e i) := by
  obtain ⟨L, g, h⟩ := exists_isArcIndex hD
  choose σ l hl hσ using fun i => h.cover (e i) (he i)
  have hinj : Function.Injective σ := fun i j q => by
    by_contra hij
    refine hne i j hij ?_
    rw [← hσ i, ← hσ j, h.sameArc_iff (hl i) (hl j)]
    exact q
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨_, _, h.reindex τ, fun i => ?_⟩
  rw [← hσ i]
  exact (h.sameArc_iff (h.length_pos (τ i)) (hl i)).2 rfl

/-- The arcs of the other side may be numbered alike. -/
theorem exists_aligned (h : IsArcIndex D U L g) (hD' : IsMoveShape D' U m a k)
    (hj : ∀ p q, Joins D U p q ↔ Joins D' U p q) :
    ∃ L' g', ∃ h' : IsArcIndex D' U L' g', ∀ x, h.rimPoint x = h'.rimPoint x := by
  obtain ⟨L', g', h'⟩ := exists_isArcIndex hD'
  obtain ⟨σ, hσ⟩ := h.exists_alike h' hj
  refine ⟨_, _, h'.reindex σ, ?_⟩
  rintro ⟨i, _ | _⟩
  exacts [(hσ i).1, (hσ i).2]

variable {h : IsArcIndex D U L g} {c : ℝ × ℝ} {r : ℝ} {γ : Fin a → ℝ → ℝ × ℝ}
  {p : Fin D.numCrossings → (Fin a × ℝ) × Fin a × ℝ}

/-- The arc of a branch. -/
theorem IsArcPicture.fst_eq (hp : IsArcPicture h m c r γ p) {x : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) {b : Bool} {i : Fin a} (hs : SameArc D U (g i 0) (branch D x b)) :
    (branchTime (p x) b).1 = i := by
  obtain ⟨k, hk, e⟩ := hp.arc x hx b
  rw [← e, h.sameArc_iff (h.length_pos i) hk] at hs
  exact hs.symm

/-- Branches on one arc. -/
theorem IsArcPicture.sameArc_iff (hp : IsArcPicture h m c r γ p) {x y : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) (b b' : Bool) :
    SameArc D U (branch D x b) (branch D y b') ↔
      (branchTime (p x) b).1 = (branchTime (p y) b').1 := by
  obtain ⟨k, hk, e⟩ := hp.arc x hx b
  obtain ⟨k', hk', e'⟩ := hp.arc y hy b'
  rw [← e, ← e']
  exact h.sameArc_iff hk hk'

/-- Branches in order on one arc. -/
theorem IsArcPicture.precedes_iff (hp : IsArcPicture h m c r γ p) {x y : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) (b b' : Bool) :
    Precedes D U (branch D x b) (branch D y b') ↔
      (branchTime (p x) b).1 = (branchTime (p y) b').1 ∧
        (branchTime (p x) b).2 ≤ (branchTime (p y) b').2 := by
  obtain ⟨k, hk, e⟩ := hp.arc x hx b
  obtain ⟨k', hk', e'⟩ := hp.arc y hy b'
  rw [← e, ← e', h.precedes_iff hk hk']
  refine and_congr_right fun hij => ?_
  have := hp.order y x hy hx b' b (branchTime (p x) b).1 k' k (hij ▸ hk') hk (hij ▸ e') e
  rw [← not_lt, ← not_lt, this]

/-- Different branches on one arc have different times. -/
theorem IsArcPicture.time_ne (hp : IsArcPicture h m c r γ p) {x y : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) {b b' : Bool} (hne : (x, b) ≠ (y, b'))
    (ha : (branchTime (p x) b).1 = (branchTime (p y) b').1) :
    (branchTime (p x) b).2 ≠ (branchTime (p y) b').2 := by
  obtain ⟨k, hk, e⟩ := hp.arc x hx b
  obtain ⟨k', hk', e'⟩ := hp.arc y hy b'
  have h₁ := hp.order x y hx hy b b' (branchTime (p x) b).1 k k' hk (ha ▸ hk') e (ha ▸ e')
  have h₂ := hp.order y x hy hx b' b (branchTime (p x) b).1 k' k (ha ▸ hk') hk (ha ▸ e') e
  intro q
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact (h₁.2 hlt).ne q
  · obtain ⟨rfl, rfl⟩ := branch_injective D (e.symm.trans (ha ▸ e'))
    exact hne rfl
  · exact (h₂.2 hlt).ne q.symm

/-- Branches on the two sides that start together lie on arcs with one number. -/
theorem IsArcPicture.startsTogether_iff {h' : IsArcIndex D' U L' g'} {c' : ℝ × ℝ} {r' : ℝ}
    {γ' : Fin a → ℝ → ℝ × ℝ} {p' : Fin D'.numCrossings → (Fin a × ℝ) × Fin a × ℝ}
    (hp : IsArcPicture h m c r γ p) (hp' : IsArcPicture h' m c' r' γ' p')
    (hrim : ∀ x, h.rimPoint x = h'.rimPoint x) {x : Fin D.numCrossings}
    {y : Fin D'.numCrossings} (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) (b b' : Bool) :
    StartsTogether D D' U (branch D x b) (branch D' y b') ↔
      (branchTime (p x) b).1 = (branchTime (p' y) b').1 := by
  obtain ⟨k, hk, e⟩ := hp.arc x hx b
  obtain ⟨k', hk', e'⟩ := hp'.arc y hy b'
  rw [← e, ← e']
  exact h.startsTogether_iff h' (fun i => hrim (i, false)) hk hk'

end FloerLinks.MovePlacement

end
