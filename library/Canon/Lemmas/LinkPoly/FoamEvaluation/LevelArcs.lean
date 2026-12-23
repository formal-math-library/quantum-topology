/-
The arcs of a chain of steps, on levels numbered by natural numbers.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepCircles
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairs

/-!
# Arcs on levels

In a chain of steps, stacked with the later ones on top, the webs lie at the even levels
`0, 2, …, 2L` and the middle planes of the steps at the odd ones.  The arcs of the chain are those
on the levels, moved to their heights by an injective map, so joining can be studied there.

* `GlFoam.SlabFoam.LevelArc`: the arcs on the levels.
* `GlFoam.SlabFoam.levelHeight`: the heights of the levels.
* `GlFoam.SlabFoam.stackArc_levelArc`: one more step below a chain.
* `GlFoam.SlabFoam.IsContraction`: the points of the chain are contracted to finitely many.
* `GlFoam.SlabFoam.isArcPairing_of_contraction`: comparing two chains on the contracted points.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {π : Type*}

/-- The arcs of a chain of `L` steps: upright over the points parted in the web `A l` at the level
`2 * l`, and along the pairs parted in the middle plane `B l` at the level `2 * l + 1`. -/
inductive LevelArc (A : ℕ → π → Prop) (B : ℕ → π → π → Prop) (L : ℕ) : π × ℕ → π × ℕ → Prop
  | lower (l p) : l < L → A l p → LevelArc A B L (p, 2 * l) (p, 2 * l + 1)
  | upper (l p) : l < L → A (l + 1) p → LevelArc A B L (p, 2 * l + 1) (p, 2 * l + 2)
  | side (l p q) : l < L → B l p q → LevelArc A B L (p, 2 * l + 1) (q, 2 * l + 1)

/-- The heights of the levels of a chain of `L + 1` steps. -/
noncomputable def levelHeight : ℕ → ℕ → ℝ
  | 0, k => k / 2
  | L + 1, k => if k ≤ 2 then k / 4 else (levelHeight L (k - 2) + 1) / 2

/-- The bottom and the top level are the planes, the others lie between. -/
theorem levelHeight_mem (L : ℕ) : levelHeight L 0 = 0 ∧ levelHeight L (2 * (L + 1)) = 1 ∧
    ∀ k, 0 < k → k < 2 * (L + 1) → levelHeight L k ∈ Set.Ioo (0 : ℝ) 1 := by
  induction L with
  | zero =>
    refine ⟨by simp [levelHeight], by norm_num [levelHeight], fun k h0 hk => ?_⟩
    obtain rfl : k = 1 := by omega
    norm_num [levelHeight]
  | succ L ih =>
    obtain ⟨h0, h1, hmid⟩ := ih
    refine ⟨by simp [levelHeight], ?_, fun k hk0 hk => ?_⟩
    · rw [levelHeight, if_neg (by omega), show 2 * (L + 1 + 1) - 2 = 2 * (L + 1) by omega, h1]
      norm_num
    · rw [levelHeight]
      split_ifs with h2
      · have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl <;> norm_num
      · obtain ⟨a, b⟩ := hmid (k - 2) (by omega) (by omega)
        constructor <;> linarith

/-- The heights increase with the levels. -/
theorem levelHeight_strictMonoOn (L : ℕ) :
    StrictMonoOn (levelHeight L) (Set.Iic (2 * (L + 1))) := by
  induction L with
  | zero =>
    intro a _ b _ h
    simp only [levelHeight]
    have : (a : ℝ) < b := by exact_mod_cast h
    exact div_lt_div_of_pos_right this zero_lt_two
  | succ L ih =>
    intro a ha b hb h
    simp only [Set.mem_Iic] at ha hb
    simp only [levelHeight]
    have hab : (a : ℝ) < b := by exact_mod_cast h
    split_ifs with h1 h2 h3
    · exact div_lt_div_of_pos_right hab zero_lt_four
    · have h4 : 0 < levelHeight L (b - 2) := by
        rcases (show b - 2 < 2 * (L + 1) ∨ b - 2 = 2 * (L + 1) by omega) with e | e
        · exact ((levelHeight_mem L).2.2 _ (by omega) e).1
        · rw [e, (levelHeight_mem L).2.1]
          norm_num
      have : (a : ℝ) ≤ 2 := by exact_mod_cast h1
      linarith
    · omega
    · have := ih (a := a - 2) (b := b - 2) (by simp; omega) (by simp; omega) (by omega)
      linarith

/-- A level in space. -/
noncomputable def levelPoint (L : ℕ) (v : π × ℕ) : π × ℝ :=
  (v.1, levelHeight L v.2)

/-- The levels of a chain lie apart. -/
theorem levelPoint_injOn (L : ℕ) :
    Set.InjOn (levelPoint (π := π) L) {v | v.2 ≤ 2 * (L + 1)} := by
  rintro ⟨p, k⟩ hk ⟨q, k'⟩ hk' h
  simp only [levelPoint, Prod.mk.injEq] at h
  exact Prod.ext h.1 ((levelHeight_strictMonoOn L).injOn hk hk' h.2)

variable {A : ℕ → π → Prop} {B : ℕ → π → π → Prop} {L : ℕ}

/-- The arcs of a chain stay on its levels. -/
theorem LevelArc.level_le {a b : π × ℕ} (h : LevelArc A B L a b) :
    a.2 ≤ 2 * L ∧ b.2 ≤ 2 * L := by
  cases h <;> simp <;> omega

variable {A : ℕ → ℝ × ℝ → Prop} {B : ℕ → ℝ × ℝ → ℝ × ℝ → Prop}

/-- A single step is a chain. -/
theorem stepArc_levelArc : StepArc (A 0) (A 1) (B 0) =
    Relation.Map (LevelArc A B 1) (levelPoint 0) (levelPoint 0) := by
  funext a b
  refine propext ⟨fun h => ?_, ?_⟩
  · cases h with
    | lower p h => exact ⟨_, _, .lower 0 p one_pos h, by simp [levelPoint, levelHeight],
        by simp [levelPoint, levelHeight]⟩
    | upper p h => exact ⟨_, _, .upper 0 p one_pos h, by simp [levelPoint, levelHeight],
        by simp [levelPoint, levelHeight]⟩
    | side p q h => exact ⟨_, _, .side 0 p q one_pos h, by simp [levelPoint, levelHeight],
        by simp [levelPoint, levelHeight]⟩
  · rintro ⟨_, _, h, rfl, rfl⟩
    cases h with
    | lower l p hl h =>
      obtain rfl : l = 0 := by omega
      simpa [levelPoint, levelHeight] using StepArc.lower (A' := A 1) (B := B 0) p h
    | upper l p hl h =>
      obtain rfl : l = 0 := by omega
      simpa [levelPoint, levelHeight] using StepArc.upper (A := A 0) (B := B 0) p h
    | side l p q hl h =>
      obtain rfl : l = 0 := by omega
      simpa [levelPoint, levelHeight] using StepArc.side (A := A 0) (A' := A 1) p q h

/-- **One more step below a chain.** -/
theorem stackArc_levelArc (L : ℕ) : StackArc (StepArc (A 0) (A 1) (B 0))
      (Relation.Map (LevelArc (fun l => A (l + 1)) (fun l => B (l + 1)) (L + 1)) (levelPoint L)
        (levelPoint L)) =
    Relation.Map (LevelArc A B (L + 2)) (levelPoint (L + 1)) (levelPoint (L + 1)) := by
  have hlow : ∀ (p : ℝ × ℝ) (k : ℕ), k ≤ 2 →
      lowerHalf (levelPoint 0 (p, k)) = levelPoint (L + 1) (p, k) := fun p k hk => by
    refine Prod.ext rfl ?_
    show (k / 2 : ℝ) / 2 = levelHeight (L + 1) k
    rw [levelHeight, if_pos hk]
    ring
  have hupp : ∀ (p : ℝ × ℝ) (k : ℕ),
      upperHalf (levelPoint L (p, k)) = levelPoint (L + 1) (p, k + 2) := fun p k => by
    refine Prod.ext rfl ?_
    show (levelHeight L k + 1) / 2 = levelHeight (L + 1) (k + 2)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [levelHeight, (levelHeight_mem L).1]
      norm_num
    · rw [levelHeight, if_neg (by omega), Nat.add_sub_cancel]
  rw [stepArc_levelArc]
  funext a b
  refine propext ⟨?_, ?_⟩
  · rintro (⟨_, _, ⟨v, w, h, rfl, rfl⟩, rfl, rfl⟩ | ⟨_, _, ⟨v, w, h, rfl, rfl⟩, rfl, rfl⟩)
    · have hle := h.level_le
      rw [hlow _ _ hle.1, hlow _ _ hle.2]
      cases h with
      | lower l p hl h => exact ⟨_, _, .lower l p (by omega) h, rfl, rfl⟩
      | upper l p hl h => exact ⟨_, _, .upper l p (by omega) h, rfl, rfl⟩
      | side l p q hl h => exact ⟨_, _, .side l p q (by omega) h, rfl, rfl⟩
    · cases h with
      | lower l p hl h =>
        exact ⟨_, _, .lower (l + 1) p (by omega) h, (hupp p (2 * l)).symm,
          (hupp p (2 * l + 1)).symm⟩
      | upper l p hl h =>
        exact ⟨_, _, .upper (l + 1) p (by omega) h, (hupp p (2 * l + 1)).symm,
          (hupp p (2 * l + 2)).symm⟩
      | side l p q hl h =>
        exact ⟨_, _, .side (l + 1) p q (by omega) h, (hupp p (2 * l + 1)).symm,
          (hupp q (2 * l + 1)).symm⟩
  · rintro ⟨v, w, h, rfl, rfl⟩
    cases h with
    | lower l p hl h =>
      cases l with
      | zero => exact Or.inl ⟨_, _, ⟨_, _, .lower 0 p one_pos h, rfl, rfl⟩,
          hlow p 0 (by omega), hlow p 1 (by omega)⟩
      | succ l => exact Or.inr ⟨_, _, ⟨_, _, .lower l p (by omega) h, rfl, rfl⟩,
          hupp p (2 * l), hupp p (2 * l + 1)⟩
    | upper l p hl h =>
      cases l with
      | zero => exact Or.inl ⟨_, _, ⟨_, _, .upper 0 p one_pos h, rfl, rfl⟩,
          hlow p 1 (by omega), hlow p 2 le_rfl⟩
      | succ l => exact Or.inr ⟨_, _, ⟨_, _, .upper l p (by omega) h, rfl, rfl⟩,
          hupp p (2 * l + 1), hupp p (2 * l + 2)⟩
    | side l p q hl h =>
      cases l with
      | zero => exact Or.inl ⟨_, _, ⟨_, _, .side 0 p q one_pos h, rfl, rfl⟩,
          hlow p 1 (by omega), hlow q 1 (by omega)⟩
      | succ l => exact Or.inr ⟨_, _, ⟨_, _, .side l p q (by omega) h, rfl, rfl⟩,
          hupp p (2 * l + 1), hupp q (2 * l + 1)⟩

/-- A level of a chain of `L + 1` steps is outside the open slab only at the two ends. -/
theorem isOutside_levelPoint {p : ℝ × ℝ} {k : ℕ} (hk : k ≤ 2 * (L + 1))
    (h : IsOutside (levelPoint L (p, k))) : k = 0 ∨ k = 2 * (L + 1) := by
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨a, b⟩ := (levelHeight_mem L).2.2 k (Nat.pos_of_ne_zero hne.1) (by omega)
  rcases h with h | h <;> simp only [levelPoint] at h <;> linarith

/-- At an end of a chain one arc ends over a point. -/
theorem levelArc_unique {a b a' b' v : (ℝ × ℝ) × ℝ}
    (h : Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L) a b)
    (h' : Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L) a' b')
    (hv : IsOutside v) (hm : v = a ∨ v = b) (hm' : v = a' ∨ v = b') : a = a' ∧ b = b' := by
  obtain ⟨x, y, hxy, rfl, rfl⟩ := h
  obtain ⟨x', y', hxy', rfl, rfl⟩ := h'
  have key : ∀ {x y : (ℝ × ℝ) × ℕ} (v : (ℝ × ℝ) × ℝ), LevelArc A B (L + 1) x y → IsOutside v →
      (v = levelPoint L x ∨ v = levelPoint L y) →
      ∃ p, (v = levelPoint L (p, 0) ∧ x = (p, 0) ∧ y = (p, 1)) ∨
        (v = levelPoint L (p, 2 * (L + 1)) ∧ x = (p, 2 * L + 1) ∧ y = (p, 2 * (L + 1))) := by
    intro x y v h hv hm
    cases h with
    | lower l p hl h =>
      rcases hm with rfl | rfl
      · rcases isOutside_levelPoint (by omega) hv with e | e
        · obtain rfl : l = 0 := by omega
          exact ⟨p, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · omega
      · rcases isOutside_levelPoint (by omega) hv with e | e <;> omega
    | upper l p hl h =>
      rcases hm with rfl | rfl
      · rcases isOutside_levelPoint (by omega) hv with e | e <;> omega
      · rcases isOutside_levelPoint (by omega) hv with e | e
        · omega
        · obtain rfl : l = L := by omega
          exact ⟨p, Or.inr ⟨rfl, rfl, rfl⟩⟩
    | side l p q hl h =>
      rcases hm with rfl | rfl <;> rcases isOutside_levelPoint (by omega) hv with e | e <;> omega
  obtain ⟨p, hp⟩ := key v hxy hv hm
  obtain ⟨q, hq⟩ := key v hxy' hv hm'
  have hz := levelHeight_mem L
  rcases hp with ⟨hp, rfl, rfl⟩ | ⟨hp, rfl, rfl⟩ <;>
    rcases hq with ⟨hq, rfl, rfl⟩ | ⟨hq, rfl, rfl⟩ <;> rw [hp] at hq
  · obtain rfl : p = q := congrArg Prod.fst hq
    exact ⟨rfl, rfl⟩
  · have := congrArg Prod.snd hq
    simp [levelPoint, hz.1, hz.2.1] at this
  · have := congrArg Prod.snd hq
    simp [levelPoint, hz.1, hz.2.1] at this
  · obtain rfl : p = q := congrArg Prod.fst hq
    exact ⟨rfl, rfl⟩

section Contraction

variable {ι : Type*}

/-- The chain with the parted points `A` and pairs `B` is contracted to the points `node`: off them
what is parted does not change, a point `p` with `retr p` given is joined to that node along its
level, and there the parted pairs join the nodes as `B'` does. -/
structure IsContraction (A : ℕ → ℝ × ℝ → Prop) (B : ℕ → ℝ × ℝ → ℝ × ℝ → Prop) (L : ℕ)
    (node : ι → ℝ × ℝ) (retr : ℝ × ℝ → Option ι) (A' : ℕ → ι → Prop)
    (B' : ℕ → ι → ι → Prop) : Prop where
  /-- A node goes to itself. -/
  retr_node : ∀ v, retr (node v) = some v
  /-- Off the contracted points what is parted does not change. -/
  constant : ∀ p l, retr p = none → l ≤ L → (A l p ↔ A 0 p)
  /-- Contracted points other than nodes are not parted in the webs. -/
  interior : ∀ p v l, retr p = some v → p ≠ node v → l ≤ L → ¬ A l p
  /-- What is parted at the nodes. -/
  node_iff : ∀ v l, l ≤ L → (A l (node v) ↔ A' l v)
  /-- The ends of parted pairs are joined to their nodes. -/
  reach : ∀ l p q, l < L → B l p q → ∃ v w, retr p = some v ∧ retr q = some w ∧
    Relation.EqvGen (B l) p (node v) ∧ Relation.EqvGen (B' l) v w ∧ ∃ u, B' l v u ∨ B' l u v
  /-- Joined nodes are joined by parted pairs. -/
  join : ∀ l v w, l < L → B' l v w → Relation.EqvGen (B l) (node v) (node w)

/-- Where the classes of the arcs of a chain are told. -/
def contractPoint (retr : ℝ × ℝ → Option ι) (a : (ℝ × ℝ) × ℕ) : ι × ℕ ⊕ ℝ × ℝ :=
  (retr a.1).elim (Sum.inr a.1) fun v => Sum.inl (v, a.2)

variable {node : ι → ℝ × ℝ} {retr : ℝ × ℝ → Option ι} {A' : ℕ → ι → Prop}
  {B' : ℕ → ι → ι → Prop} {L : ℕ}

/-- Joined points of a level are joined in the chain. -/
theorem eqvGen_level {α : Type*} {A : ℕ → α → Prop} {B : ℕ → α → α → Prop} {l : ℕ} (hl : l < L)
    {p q : α} (h : Relation.EqvGen (B l) p q) :
    Relation.EqvGen (LevelArc A B L) (p, 2 * l + 1) (q, 2 * l + 1) := by
  induction h with
  | rel p q h => exact .rel _ _ (.side l p q hl h)
  | refl p => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Joined contracted points are joined. -/
theorem IsContraction.forward (hc : IsContraction A B L node retr A' B') {v w : ι × ℕ}
    (h : Relation.EqvGen (LevelArc A' B' L) v w) :
    Relation.EqvGen (LevelArc A B L) (node v.1, v.2) (node w.1, w.2) := by
  induction h with
  | rel a b h =>
    cases h with
    | lower l v hl h => exact .rel _ _ (.lower l _ hl ((hc.node_iff v l hl.le).2 h))
    | upper l v hl h => exact .rel _ _ (.upper l _ hl ((hc.node_iff v (l + 1) hl).2 h))
    | side l v w hl h => exact eqvGen_level hl (hc.join l v w hl h)
  | refl a => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- An upright arc over a contracted point is over a node, any other is over a constant point. -/
theorem IsContraction.upright (hc : IsContraction A B L node retr A' B') {p : ℝ × ℝ} {l : ℕ}
    (hl : l ≤ L) (h : A l p) :
    (∃ v, p = node v ∧ A' l v) ∨ (retr p = none ∧ A 0 p) := by
  cases e : retr p with
  | none => exact Or.inr ⟨rfl, (hc.constant p l e hl).1 h⟩
  | some v =>
    by_cases hp : p = node v
    · exact Or.inl ⟨v, hp, (hc.node_iff v l hl).1 (hp ▸ h)⟩
    · exact absurd h (hc.interior p v l e hp hl)

/-- Joined points of a chain are joined after contraction. -/
theorem IsContraction.backward (hc : IsContraction A B L node retr A' B') {a b : (ℝ × ℝ) × ℕ}
    (h : Relation.EqvGen (LevelArc A B L) a b) :
    Relation.EqvGen (Sum.LiftRel (LevelArc A' B' L) fun p q => p = q)
      (contractPoint retr a) (contractPoint retr b) := by
  induction h with
  | rel a b h =>
    cases h with
    | lower l p hl h =>
      rcases hc.upright hl.le h with ⟨v, rfl, hv⟩ | ⟨e, -⟩
      · simp only [contractPoint, hc.retr_node, Option.elim]
        exact .rel _ _ (.inl (.lower l v hl hv))
      · simp only [contractPoint, e, Option.elim]
        exact .refl _
    | upper l p hl h =>
      rcases hc.upright (l := l + 1) hl h with ⟨v, rfl, hv⟩ | ⟨e, -⟩
      · simp only [contractPoint, hc.retr_node, Option.elim]
        exact .rel _ _ (.inl (.upper l v hl hv))
      · simp only [contractPoint, e, Option.elim]
        exact .refl _
    | side l p q hl h =>
      obtain ⟨v, w, hv, hw, -, hvw, -⟩ := hc.reach l p q hl h
      simp only [contractPoint, hv, hw, Option.elim]
      have key := eqvGen_level (A := A') hl hvw
      clear hv hw h hvw
      generalize (v, 2 * l + 1) = x at key ⊢
      generalize (w, 2 * l + 1) = y at key ⊢
      induction key with
      | rel a b h => exact .rel _ _ (.inl h)
      | refl a => exact .refl _
      | symm _ _ _ ih => exact ih.symm _ _
      | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  | refl a => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The classes after contraction. -/
theorem eqvGen_liftRel {R : ι × ℕ → ι × ℕ → Prop} {x y : ι × ℕ ⊕ ℝ × ℝ}
    (h : Relation.EqvGen (Sum.LiftRel R fun p q => p = q) x y) :
    (∃ v w, x = Sum.inl v ∧ y = Sum.inl w ∧ Relation.EqvGen R v w) ∨
      ∃ p, x = Sum.inr p ∧ y = Sum.inr p := by
  induction h with
  | rel x y h =>
    cases h with
    | inl h => exact Or.inl ⟨_, _, rfl, rfl, .rel _ _ h⟩
    | inr h => exact Or.inr ⟨_, rfl, congrArg Sum.inr h.symm⟩
  | refl x =>
    cases x with
    | inl v => exact Or.inl ⟨v, v, rfl, rfl, .refl v⟩
    | inr p => exact Or.inr ⟨p, rfl, rfl⟩
  | symm x y _ ih =>
    rcases ih with ⟨v, w, rfl, rfl, h⟩ | ⟨p, rfl, rfl⟩
    exacts [Or.inl ⟨w, v, rfl, rfl, h.symm _ _⟩, Or.inr ⟨p, rfl, rfl⟩]
  | trans x y z _ _ ih ih' =>
    rcases ih with ⟨v, w, rfl, rfl, h⟩ | ⟨p, rfl, rfl⟩
    · rcases ih' with ⟨w', u, e, rfl, h'⟩ | ⟨p, e, -⟩
      · obtain rfl := Sum.inl_injective e
        exact Or.inl ⟨v, u, rfl, rfl, h.trans _ _ _ h'⟩
      · exact absurd e Sum.inl_ne_inr
    · rcases ih' with ⟨w', u, e, -, -⟩ | ⟨q, e, rfl⟩
      · exact absurd e Sum.inr_ne_inl
      · exact Or.inr ⟨p, rfl, congrArg _ (Sum.inr_injective e).symm⟩

/-- Over a constant parted point the levels are joined. -/
theorem IsContraction.eqvGen_vertical (hc : IsContraction A B L node retr A' B') {p : ℝ × ℝ}
    (e : retr p = none) (h : A 0 p) :
    ∀ k ≤ 2 * L, Relation.EqvGen (LevelArc A B L) (p, 0) (p, k) := by
  intro k
  induction k with
  | zero => exact fun _ => .refl _
  | succ k ih =>
    intro hk
    refine (ih (by omega)).trans _ _ _ ?_
    obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
    · exact .rel _ _ (.lower l p (by omega) ((hc.constant p l e (by omega)).2 h))
    · exact .rel _ _ (.upper l p (by omega) ((hc.constant p (l + 1) e (by omega)).2 h))

/-- Joined points of an image are images of joined points. -/
theorem eqvGen_map {α β : Type*} {R : α → α → Prop} {f : α → β} {s : Set α}
    (hs : ∀ a b, R a b → a ∈ s ∧ b ∈ s) (hf : Set.InjOn f s) {x y : β}
    (h : Relation.EqvGen (Relation.Map R f f) x y) :
    x = y ∨ ∃ a ∈ s, ∃ b ∈ s, x = f a ∧ y = f b ∧ Relation.EqvGen R a b := by
  induction h with
  | rel x y h =>
    obtain ⟨a, b, hab, rfl, rfl⟩ := h
    exact Or.inr ⟨a, (hs a b hab).1, b, (hs a b hab).2, rfl, rfl, .rel _ _ hab⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨a, ha, b, hb, rfl, rfl, h⟩
    exacts [Or.inl rfl, Or.inr ⟨b, hb, a, ha, rfl, rfl, h.symm _ _⟩]
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | ⟨a, ha, b, hb, rfl, rfl, h⟩
    · exact ih'
    · rcases ih' with rfl | ⟨b', hb', c, hc, e, rfl, h'⟩
      · exact Or.inr ⟨a, ha, b, hb, rfl, rfl, h⟩
      · obtain rfl := hf hb hb' e
        exact Or.inr ⟨a, ha, c, hc, rfl, rfl, h.trans _ _ _ h'⟩

/-- The image of joined points is joined. -/
theorem eqvGen_image {α β : Type*} {R : α → α → Prop} (f : α → β) {a b : α}
    (h : Relation.EqvGen R a b) : Relation.EqvGen (Relation.Map R f f) (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ ⟨a, b, h, rfl, rfl⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Joined points are equal or each is the end of an arc. -/
theorem eqvGen_touches {α : Type*} {R : α → α → Prop} {x y : α} (h : Relation.EqvGen R x y) :
    x = y ∨ ((∃ z, R x z ∨ R z x) ∧ ∃ z, R y z ∨ R z y) := by
  induction h with
  | rel x y h => exact Or.inr ⟨⟨y, Or.inl h⟩, x, Or.inr h⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih => exact ih.imp Eq.symm And.symm
  | trans x y z _ _ ih ih' =>
    rcases ih with rfl | ⟨a, a'⟩
    · exact ih'
    · rcases ih' with rfl | ⟨-, b⟩
      exacts [Or.inr ⟨a, a'⟩, Or.inr ⟨a, b⟩]

/-- At an end of a chain an arc leaves over a parted point. -/
theorem IsContraction.parted_end {a b : (ℝ × ℝ) × ℕ} {p : ℝ × ℝ} {k : ℕ}
    (h : LevelArc A B L a b) (hk : k = 0 ∨ k = 2 * L) (hm : (p, k) = a ∨ (p, k) = b) :
    A (k / 2) p := by
  cases h with
  | lower l q hl h =>
    rcases hm with e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · simpa using h
    · omega
  | upper l q hl h =>
    rcases hm with e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
    · omega
    · convert h using 1
      omega
  | side l q q' hl h =>
    rcases hm with e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e <;> omega

/-- A level at an end of the model. -/
def endLevel (L : ℕ) (upper : Bool) : ℕ :=
  if upper then 2 * (L + 1) else 0

/-- The paths of the contracted chain lead out. -/
def LeadsOut (A' : ℕ → ι → Prop) (B' : ℕ → ι → ι → Prop) (L : ℕ) : Prop :=
  ∀ a b, LevelArc A' B' (L + 1) a b →
    ∃ v upper, Relation.EqvGen (LevelArc A' B' (L + 1)) a (v, endLevel L upper)

variable {A₁ : ℕ → ℝ × ℝ → Prop} {B₁ : ℕ → ℝ × ℝ → ℝ × ℝ → Prop} {retr₁ : ℝ × ℝ → Option ι}
  {A₁' : ℕ → ι → Prop} {B₁' : ℕ → ι → ι → Prop} {L₁ : ℕ}

/-- Points of the planes that a chain joins are joined in the other one. -/
theorem eqvGen_of_contraction (hc : IsContraction A B (L + 1) node retr A' B')
    (hc₁ : IsContraction A₁ B₁ (L₁ + 1) node retr₁ A₁' B₁') (h₀ : A 0 = A₁ 0)
    (hsame : ∀ v w s t, Relation.EqvGen (LevelArc A' B' (L + 1)) (v, endLevel L s)
      (w, endLevel L t) →
        Relation.EqvGen (LevelArc A₁' B₁' (L₁ + 1)) (v, endLevel L₁ s) (w, endLevel L₁ t))
    {x y : (ℝ × ℝ) × ℝ} (hx : IsOutside x) (hy : IsOutside y)
    (h : Relation.EqvGen (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L)) x y) :
    Relation.EqvGen
      (Relation.Map (LevelArc A₁ B₁ (L₁ + 1)) (levelPoint L₁) (levelPoint L₁)) x y := by
  by_cases hxy : x = y
  · subst hxy
    exact .refl _
  rcases eqvGen_map (s := {v : (ℝ × ℝ) × ℕ | v.2 ≤ 2 * (L + 1)})
    (fun a b hab => hab.level_le) (levelPoint_injOn L) h with
    e | ⟨⟨p, k⟩, ha, ⟨q, k'⟩, hb, rfl, rfl, hab⟩
  · exact absurd e hxy
  have hk := isOutside_levelPoint ha hx
  have hk' := isOutside_levelPoint hb hy
  obtain ⟨s, rfl⟩ : ∃ s, k = endLevel L s :=
    hk.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  obtain ⟨t, rfl⟩ : ∃ t, k' = endLevel L t :=
    hk'.elim (fun e => ⟨false, e⟩) fun e => ⟨true, e⟩
  have hends : ∀ (r : ℝ × ℝ) (u : Bool),
      levelPoint L (r, endLevel L u) = levelPoint L₁ (r, endLevel L₁ u) := fun r u => by
    cases u <;> simp [levelPoint, endLevel, (levelHeight_mem L).1, (levelHeight_mem L₁).1,
      (levelHeight_mem L).2.1, (levelHeight_mem L₁).2.1]
  rw [hends, hends]
  refine eqvGen_image _ ?_
  have hne : (p, endLevel L s) ≠ (q, endLevel L t) := fun e => hxy (congrArg _ e)
  rcases eqvGen_touches hab with e | ⟨⟨z, hz⟩, z', hz'⟩
  · exact absurd e hne
  have hp : A (endLevel L s / 2) p := hz.elim
    (fun hz => IsContraction.parted_end hz hk (Or.inl rfl))
    fun hz => IsContraction.parted_end hz hk (Or.inr rfl)
  have hq : A (endLevel L t / 2) q := hz'.elim
    (fun hz => IsContraction.parted_end hz hk' (Or.inl rfl))
    fun hz => IsContraction.parted_end hz hk' (Or.inr rfl)
  have hlev : ∀ u, endLevel L u / 2 ≤ L + 1 := fun u => by cases u <;> simp [endLevel]
  have hm := hc.backward hab
  rcases hc.upright (hlev s) hp with ⟨v, rfl, -⟩ | ⟨e, hp₀⟩
  · rcases hc.upright (hlev t) hq with ⟨w, rfl, -⟩ | ⟨e', -⟩
    · simp only [contractPoint, hc.retr_node, Option.elim] at hm
      rcases eqvGen_liftRel hm with ⟨_, _, e₁, e₂, h'⟩ | ⟨_, e₁, -⟩
      · obtain rfl := Sum.inl_injective e₁
        obtain rfl := Sum.inl_injective e₂
        exact hc₁.forward (hsame v w s t h')
      · exact absurd e₁ Sum.inl_ne_inr
    · simp only [contractPoint, hc.retr_node, e', Option.elim] at hm
      rcases eqvGen_liftRel hm with ⟨_, _, -, e₂, -⟩ | ⟨_, e₁, -⟩
      exacts [absurd e₂ Sum.inr_ne_inl, absurd e₁ Sum.inl_ne_inr]
  · obtain rfl : q = p := by
      cases e' : retr q with
      | none =>
        simp only [contractPoint, e, e', Option.elim] at hm
        rcases eqvGen_liftRel hm with ⟨_, _, e₁, -⟩ | ⟨_, e₁, e₂⟩
        · exact absurd e₁ Sum.inr_ne_inl
        · exact (Sum.inr_injective e₂).trans (Sum.inr_injective e₁).symm
      | some w =>
        simp only [contractPoint, e, e', Option.elim] at hm
        rcases eqvGen_liftRel hm with ⟨_, _, e₁, -⟩ | ⟨_, -, e₂⟩
        exacts [absurd e₁ Sum.inr_ne_inl, absurd e₂ Sum.inl_ne_inr]
    have e₁ : retr₁ q = none := by
      cases e₁ : retr₁ q with
      | none => rfl
      | some w =>
        exfalso
        by_cases hw : q = node w
        · rw [hw, hc.retr_node] at e
          exact absurd e (Option.some_ne_none w)
        · exact hc₁.interior q w 0 e₁ hw (Nat.zero_le _) (h₀ ▸ hp₀)
    have hp₁ : A₁ 0 q := h₀ ▸ hp₀
    refine ((hc₁.eqvGen_vertical e₁ hp₁ _ ?_).symm _ _).trans _ _ _
      (hc₁.eqvGen_vertical e₁ hp₁ _ ?_)
    · cases s <;> simp [endLevel]
    · cases t <;> simp [endLevel]

/-- The paths of a chain lead out if those of the contracted one do. -/
theorem exists_outside_of_contraction (hc : IsContraction A B (L + 1) node retr A' B')
    (hexit : LeadsOut A' B' L) {x y : (ℝ × ℝ) × ℝ}
    (h : Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L) x y) :
    ∃ w, IsOutside w ∧ Relation.EqvGen
      (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L)) x w := by
  obtain ⟨a, b, hab, rfl, rfl⟩ := h
  have hout : ∀ (r : ℝ × ℝ) (u : Bool), IsOutside (levelPoint L (r, endLevel L u)) := fun r u => by
    cases u <;> simp [IsOutside, levelPoint, endLevel, (levelHeight_mem L).1,
      (levelHeight_mem L).2.1]
  suffices key : ∃ r u, Relation.EqvGen (LevelArc A B (L + 1)) a (r, endLevel L u) by
    obtain ⟨r, u, h⟩ := key
    exact ⟨_, hout r u, eqvGen_image _ h⟩
  have node_case : ∀ (v : ι) (k : ℕ) (b' : ι × ℕ), LevelArc A' B' (L + 1) (v, k) b' →
      Relation.EqvGen (LevelArc A B (L + 1)) a (node v, k) →
      ∃ r u, Relation.EqvGen (LevelArc A B (L + 1)) a (r, endLevel L u) := by
    intro v k b' harc ha
    obtain ⟨w, u, h⟩ := hexit _ _ harc
    exact ⟨node w, u, ha.trans _ _ _ (hc.forward h)⟩
  have vertical_case : ∀ (p : ℝ × ℝ) (k : ℕ), retr p = none → A 0 p → k ≤ 2 * (L + 1) →
      ∃ r u, Relation.EqvGen (LevelArc A B (L + 1)) (p, k) (r, endLevel L u) :=
    fun p k e hp hk => ⟨p, false, (hc.eqvGen_vertical e hp k hk).symm _ _⟩
  cases hab with
  | lower l p hl h =>
    rcases hc.upright hl.le h with ⟨v, rfl, hv⟩ | ⟨e, hp⟩
    · exact node_case v _ _ (.lower l v hl hv) (.refl _)
    · exact vertical_case p _ e hp (by omega)
  | upper l p hl h =>
    rcases hc.upright (l := l + 1) hl h with ⟨v, rfl, hv⟩ | ⟨e, hp⟩
    · exact node_case v _ _ (.upper l v hl hv) (.refl _)
    · exact vertical_case p _ e hp (by omega)
  | side l p q hl h =>
    obtain ⟨v, w, -, -, hpv, -, u, hu⟩ := hc.reach l p q hl h
    have ha : Relation.EqvGen (LevelArc A B (L + 1)) (p, 2 * l + 1) (node v, 2 * l + 1) :=
      eqvGen_level hl hpv
    rcases hu with hu | hu
    · exact node_case v _ _ (.side l v u hl hu) ha
    · exact node_case u _ _ (.side l u v hl hu)
        (ha.trans _ _ _ (hc.forward (.symm _ _ (.rel _ _ (.side l u v hl hu)))))

/-- **Comparing two chains on contracted points.** -/
theorem isArcPairing_of_contraction (hc : IsContraction A B (L + 1) node retr A' B')
    (hc₁ : IsContraction A₁ B₁ (L₁ + 1) node retr₁ A₁' B₁') (h₀ : A 0 = A₁ 0)
    (hexit : LeadsOut A' B' L) (hexit₁ : LeadsOut A₁' B₁' L₁)
    (hsame : ∀ v w s t,
      Relation.EqvGen (LevelArc A' B' (L + 1)) (v, endLevel L s) (w, endLevel L t) ↔
        Relation.EqvGen (LevelArc A₁' B₁' (L₁ + 1)) (v, endLevel L₁ s) (w, endLevel L₁ t)) :
    IsArcPairing (Relation.Map (LevelArc A B (L + 1)) (levelPoint L) (levelPoint L))
      (Relation.Map (LevelArc A₁ B₁ (L₁ + 1)) (levelPoint L₁) (levelPoint L₁)) where
  unique _ _ _ _ _ := levelArc_unique
  unique' _ _ _ _ _ := levelArc_unique
  exit _ _ := exists_outside_of_contraction hc hexit
  exit' _ _ := exists_outside_of_contraction hc₁ hexit₁
  same _ _ hv hw := ⟨eqvGen_of_contraction hc hc₁ h₀ (fun v w s t => (hsame v w s t).1) hv hw,
    eqvGen_of_contraction hc₁ hc h₀.symm (fun v w s t => (hsame v w s t).2) hv hw⟩

end Contraction

end SlabFoam

end GlFoam
