/-
The positive arcs of a coloured slab foam and their ends in the two planes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcSystems
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEnds

/-!
# Positive arcs between two levels

In a coloured slab foam that extends to a closed one the positive bindings of two
pigments form arcs and circles: at most one starts and at most one ends at a point, and inside the
slab one starts where another ends.  This passes to the two parts of a stack, and at their common
level the ends of the lower arcs are the starts of the upper ones.

* `GlFoam.Colouring.startsAt`, `GlFoam.Colouring.endsAt`: the ends of the arcs at a height.
* `GlFoam.Colouring.IsOpenArcs`: the local laws of the arcs.
* `GlFoam.SlabFoam.endsAt_lower_eq`: the ends at the level between two stacked foams.
-/

namespace GlFoam

open Triangulation

namespace Colouring

variable {N : ℕ} {F : Foam ((ℝ × ℝ) × ℝ)} (c : Colouring N F) (i j : Fin N)

/-- The points over which a positive binding starts at the height `z`. -/
def startsAt (z : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x : c.PositiveSides i j, head F.vertex x.1 = (p, z)}

/-- The points over which a positive binding ends at the height `z`. -/
def endsAt (z : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ x : c.PositiveSides i j, tail F.vertex x.1 = (p, z)}

/-- The positive bindings are arcs that go on inside the slab. -/
structure IsOpenArcs : Prop where
  start_injective : Function.Injective fun x : c.PositiveSides i j => head F.vertex x.1
  end_injective : Function.Injective fun x : c.PositiveSides i j => tail F.vertex x.1
  next : ∀ x : c.PositiveSides i j, (tail F.vertex x.1).2 ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ y : c.PositiveSides i j, head F.vertex y.1 = tail F.vertex x.1
  prev : ∀ x : c.PositiveSides i j, (head F.vertex x.1).2 ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ y : c.PositiveSides i j, tail F.vertex y.1 = head F.vertex x.1

/-- In a closed foam the positive bindings form circles. -/
theorem isArcSystem_of_isClosed (hF : F.IsClosed) :
    IsArcSystem (fun x : c.PositiveSides i j => head F.vertex x.1)
      fun x => tail F.vertex x.1 := by
  have hc := c.circlesLocal hF i j
  refine ⟨fun x y e => Subtype.ext (hc.head_inj _ _ x.2.1 y.2.1 e),
    fun x y e => Subtype.ext (hc.tail_inj _ _ x.2.1 y.2.1 e), fun x => ?_⟩
  obtain ⟨s, hs, he⟩ := hc.step _ x.2.1
  exact ⟨⟨s, hs, (hc.positive _ _ x.2.1 hs he).1 x.2.2⟩, he⟩

/-- In a closed foam the positive circles are counted by the circles of the positive bindings. -/
theorem positiveCircleCount_eq_arcCircleCount (hF : F.IsClosed) :
    c.positiveCircleCount i j = arcCircleCount
      (fun x : c.PositiveSides i j => head F.vertex x.1) fun x => tail F.vertex x.1 := by
  have hc := c.circlesLocal hF i j
  obtain ⟨σ, hσ, hcount⟩ := (c.isArcSystem_of_isClosed i j hF).exists_perm
  rw [c.positiveCircleCount_eq_card_cycles hc.head_inj hc.tail_inj σ hσ, hcount]

/-- In a closed foam the arcs go on. -/
theorem isOpenArcs_of_isClosed (hF : F.IsClosed) : c.IsOpenArcs i j :=
  have H := c.isArcSystem_of_isClosed i j hF
  ⟨H.start_injective, H.end_injective, fun x _ => H.exists_next x, fun x _ => H.exists_prev x⟩

end Colouring

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ}

/-- At a point of a plane no arc both starts and ends. -/
theorem disjoint_startsAt_endsAt (F : SlabFoam Γ₀ Γ₁) (c : Colouring N F.toFoam)
    (i j : Fin N) {z : ℝ} (hz : z = 0 ∨ z = 1) :
    Disjoint (c.startsAt i j z) (c.endsAt i j z) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hx⟩ ⟨y, hy⟩
  have := F.circleSide_eq_of_plane x.2.1 y.2.1 (v := (p, z)) hz
    (hx ▸ Sym2.mem_mk_right _ _) (hy ▸ Sym2.mem_mk_left _ _)
  rw [← this] at hy
  exact Foam.tail_ne_head x.1 (hy.trans hx.symm)

variable {F : SlabFoam Γ₀ Γ₁} {G : SlabFoam Γ₁ Γ₂} {c : Colouring N (F.stack G).toFoam}
  {i j : Fin N}

/-- The arcs of the lower part of a stack. -/
theorem isOpenArcs_lower (hc : c.IsOpenArcs i j) :
    (F.lowerColouring G c).IsOpenArcs i j := by
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  have htail : ∀ x, tail (F.stack G).vertex (e (Sum.inl x)).1 = lowerHalf (tail F.vertex x.1) :=
    fun x => by rw [he]; exact F.tail_lowerSide G x.1
  have hhead : ∀ x, head (F.stack G).vertex (e (Sum.inl x)).1 = lowerHalf (head F.vertex x.1) :=
    fun x => by rw [he]; exact F.head_lowerSide G x.1
  have hhigh : ∀ (u : Fin G.numTriangles × Fin 3) (v : (ℝ × ℝ) × ℝ),
      v.2 < 1 → upperHalf (tail G.vertex u) ≠ lowerHalf v ∧
        upperHalf (head G.vertex u) ≠ lowerHalf v := by
    intro u v hv
    have h1 := G.height_mem u.1 u.2
    have h2 := G.height_mem u.1 (u.2 + 1)
    constructor <;> intro e <;> have := congrArg Prod.snd e <;>
      simp only [upperHalf, lowerHalf, tail, head] at this <;>
      linarith [h1.1, h2.1]
  have hhalf : ∀ v : (ℝ × ℝ) × ℝ, v.2 ∈ Set.Ioo (0 : ℝ) 1 →
      (lowerHalf v).2 ∈ Set.Ioo (0 : ℝ) 1 := fun v hv => by
    simp only [lowerHalf, Set.mem_Ioo] at hv ⊢
    constructor <;> linarith [hv.1, hv.2]
  refine ⟨fun x y hxy => Sum.inl_injective (e.injective (hc.start_injective ?_)),
    fun x y hxy => Sum.inl_injective (e.injective (hc.end_injective ?_)),
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [hhead] at hxy ⊢
    rw [hxy]
  · simp only [htail] at hxy ⊢
    rw [hxy]
  · obtain ⟨y, hy⟩ := hc.next (e (Sum.inl x)) (by rw [htail]; exact hhalf _ hx)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [htail, he] at hy
    rcases y with y | y
    · exact ⟨y, lowerHalf_injective ((F.head_lowerSide G y.1).symm.trans hy)⟩
    · exact absurd ((F.head_upperSide G y.1).symm.trans hy) (hhigh y.1 _ hx.2).2
  · obtain ⟨y, hy⟩ := hc.prev (e (Sum.inl x)) (by rw [hhead]; exact hhalf _ hx)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hhead, he] at hy
    rcases y with y | y
    · exact ⟨y, lowerHalf_injective ((F.tail_lowerSide G y.1).symm.trans hy)⟩
    · exact absurd ((F.tail_upperSide G y.1).symm.trans hy) (hhigh y.1 _ hx.2).1

/-- The arcs of the upper part of a stack. -/
theorem isOpenArcs_upper (hc : c.IsOpenArcs i j) :
    (F.upperColouring G c).IsOpenArcs i j := by
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  have htail : ∀ x, tail (F.stack G).vertex (e (Sum.inr x)).1 = upperHalf (tail G.vertex x.1) :=
    fun x => by rw [he]; exact F.tail_upperSide G x.1
  have hhead : ∀ x, head (F.stack G).vertex (e (Sum.inr x)).1 = upperHalf (head G.vertex x.1) :=
    fun x => by rw [he]; exact F.head_upperSide G x.1
  have hlow : ∀ (u : Fin F.numTriangles × Fin 3) (v : (ℝ × ℝ) × ℝ),
      0 < v.2 → lowerHalf (tail F.vertex u) ≠ upperHalf v ∧
        lowerHalf (head F.vertex u) ≠ upperHalf v := by
    intro u v hv
    have h1 := F.height_mem u.1 u.2
    have h2 := F.height_mem u.1 (u.2 + 1)
    constructor <;> intro e <;> have := congrArg Prod.snd e <;>
      simp only [upperHalf, lowerHalf, tail, head] at this <;>
      linarith [h1.2, h2.2]
  have hhalf : ∀ v : (ℝ × ℝ) × ℝ, v.2 ∈ Set.Ioo (0 : ℝ) 1 →
      (upperHalf v).2 ∈ Set.Ioo (0 : ℝ) 1 := fun v hv => by
    simp only [upperHalf, Set.mem_Ioo] at hv ⊢
    constructor <;> linarith [hv.1, hv.2]
  refine ⟨fun x y hxy => Sum.inr_injective (e.injective (hc.start_injective ?_)),
    fun x y hxy => Sum.inr_injective (e.injective (hc.end_injective ?_)),
    fun x hx => ?_, fun x hx => ?_⟩
  · simp only [hhead] at hxy ⊢
    rw [hxy]
  · simp only [htail] at hxy ⊢
    rw [hxy]
  · obtain ⟨y, hy⟩ := hc.next (e (Sum.inr x)) (by rw [htail]; exact hhalf _ hx)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [htail, he] at hy
    rcases y with y | y
    · exact absurd ((F.head_lowerSide G y.1).symm.trans hy) (hlow y.1 _ hx.1).2
    · exact ⟨y, upperHalf_injective ((F.head_upperSide G y.1).symm.trans hy)⟩
  · obtain ⟨y, hy⟩ := hc.prev (e (Sum.inr x)) (by rw [hhead]; exact hhalf _ hx)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hhead, he] at hy
    rcases y with y | y
    · exact absurd ((F.tail_lowerSide G y.1).symm.trans hy) (hlow y.1 _ hx.1).1
    · exact ⟨y, upperHalf_injective ((F.tail_upperSide G y.1).symm.trans hy)⟩

/-- Where an arc of the lower foam ends at the middle level one of the upper foam starts. -/
theorem endsAt_lower_eq (hc : c.IsOpenArcs i j) :
    (F.lowerColouring G c).endsAt i j 1 = (F.upperColouring G c).startsAt i j 0 ∧
      (F.lowerColouring G c).startsAt i j 1 = (F.upperColouring G c).endsAt i j 0 := by
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  have mid₁ : ∀ p : ℝ × ℝ, lowerHalf (p, 1) = (p, 1 / 2) := fun p => by simp [lowerHalf]
  have mid₀ : ∀ p : ℝ × ℝ, upperHalf (p, 0) = (p, 1 / 2) := fun p => by simp [upperHalf]
  have hhalf : ∀ p : ℝ × ℝ, ((p, (1 / 2 : ℝ)) : (ℝ × ℝ) × ℝ).2 ∈ Set.Ioo (0 : ℝ) 1 := fun p => by
    constructor <;> norm_num
  have hF := disjoint_startsAt_endsAt F (F.lowerColouring G c) i j (z := 1) (Or.inr rfl)
  have hG := disjoint_startsAt_endsAt G (F.upperColouring G c) i j (z := 0) (Or.inl rfl)
  rw [Set.disjoint_left] at hF hG
  constructor <;> ext p <;> constructor
  · rintro ⟨x, hx⟩
    have ht : tail (F.stack G).vertex (e (Sum.inl x)).1 = (p, 1 / 2) := by
      rw [he, ← mid₁, ← hx]; exact F.tail_lowerSide G x.1
    obtain ⟨y, hy⟩ := hc.next (e (Sum.inl x)) (by rw [ht]; exact hhalf p)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [ht, he] at hy
    rcases y with y | y
    · refine absurd ⟨x, hx⟩ (hF ⟨y, lowerHalf_injective ?_⟩)
      rw [mid₁]; exact (F.head_lowerSide G y.1).symm.trans hy
    · exact ⟨y, upperHalf_injective (by rw [mid₀]; exact (F.head_upperSide G y.1).symm.trans hy)⟩
  · rintro ⟨x, hx⟩
    have ht : head (F.stack G).vertex (e (Sum.inr x)).1 = (p, 1 / 2) := by
      rw [he, ← mid₀, ← hx]; exact F.head_upperSide G x.1
    obtain ⟨y, hy⟩ := hc.prev (e (Sum.inr x)) (by rw [ht]; exact hhalf p)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [ht, he] at hy
    rcases y with y | y
    · exact ⟨y, lowerHalf_injective (by rw [mid₁]; exact (F.tail_lowerSide G y.1).symm.trans hy)⟩
    · refine absurd ⟨y, upperHalf_injective ?_⟩ (hG ⟨x, hx⟩)
      rw [mid₀]; exact (F.tail_upperSide G y.1).symm.trans hy
  · rintro ⟨x, hx⟩
    have ht : head (F.stack G).vertex (e (Sum.inl x)).1 = (p, 1 / 2) := by
      rw [he, ← mid₁, ← hx]; exact F.head_lowerSide G x.1
    obtain ⟨y, hy⟩ := hc.prev (e (Sum.inl x)) (by rw [ht]; exact hhalf p)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [ht, he] at hy
    rcases y with y | y
    · refine absurd ⟨y, lowerHalf_injective ?_⟩ (hF ⟨x, hx⟩)
      rw [mid₁]; exact (F.tail_lowerSide G y.1).symm.trans hy
    · exact ⟨y, upperHalf_injective (by rw [mid₀]; exact (F.tail_upperSide G y.1).symm.trans hy)⟩
  · rintro ⟨x, hx⟩
    have ht : tail (F.stack G).vertex (e (Sum.inr x)).1 = (p, 1 / 2) := by
      rw [he, ← mid₀, ← hx]; exact F.tail_upperSide G x.1
    obtain ⟨y, hy⟩ := hc.next (e (Sum.inr x)) (by rw [ht]; exact hhalf p)
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [ht, he] at hy
    rcases y with y | y
    · exact ⟨y, lowerHalf_injective (by rw [mid₁]; exact (F.head_lowerSide G y.1).symm.trans hy)⟩
    · refine absurd ⟨x, hx⟩ (hG ⟨y, upperHalf_injective ?_⟩)
      rw [mid₀]; exact (F.head_upperSide G y.1).symm.trans hy

/-- The outer ends of the arcs of a stack are those of its two parts. -/
theorem startsAt_endsAt_stack :
    c.startsAt i j 0 = (F.lowerColouring G c).startsAt i j 0 ∧
      c.endsAt i j 0 = (F.lowerColouring G c).endsAt i j 0 ∧
      c.startsAt i j 1 = (F.upperColouring G c).startsAt i j 1 ∧
      c.endsAt i j 1 = (F.upperColouring G c).endsAt i j 1 := by
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  have key : ∀ (pick : ∀ {T : ℕ}, (Fin T → Fin 3 → (ℝ × ℝ) × ℝ) → Fin T × Fin 3 → (ℝ × ℝ) × ℝ)
      (hl : ∀ u, pick (F.stack G).vertex (F.lowerSide G u) = lowerHalf (pick F.vertex u))
      (hu : ∀ u, pick (F.stack G).vertex (F.upperSide G u) = upperHalf (pick G.vertex u))
      (hF : ∀ u, (pick F.vertex u).2 ∈ Set.Icc (0 : ℝ) 1)
      (hG : ∀ u, (pick G.vertex u).2 ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ),
      ((∃ x : c.PositiveSides i j, pick (F.stack G).vertex x.1 = (p, 0)) ↔
        ∃ x : (F.lowerColouring G c).PositiveSides i j, pick F.vertex x.1 = (p, 0)) ∧
      ((∃ x : c.PositiveSides i j, pick (F.stack G).vertex x.1 = (p, 1)) ↔
        ∃ x : (F.upperColouring G c).PositiveSides i j, pick G.vertex x.1 = (p, 1)) := by
    intro pick hl hu hF hG p
    refine ⟨⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ⟨e (Sum.inl x), ?_⟩⟩,
      ⟨fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ⟨e (Sum.inr x), ?_⟩⟩⟩
    · obtain ⟨x, rfl⟩ := e.surjective x
      rcases x with x | x <;> rw [he] at hx
      · refine ⟨x, lowerHalf_injective ((hl x.1).symm.trans (hx.trans ?_))⟩
        simp [lowerHalf]
      · have := congrArg Prod.snd ((hu x.1).symm.trans hx)
        simp only [upperHalf] at this
        linarith [(hG x.1).1]
    · rw [he]; exact (hl x.1).trans (by rw [hx]; simp [lowerHalf])
    · obtain ⟨x, rfl⟩ := e.surjective x
      rcases x with x | x <;> rw [he] at hx
      · have := congrArg Prod.snd ((hl x.1).symm.trans hx)
        simp only [lowerHalf] at this
        linarith [(hF x.1).2]
      · refine ⟨x, upperHalf_injective ((hu x.1).symm.trans (hx.trans ?_))⟩
        simp [upperHalf]
    · rw [he]; exact (hu x.1).trans (by rw [hx]; simp [upperHalf])
  have hh := key (fun v s => head v s) (F.head_lowerSide G) (F.head_upperSide G)
    (fun u => F.height_mem u.1 _) fun u => G.height_mem u.1 _
  have ht := key (fun v s => tail v s) (F.tail_lowerSide G) (F.tail_upperSide G)
    (fun u => F.height_mem u.1 _) fun u => G.height_mem u.1 _
  exact ⟨Set.ext fun p => (hh p).1, Set.ext fun p => (ht p).1, Set.ext fun p => (hh p).2,
    Set.ext fun p => (ht p).2⟩

end SlabFoam

end GlFoam
