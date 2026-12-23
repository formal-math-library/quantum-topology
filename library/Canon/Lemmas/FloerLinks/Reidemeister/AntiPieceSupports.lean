/-
The points of the pieces that make the stack of the saddle and the plain cup at a standard
antiparallel bigon.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiPieceDiscs
import Canon.Lemmas.FloerLinks.Reidemeister.AntiPieces
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSaddle

/-!
# The points of the saddle and of the plain cup

In the disc the webs at the two ends of the saddle are the straight lines and the turning arcs,
above the cup the octagon is there too; the fans about the middle fill the region between the
strands and the octagon.

* `FloerLinks.StandardAntiBigon.RunsAlong`: a cycle runs along given sides.
* `FloerLinks.StandardAntiBigon.innerSupport_straight`,
  `FloerLinks.StandardAntiBigon.innerSupport_circle`,
  `FloerLinks.StandardAntiBigon.innerSupport_zero`: the webs in the disc.
* `FloerLinks.StandardAntiBigon.isSheetBeside_saddleCup`: the stack of the two pieces is a sheet
  and a cup.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc convex_disc InRound intPoint_mem_disc intPoint_mem_interior
  bump strandPath strandNext)

/-- Two pairs of ends are those of one side, either way round. -/
abbrev SameEnds (a b : (ℤ × ℤ) × (ℤ × ℤ)) : Prop := a = b ∨ a = b.swap

/-- Sides with the same ends are the same segment. -/
theorem segment_congr {a b : (ℤ × ℤ) × (ℤ × ℤ)} (h : SameEnds a b) :
    segment ℝ (intPoint a.1) (intPoint a.2) = segment ℝ (intPoint b.1) (intPoint b.2) := by
  rcases h with rfl | rfl
  exacts [rfl, segment_symm ℝ _ _]

/-- The sides of the octagon. -/
def octagonSides : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((6, 23), (18, 23)), ((18, 9), (6, 9)), ((24, 20), (24, 12)), ((0, 12), (0, 20)),
    ((18, 23), (24, 20)), ((24, 12), (18, 9)), ((0, 20), (6, 23)), ((6, 9), (0, 12))]

/-- The segments of the two turning arcs. -/
def turnSides : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((0, 0), (6, 3)), ((6, 3), (18, 3)), ((18, 3), (24, 0)), ((0, 32), (6, 29)),
    ((6, 29), (18, 29)), ((18, 29), (24, 32))]

/-- The sides of the twelve-gon between the straight strands. -/
def saddleSides : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((6, 29), (18, 29)), ((18, 3), (6, 3)), ((18, 23), (18, 29)), ((18, 3), (18, 9)),
    ((6, 23), (6, 29)), ((6, 3), (6, 9)), ((24, 20), (24, 12)), ((0, 12), (0, 20)),
    ((18, 23), (24, 20)), ((24, 12), (18, 9)), ((0, 20), (6, 23)), ((6, 9), (0, 12))]

/-- The cycle runs along the sides, each of them. -/
abbrev RunsAlong {n : ℕ} [NeZero n] (P : Fin n → ℤ × ℤ) (L : List ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  (∀ k, ∃ p ∈ L, SameEnds (P k, P (k + 1)) p) ∧ ∀ p ∈ L, ∃ k, SameEnds (P k, P (k + 1)) p

/-- **The fan of a cycle about the middle** is that over its sides. -/
theorem iUnion_fan_eq {n : ℕ} [NeZero n] {P : Fin n → ℤ × ℤ} {L : List ((ℤ × ℤ) × (ℤ × ℤ))}
    (h : RunsAlong P L) :
    ⋃ k, convexHull ℝ {intPoint (P k), intPoint (P (k + 1)), intPoint centre} =
      ⋃ p ∈ L, convexHull ℝ {intPoint p.1, intPoint p.2, intPoint centre} := by
  have same : ∀ {a b : (ℤ × ℤ) × (ℤ × ℤ)}, SameEnds a b →
      ({intPoint a.1, intPoint a.2, intPoint centre} : Set (ℝ × ℝ)) =
        {intPoint b.1, intPoint b.2, intPoint centre} := by
    rintro a b (rfl | rfl)
    exacts [rfl, Set.insert_comm _ _ _]
  refine subset_antisymm (Set.iUnion_subset fun k => ?_) (Set.iUnion₂_subset fun p hp => ?_)
  · obtain ⟨p, hp, e⟩ := h.1 k
    rw [same e]
    exact Set.subset_iUnion₂ (s := fun p (_ : p ∈ L) => convexHull ℝ
      ({intPoint p.1, intPoint p.2, intPoint centre} : Set (ℝ × ℝ))) p hp
  · obtain ⟨k, e⟩ := h.2 p hp
    rw [← same e]
    exact Set.subset_iUnion (fun k => convexHull ℝ
      ({intPoint (P k), intPoint (P (k + 1)), intPoint centre} : Set (ℝ × ℝ))) k

/-- The point is a combination, with weights at most one together, of the ends of one of the
sides, seen from the middle. -/
def InFan (L : List ((ℤ × ℤ) × (ℤ × ℤ))) (q : ℝ × ℝ) : Prop :=
  ∃ p ∈ L, ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
    q.1 - 12 = s * ((p.1.1 : ℝ) - 12) + t * ((p.2.1 : ℝ) - 12) ∧
    q.2 - 16 = s * ((p.1.2 : ℝ) - 16) + t * ((p.2.2 : ℝ) - 16)

/-- Such a point is in the fan. -/
theorem InFan.mem {L : List ((ℤ × ℤ) × (ℤ × ℤ))} {q : ℝ × ℝ} (h : InFan L q) :
    q ∈ ⋃ p ∈ L, convexHull ℝ {intPoint p.1, intPoint p.2, intPoint centre} := by
  obtain ⟨p, hp, s, t, hs, ht, hst, e₁, e₂⟩ := h
  refine Set.mem_iUnion₂.2 ⟨p, hp, ?_⟩
  have key := (convex_convexHull ℝ
    ({intPoint p.1, intPoint p.2, intPoint centre} : Set (ℝ × ℝ))).sum_mem
    (t := (Finset.univ : Finset (Fin 3))) (w := ![s, t, 1 - s - t])
    (z := ![intPoint p.1, intPoint p.2, intPoint centre]) ?_ ?_ ?_
  · convert key using 1
    refine Prod.ext ?_ ?_ <;> simp [Fin.sum_univ_three, intPoint, centre] <;> linarith
  · intro i _
    fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]
  · intro i _
    fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-- **A point of the octagon lies in its fan.** -/
theorem inFan_octagon {q : ℝ × ℝ} (hq : q ∈ octagonPlate) : InFan octagonSides q := by
  obtain ⟨a₁, a₂, a₃⟩ := mem_octagonPlate_iff.1 hq
  obtain ⟨x, ex⟩ : ∃ x, q.1 - 12 = x := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, q.2 - 16 = y := ⟨_, rfl⟩
  rw [ex] at a₁ a₃
  rw [ey] at a₂ a₃
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] at a₁ a₂ a₃
  · rcases le_total (7 * x) (6 * y) with h₁ | h₁
    · exact ⟨((6, 23), (18, 23)), by simp [octagonSides], (6 * y - 7 * x) / 84,
        (6 * y + 7 * x) / 84, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · rcases le_total x (3 * y) with h₂ | h₂
      · exact ⟨((18, 23), (24, 20)), by simp [octagonSides], (3 * y - x) / 15,
        (7 * x - 6 * y) / 60, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((24, 20), (24, 12)), by simp [octagonSides], (x + 3 * y) / 24,
        (x - 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * x) (6 * (-y)) with h₁ | h₁
    · exact ⟨((18, 9), (6, 9)), by simp [octagonSides], (-6 * y + 7 * x) / 84,
        (-6 * y - 7 * x) / 84, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · rcases le_total x (3 * (-y)) with h₂ | h₂
      · exact ⟨((24, 12), (18, 9)), by simp [octagonSides], (7 * x + 6 * y) / 60,
        (-3 * y - x) / 15, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((24, 20), (24, 12)), by simp [octagonSides], (x + 3 * y) / 24,
        (x - 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * (-x)) (6 * y) with h₁ | h₁
    · exact ⟨((6, 23), (18, 23)), by simp [octagonSides], (6 * y - 7 * x) / 84,
        (6 * y + 7 * x) / 84, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · rcases le_total (-x) (3 * y) with h₂ | h₂
      · exact ⟨((0, 20), (6, 23)), by simp [octagonSides], (-7 * x - 6 * y) / 60,
        (3 * y + x) / 15, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((0, 12), (0, 20)), by simp [octagonSides], (-x - 3 * y) / 24,
        (-x + 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * (-x)) (6 * (-y)) with h₁ | h₁
    · exact ⟨((18, 9), (6, 9)), by simp [octagonSides], (-6 * y + 7 * x) / 84,
        (-6 * y - 7 * x) / 84, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · rcases le_total (-x) (3 * (-y)) with h₂ | h₂
      · exact ⟨((6, 9), (0, 12)), by simp [octagonSides], (-3 * y + x) / 15,
        (-7 * x + 6 * y) / 60, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((0, 12), (0, 20)), by simp [octagonSides], (-x - 3 * y) / 24,
        (-x + 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩

/-- **A point between the strands lies in the fan of the twelve-gon.** -/
theorem inFan_saddle {q : ℝ × ℝ} (hq : q ∈ saddleRegion) : InFan saddleSides q := by
  have a : |q.1 - 12| ≤ 12 ∧ |q.2 - 16| ≤ 13 ∧
      (7 * |q.1 - 12| ≤ 6 * |q.2 - 16| → |q.1 - 12| ≤ 6) ∧
      (6 * |q.2 - 16| ≤ 7 * |q.1 - 12| → |q.1 - 12| + 2 * |q.2 - 16| ≤ 20) := by
    rcases hq with ⟨h₁, h₂⟩ | h
    · exact ⟨h₁.trans (by norm_num), h₂, fun _ => h₁, fun e => by linarith⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_octagonPlate_iff.1 h
      exact ⟨h₁, h₂.trans (by norm_num), fun e => by linarith, fun _ => h₃⟩
  obtain ⟨x, ex⟩ : ∃ x, q.1 - 12 = x := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, q.2 - 16 = y := ⟨_, rfl⟩
  rw [ex, ey] at a
  obtain ⟨a₁, a₂, a₃, a₄⟩ := a
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] at a₁ a₂ a₃ a₄
  · rcases le_total (7 * x) (6 * y) with h₁ | h₁
    · have := a₃ (by linarith)
      rcases le_total (13 * x) (6 * y) with h₂ | h₂
      · exact ⟨((6, 29), (18, 29)), by simp [saddleSides], (6 * y - 13 * x) / 156,
        (6 * y + 13 * x) / 156, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((18, 23), (18, 29)), by simp [saddleSides], (13 * x - 6 * y) / 36,
        (6 * y - 7 * x) / 36, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · have := a₄ (by linarith)
      rcases le_total x (3 * y) with h₂ | h₂
      · exact ⟨((18, 23), (24, 20)), by simp [saddleSides], (3 * y - x) / 15,
        (7 * x - 6 * y) / 60, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((24, 20), (24, 12)), by simp [saddleSides], (x + 3 * y) / 24,
        (x - 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * x) (6 * (-y)) with h₁ | h₁
    · have := a₃ (by linarith)
      rcases le_total (13 * x) (6 * (-y)) with h₂ | h₂
      · exact ⟨((18, 3), (6, 3)), by simp [saddleSides], (-6 * y + 13 * x) / 156,
        (-6 * y - 13 * x) / 156, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((18, 3), (18, 9)), by simp [saddleSides], (-7 * x - 6 * y) / 36,
        (6 * y + 13 * x) / 36, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · have := a₄ (by linarith)
      rcases le_total x (3 * (-y)) with h₂ | h₂
      · exact ⟨((24, 12), (18, 9)), by simp [saddleSides], (7 * x + 6 * y) / 60,
        (-3 * y - x) / 15, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((24, 20), (24, 12)), by simp [saddleSides], (x + 3 * y) / 24,
        (x - 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * (-x)) (6 * y) with h₁ | h₁
    · have := a₃ (by linarith)
      rcases le_total (13 * (-x)) (6 * y) with h₂ | h₂
      · exact ⟨((6, 29), (18, 29)), by simp [saddleSides], (6 * y - 13 * x) / 156,
        (6 * y + 13 * x) / 156, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((6, 23), (6, 29)), by simp [saddleSides], (-13 * x - 6 * y) / 36,
        (6 * y + 7 * x) / 36, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · have := a₄ (by linarith)
      rcases le_total (-x) (3 * y) with h₂ | h₂
      · exact ⟨((0, 20), (6, 23)), by simp [saddleSides], (-7 * x - 6 * y) / 60,
        (3 * y + x) / 15, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((0, 12), (0, 20)), by simp [saddleSides], (-x - 3 * y) / 24,
        (-x + 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
  · rcases le_total (7 * (-x)) (6 * (-y)) with h₁ | h₁
    · have := a₃ (by linarith)
      rcases le_total (13 * (-x)) (6 * (-y)) with h₂ | h₂
      · exact ⟨((18, 3), (6, 3)), by simp [saddleSides], (-6 * y + 13 * x) / 156,
        (-6 * y - 13 * x) / 156, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((6, 3), (6, 9)), by simp [saddleSides], (7 * x - 6 * y) / 36,
        (6 * y - 13 * x) / 36, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
    · have := a₄ (by linarith)
      rcases le_total (-x) (3 * (-y)) with h₂ | h₂
      · exact ⟨((6, 9), (0, 12)), by simp [saddleSides], (-3 * y + x) / 15,
        (-7 * x + 6 * y) / 60, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩
      · exact ⟨((0, 12), (0, 20)), by simp [saddleSides], (-x - 3 * y) / 24,
        (-x + 3 * y) / 24, by linarith, by linarith, by linarith,
        by rw [ex]; push_cast; ring, by rw [ey]; push_cast; ring⟩

/-- **The fan of the octagon fills it.** -/
theorem iUnion_octagonSides :
    ⋃ p ∈ octagonSides, convexHull ℝ {intPoint p.1, intPoint p.2, intPoint centre} =
      octagonPlate := by
  refine subset_antisymm (Set.iUnion₂_subset fun p hp => convexHull_min ?_ ?_)
    fun q hq => (inFan_octagon hq).mem
  · simp only [octagonSides, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff, mem_octagonPlate_iff] <;>
      norm_num [intPoint, centre]
  · intro a ha b hb u v hu hv huv
    rw [mem_octagonPlate_iff] at ha hb ⊢
    obtain rfl : v = 1 - u := by linarith
    have e₁ := abs_add_le (u * (a.1 - 12)) ((1 - u) * (b.1 - 12))
    have e₂ := abs_add_le (u * (a.2 - 16)) ((1 - u) * (b.2 - 16))
    simp only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at e₁ e₂
    rw [show (u • a + (1 - u) • b).1 - 12 = u * (a.1 - 12) + (1 - u) * (b.1 - 12) by simp; ring,
      show (u • a + (1 - u) • b).2 - 16 = u * (a.2 - 16) + (1 - u) * (b.2 - 16) by simp; ring]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The fan of the twelve-gon fills the region between the strands.** -/
theorem iUnion_saddleSides :
    ⋃ p ∈ saddleSides, convexHull ℝ {intPoint p.1, intPoint p.2, intPoint centre} =
      saddleRegion := by
  refine subset_antisymm (Set.iUnion₂_subset fun p hp => ?_) fun q hq => (inFan_saddle hq).mem
  simp only [saddleSides, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hbox : Convex ℝ {q : ℝ × ℝ | |q.1 - 12| ≤ 6 ∧ |q.2 - 16| ≤ 13} := by
    have e : {q : ℝ × ℝ | |q.1 - 12| ≤ 6 ∧ |q.2 - 16| ≤ 13} =
        Set.Icc (6 : ℝ) 18 ×ˢ Set.Icc (3 : ℝ) 29 := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
      constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [e]
    exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hoct : ∀ p ∈ octagonSides,
      convexHull ℝ {intPoint p.1, intPoint p.2, intPoint centre} ⊆ saddleRegion :=
    fun p hp => (Set.subset_iUnion₂ (s := fun p (_ : p ∈ octagonSides) => convexHull ℝ
      ({intPoint p.1, intPoint p.2, intPoint centre} : Set (ℝ × ℝ))) p hp).trans
      (iUnion_octagonSides.subset.trans Set.subset_union_right)
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (refine (convexHull_min ?_ hbox).trans Set.subset_union_left
       simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
       norm_num [intPoint, centre]
       done)
    | exact hoct _ (by simp [octagonSides])

/-- **The sides of the octagon are its rim.** -/
theorem iUnion_octagonRim :
    ⋃ p ∈ octagonSides, segment ℝ (intPoint p.1) (intPoint p.2) = octagonRim := by
  refine subset_antisymm (Set.iUnion₂_subset fun p hp q hq => ?_) fun q hq => ?_
  · have hle : octagonGauge (q - middle) ≤ 1 := iUnion_octagonSides.subset
      (Set.mem_iUnion₂.2 ⟨p, hp, segment_subset_convexHull (by simp) (by simp) hq⟩)
    refine le_antisymm hle ?_
    obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
    simp only [octagonGauge, middle, intPoint, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, le_max_iff,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 12), le_div_iff₀ (by norm_num : (0 : ℝ) < 7),
      le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
    simp only [octagonSides, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;> first
      | exact .inl (le_abs.2 (.inl (by linarith)))
      | exact .inl (le_abs.2 (.inr (by linarith)))
      | exact .inr (.inl (le_abs.2 (.inl (by linarith))))
      | exact .inr (.inl (le_abs.2 (.inr (by linarith))))
      | exact .inr (.inr (by
          linarith [le_abs_self (u * 18 + v * 24 - 12), le_abs_self (u * 24 + v * 18 - 12),
            neg_abs_le (u * 0 + v * 6 - 12), neg_abs_le (u * 6 + v * 0 - 12),
            le_abs_self (u * 23 + v * 20 - 16), neg_abs_le (u * 12 + v * 9 - 16),
            le_abs_self (u * 20 + v * 23 - 16), neg_abs_le (u * 9 + v * 12 - 16)]))
  · have hq' : octagonGauge (q - middle) = 1 := hq
    obtain ⟨p, hp, s, t, hs, ht, hst, e₁, e₂⟩ := inFan_octagon (q := q) hq'.le
    have hge : 1 ≤ s + t := by
      rw [← hq']
      simp only [octagonGauge, middle, intPoint, Prod.fst_sub, Prod.snd_sub, Int.cast_ofNat,
        e₁, e₂, max_le_iff, div_le_iff₀ (by norm_num : (0 : ℝ) < 12),
        div_le_iff₀ (by norm_num : (0 : ℝ) < 7), div_le_iff₀ (by norm_num : (0 : ℝ) < 20)]
      have key : ∀ (a b : ℝ), |s * a + t * b| ≤ s * |a| + t * |b| := fun a b => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      have k₁ := key ((p.1.1 : ℝ) - 12) ((p.2.1 : ℝ) - 12)
      have k₂ := key ((p.1.2 : ℝ) - 16) ((p.2.2 : ℝ) - 16)
      simp only [octagonSides, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at k₁ k₂ ⊢ <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    refine Set.mem_iUnion₂.2 ⟨p, hp, s, t, hs, ht, le_antisymm hst hge, ?_⟩
    have hsum : s + t = 1 := le_antisymm hst hge
    refine Prod.ext ?_ ?_ <;>
      simp only [intPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination 12 * hsum - e₁
    · linear_combination 16 * hsum - e₂

/-- A segment over a stretch on which a function is affine is its graph. -/
theorem segment_eq_graph {f : ℝ → ℝ} {P Q : ℤ × ℤ} {a b c d : ℝ} (hab : a ≤ b)
    (hP : intPoint P = (a, c + d * a)) (hQ : intPoint Q = (b, c + d * b))
    (hf : ∀ x ∈ Set.Icc a b, f x = c + d * x) :
    segment ℝ (intPoint P) (intPoint Q) = (fun x => (x, f x)) '' Set.Icc a b := by
  let A : ℝ →ᵃ[ℝ] ℝ × ℝ := AffineMap.lineMap ((0 : ℝ), c) ((1 : ℝ), c + d)
  have hA : ∀ x, A x = (x, c + d * x) := fun x => by
    simp [A, AffineMap.lineMap_apply_module', mul_comm, add_comm]
  rw [hP, hQ, ← hA a, ← hA b, ← image_segment ℝ A, segment_eq_Icc hab]
  exact Set.image_congr fun x hx => by rw [hA, hf x hx]

/-- The turning height on its three stretches. -/
theorem turnHeight_eq {x : ℝ} :
    (x ∈ Set.Icc (0 : ℝ) 6 → turnHeight x = 0 + 1 / 2 * x) ∧
      (x ∈ Set.Icc (6 : ℝ) 18 → turnHeight x = 3 + 0 * x) ∧
      (x ∈ Set.Icc (18 : ℝ) 24 → turnHeight x = 12 + -1 / 2 * x) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨h₁, h₂⟩ <;> unfold turnHeight
  · rw [min_eq_left (by linarith : x / 2 ≤ 12 - x / 2), min_eq_right (by linarith)]; ring
  · rw [min_eq_left (le_min (by linarith) (by linarith))]; ring
  · rw [min_eq_right (by linarith : 12 - x / 2 ≤ x / 2), min_eq_right (by linarith)]; ring

/-- **The turning arcs are their segments.** -/
theorem iUnion_turnSides :
    ⋃ p ∈ turnSides, segment ℝ (intPoint p.1) (intPoint p.2) = turnArcs := by
  have cut : ∀ f : ℝ → ℝ, (fun x => (x, f x)) '' Set.Icc (0 : ℝ) 24 =
      (fun x => (x, f x)) '' Set.Icc (0 : ℝ) 6 ∪ (fun x => (x, f x)) '' Set.Icc (6 : ℝ) 18 ∪
        (fun x => (x, f x)) '' Set.Icc (18 : ℝ) 24 := fun f => by
    rw [← Set.image_union, ← Set.image_union]
    norm_num [Set.Icc_union_Icc_eq_Icc]
  rw [turnArcs, cut turnHeight, cut fun x => 32 - turnHeight x]
  simp only [turnSides, List.mem_cons, List.not_mem_nil, or_false, Set.iUnion_iUnion_eq_or_left,
    Set.iUnion_iUnion_eq_left]
  rw [segment_eq_graph (P := (0, 0)) (Q := (6, 3)) (by norm_num : (0 : ℝ) ≤ 6)
    (by norm_num [intPoint]) (by norm_num [intPoint]) (fun x h => turnHeight_eq.1 h)]
  rw [segment_eq_graph (P := (6, 3)) (Q := (18, 3)) (by norm_num : (6 : ℝ) ≤ 18)
    (by norm_num [intPoint]) (by norm_num [intPoint]) (fun x h => turnHeight_eq.2.1 h)]
  rw [segment_eq_graph (P := (18, 3)) (Q := (24, 0)) (by norm_num : (18 : ℝ) ≤ 24)
    (by norm_num [intPoint]) (by norm_num [intPoint]) (fun x h => turnHeight_eq.2.2 h)]
  rw [segment_eq_graph (f := fun x => 32 - turnHeight x) (c := 32) (d := -(1 / 2))
    (P := (0, 32)) (Q := (6, 29)) (by norm_num : (0 : ℝ) ≤ 6) (by norm_num [intPoint])
    (by norm_num [intPoint]) (fun x h => by rw [turnHeight_eq.1 h]; ring)]
  rw [segment_eq_graph (f := fun x => 32 - turnHeight x) (c := 29) (d := 0)
    (P := (6, 29)) (Q := (18, 29)) (by norm_num : (6 : ℝ) ≤ 18) (by norm_num [intPoint])
    (by norm_num [intPoint]) (fun x h => by rw [turnHeight_eq.2.1 h]; ring)]
  rw [segment_eq_graph (f := fun x => 32 - turnHeight x) (c := 20) (d := 1 / 2)
    (P := (18, 29)) (Q := (24, 32)) (by norm_num : (18 : ℝ) ≤ 24) (by norm_num [intPoint])
    (by norm_num [intPoint]) (fun x h => by rw [turnHeight_eq.2.2 h]; ring)]
  simp only [Set.union_assoc]

/-- The pieces of the smoothed bigon are on the loop or on the turning arcs, and all these sides
are pieces. -/
theorem zero_table : ∀ l : Bool,
    (∀ x ∈ insidePieces l ![0, 0], pieceWeight ![0, 0] x = 1 ∧
      (((∃ j, pieceEnds l false x =
            ((loopPoints l false).get j, (loopPoints l false).get (j + 1))) ∧
          ∃ p ∈ octagonSides, SameEnds (pieceEnds l false x) p) ∨
        (¬∃ j, pieceEnds l false x =
            ((loopPoints l false).get j, (loopPoints l false).get (j + 1))) ∧
          ∃ p ∈ turnSides, SameEnds (pieceEnds l false x) p)) ∧
      (∀ p ∈ octagonSides, ∃ x ∈ insidePieces l ![0, 0], SameEnds (pieceEnds l false x) p) ∧
      ∀ p ∈ turnSides, ∃ x ∈ insidePieces l ![0, 0], SameEnds (pieceEnds l false x) p ∧
        ¬∃ j, pieceEnds l false x =
          ((loopPoints l false).get j, (loopPoints l false).get (j + 1)) := by
  decide +kernel

/-- Membership in the smoothed standard bigon inside. -/
theorem mem_innerSegments_zero {l : Bool} {s : (ℝ × ℝ) × (ℝ × ℝ) × ℕ} :
    s ∈ innerSegments disc ((standard l).web ![0, 0]) ↔ ∃ x ∈ insidePieces l ![0, 0],
      s = (intPoint (pieceEnds l false x).1, intPoint (pieceEnds l false x).2,
        pieceWeight ![0, 0] x) := by
  rw [innerSegments_bigon (standard l).inside' (standard l).fits (standard l).uncoloured _ _
    (val_choice_crossingAt (standard l).agree (standard l).inside (standard l).inside'
      (standard l).choices _), mem_innerSegments_resolution]
  simp only [piece_weight, (piece_ends l false _).1, (piece_ends l false _).2, intPoint_mem_disc,
    insidePieces, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- **The webs in the disc above the cup** are the arcs and the rim. -/
theorem innerSupport_zero (l : Bool) :
    innerSupport disc ((standard l).web ![0, 0]) = turnArcs ∪ octagonRim := by
  obtain ⟨hx, hoct, hturn⟩ := zero_table l
  rw [← iUnion_turnSides, ← iUnion_octagonRim]
  refine subset_antisymm (Set.iUnion₂_subset fun s hs => ?_) (Set.union_subset
    (Set.iUnion₂_subset fun p hp => ?_) (Set.iUnion₂_subset fun p hp => ?_))
  · obtain ⟨x, hm, rfl⟩ := mem_innerSegments_zero.1 hs
    rcases (hx x hm).2 with ⟨-, p, hp, e⟩ | ⟨-, p, hp, e⟩
    · exact fun q hq => .inr (Set.mem_iUnion₂.2 ⟨p, hp, segment_congr e ▸ hq⟩)
    · exact fun q hq => .inl (Set.mem_iUnion₂.2 ⟨p, hp, segment_congr e ▸ hq⟩)
  · obtain ⟨x, hm, e, -⟩ := hturn p hp
    exact fun q hq => Set.mem_iUnion₂.2
      ⟨_, mem_innerSegments_zero.2 ⟨x, hm, rfl⟩, (segment_congr e).symm ▸ hq⟩
  · obtain ⟨x, hm, e⟩ := hoct p hp
    exact fun q hq => Set.mem_iUnion₂.2
      ⟨_, mem_innerSegments_zero.2 ⟨x, hm, rfl⟩, (segment_congr e).symm ▸ hq⟩

/-- **The web without the circle** has the arcs. -/
theorem innerSupport_circle (l : Bool) : innerSupport disc (standard l).circle = turnArcs := by
  obtain ⟨hx, -, hturn⟩ := zero_table l
  have hloop := fun x => (bigonLoop_sides (standard l).inside' (standard l).fits
    (intPoint (pieceEnds l false x).1) (intPoint (pieceEnds l false x).2)).trans
    (show _ ↔ ∃ j, pieceEnds l false x =
        ((loopPoints l false).get j, (loopPoints l false).get (j + 1)) by
      simp only [intPoint_injective.eq_iff, Prod.ext_iff])
  have hv := AntiSquare.val_choice (standard l).straightened (standard l).uncoloured
    (standard l).choices ![0, 0]
  rw [← iUnion_turnSides]
  refine subset_antisymm (Set.iUnion₂_subset fun s hs => ?_) (Set.iUnion₂_subset fun p hp => ?_)
  · obtain ⟨hne, w, hw, he⟩ := (mem_innerSegments_circle (standard l).straightened.bigon
      (standard l).uncoloured (hv 0) (hv 1)).1 hs
    obtain ⟨x, hm, e⟩ := mem_innerSegments_zero.1 hw
    obtain ⟨h₁, h₂⟩ : s.1 = intPoint (pieceEnds l false x).1 ∧
        s.2.1 = intPoint (pieceEnds l false x).2 ∧ w = pieceWeight ![0, 0] x := by
      simpa only [Prod.mk.injEq] using e
    rcases (hx x hm).2 with ⟨hon, -⟩ | ⟨-, p, hp, hsame⟩
    · refine absurd ?_ hne
      rw [he, if_pos (by rw [h₁, h₂.1]; exact (hloop x).2 hon), h₂.2, (hx x hm).1]
    · intro q hq
      rw [h₁, h₂.1, segment_congr hsame] at hq
      exact Set.mem_iUnion₂.2 ⟨p, hp, hq⟩
  · obtain ⟨x, hm, e, hoff⟩ := hturn p hp
    refine fun q hq => Set.mem_iUnion₂.2 ⟨(intPoint (pieceEnds l false x).1,
      intPoint (pieceEnds l false x).2, 1), (mem_innerSegments_circle
        (standard l).straightened.bigon (standard l).uncoloured (hv 0) (hv 1)).2
      ⟨one_ne_zero, 1, mem_innerSegments_zero.2 ⟨x, hm, by rw [(hx x hm).1]⟩, ?_⟩,
      (segment_congr e).symm ▸ hq⟩
    rw [if_neg fun h => hoff ((hloop x).1 h)]

/-- The straight strands inside are the same segments for either way of turning and in the
parallel move. -/
theorem straight_table : ∀ l : Bool,
    (∀ e : Fin 18, InRound (strandPoints l e) → InRound (strandPoints l (strandNext e)) →
      ∃ e', (InRound (FoamCat.StandardBigon.strandPoints e') ∧
          InRound (FoamCat.StandardBigon.strandPoints (strandNext e'))) ∧
        SameEnds (strandPoints l e, strandPoints l (strandNext e))
          (FoamCat.StandardBigon.strandPoints e',
            FoamCat.StandardBigon.strandPoints (strandNext e'))) ∧
    ∀ e' : Fin 18, InRound (FoamCat.StandardBigon.strandPoints e') →
      InRound (FoamCat.StandardBigon.strandPoints (strandNext e')) →
      ∃ e, (InRound (strandPoints l e) ∧ InRound (strandPoints l (strandNext e))) ∧
        SameEnds (strandPoints l e, strandPoints l (strandNext e))
          (FoamCat.StandardBigon.strandPoints e',
            FoamCat.StandardBigon.strandPoints (strandNext e')) := by
  decide +kernel

/-- **The straight strands in the disc** are the straight lines. -/
theorem innerSupport_straight (l : Bool) :
    innerSupport disc (standard l).straight = straightLines := by
  obtain ⟨hsub, hsup⟩ := straight_table l
  have key : innerSegments disc (standard l).straight =
      innerSegments disc ((strands l).resolution fun c => c.elim0) :=
    innerSegments_strands (standard l).inside (fitsDisc_strands l) (fun _ => rfl) _ _
  rw [straightLines, ← FoamCat.StandardBigon.innerSupport_strands, innerSupport, key]
  refine subset_antisymm (Set.iUnion₂_subset fun s hs => ?_) (Set.iUnion₂_subset fun s hs => ?_)
  · obtain ⟨x, hx, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rcases x with e | ⟨c, -⟩
    · obtain ⟨e', ⟨ht', hh'⟩, hsame⟩ := hsub e ((intPoint_mem_disc _).1 ht)
        ((intPoint_mem_disc _).1 hh)
      refine fun q hq => Set.mem_iUnion₂.2 ⟨_, mem_innerSegments_resolution.2
        ⟨.inl e', ?_, (intPoint_mem_disc _).2 ht', (intPoint_mem_disc _).2 hh', rfl⟩, ?_⟩
      · simp [DrawnDiagram.pieceThickness, DrawnDiagram.IsPlain]
      · exact segment_congr hsame ▸ hq
    · exact c.elim0
  · obtain ⟨x, hx, ht, hh, rfl⟩ := mem_innerSegments_resolution.1 hs
    rcases x with e' | ⟨c, -⟩
    · obtain ⟨e, ⟨ht', hh'⟩, hsame⟩ := hsup e' ((intPoint_mem_disc _).1 ht)
        ((intPoint_mem_disc _).1 hh)
      refine fun q hq => Set.mem_iUnion₂.2 ⟨_, mem_innerSegments_resolution.2
        ⟨.inl e, ?_, (intPoint_mem_disc _).2 ht', (intPoint_mem_disc _).2 hh', rfl⟩, ?_⟩
      · rw [(strand_piece l _ (.inl e)).2.2]; exact one_ne_zero
      · exact (segment_congr hsame).symm ▸ hq
    · exact c.elim0

/-- The ends of the sides are in the disc. -/
theorem corners_mem {n : ℕ} [NeZero n] {P : Fin n → ℤ × ℤ}
    {L : List ((ℤ × ℤ) × (ℤ × ℤ))} (h : RunsAlong P L)
    (hL : ∀ p ∈ L, InRound p.1 ∧ InRound p.2) (k : Fin n) : intPoint (P k) ∈ disc := by
  obtain ⟨p, hp, e⟩ := h.1 k
  rw [intPoint_mem_disc]
  rcases e with e | e <;> rw [(Prod.mk.inj e).1]
  exacts [(hL p hp).1, (hL p hp).2]

variable {N : ℕ} {l : Bool} {d : ℕ}

/-- The twelve inner corners run along the sides of the twelve-gon. -/
theorem runsAlong_saddlePoints : ∀ l : Bool, RunsAlong (saddlePoints l).get saddleSides := by
  decide +kernel

/-- **The points of the saddle.** -/
theorem support_saddleTerm {W : FoamBetween (standard l).straight (standard l).circle}
    (hW : IsPolygonShaped W (fun j => intPoint ((saddlePoints l).get j)) (intPoint centre) d)
    (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) :
    (starTerm N W dots).support = straightLines ×ˢ Set.Icc 0 (1 / 2) ∪
      turnArcs ×ˢ Set.Icc (1 / 2) 1 ∪ saddleRegion ×ˢ {(1 / 2 : ℝ)} := by
  have hQ := runsAlong_saddlePoints l
  refine (iUnion_hull_localPieces hW convex_disc (corners_mem hQ (by decide))
    (interior_subset centre_mem_interior) (standard l).clear_straight
    (standard l).clear_circle).trans ?_
  rw [innerSupport_straight, innerSupport_circle, iUnion_fan_eq hQ, iUnion_saddleSides]

/-- **The points of the plain cup.** -/
theorem support_plainCup
    {W : FoamBetween (standard l).circle ((standard l).web ![0, 0])}
    (hW : IsPolygonShaped W (fun j => intPoint ((loopPoints l false).get j))
      (intPoint centre) d) (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) :
    (starTerm N W dots).support = turnArcs ×ˢ Set.Icc 0 (1 / 2) ∪
      (turnArcs ∪ octagonRim) ×ˢ Set.Icc (1 / 2) 1 ∪ octagonPlate ×ˢ {(1 / 2 : ℝ)} := by
  have key : ∀ l : Bool, RunsAlong (loopPoints l false).get octagonSides := by decide +kernel
  refine (iUnion_hull_localPieces hW convex_disc (corners_mem (key l) (by decide))
    (interior_subset centre_mem_interior) (standard l).clear_circle
    ((standard l).clear_web _)).trans ?_
  rw [innerSupport_circle, innerSupport_zero, iUnion_fan_eq (key l), iUnion_octagonSides]

/-- **The saddle followed by the plain cup, in standard position, is a cup beside a sheet.** -/
theorem isSheetBeside_saddleCup {W : FoamBetween (standard l).straight (standard l).circle}
    (hW : IsPolygonShaped W (fun j => intPoint ((saddlePoints l).get j)) (intPoint centre) d)
    {d' : ℕ} {W' : FoamBetween (standard l).circle ((standard l).web ![0, 0])}
    (hW' : IsPolygonShaped W' (fun j => intPoint ((loopPoints l false).get j))
      (intPoint centre) d') :
    IsSheetBeside (stackTerm (starTerm N W []) (starTerm N W' [])) 0 saddleSheet cupSheet :=
  isSheetBeside_stackTerm rfl rfl rfl rfl (support_saddleTerm hW []) (support_plainCup hW' [])

end StandardAntiBigon

end FloerLinks
