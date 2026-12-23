/-
The walls over the segments at a point of the brick grid.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleParity
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepRims

/-!
# Upright edges over the brick grid

A segment of a brick web has a lower and a higher brick at its sides.  Where three segments meet,
the walls over them follow each other by the right-hand rule, and the lower sides of the thick wall
and of the next one face each other.

* `GlFoam.Brick.lowerBrick`, `GlFoam.Brick.upperBrick`: the bricks at the sides of a segment.
* `GlFoam.Brick.upright_order`: the order of the walls at an upright binding.
* `GlFoam.Brick.upright_regular`: the two walls at a regular upright edge.
* `GlFoam.Brick.segmentPair`: a segment as a pair of points.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

/-- The brick on the lower side of a segment. -/
def lowerBrick (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ × ℤ :=
  if 0 < jump H s then rightBrick s else leftBrick s

/-- The brick on the higher side of a segment. -/
def upperBrick (H : ℤ × ℤ →₀ ℤ) (s : Segment) : ℤ × ℤ :=
  if 0 < jump H s then leftBrick s else rightBrick s

/-- The vector of half a segment, seen from one of its ends. -/
noncomputable def halfFrom (c : ℤ × ℤ) (s : Segment) : ℝ × ℝ :=
  (1 / 2 : ℝ) • (point (start s) + point (finish s)) - point c

/-- The brick on the left of a segment, seen from one of its ends. -/
def leftFrom (c : ℤ × ℤ) (s : Segment) : ℤ × ℤ := if start s = c then leftBrick s else rightBrick s

/-- The brick on the right of a segment, seen from one of its ends. -/
def rightFrom (c : ℤ × ℤ) (s : Segment) : ℤ × ℤ := if start s = c then rightBrick s else leftBrick s

/-- Between two segments that follow each other round a grid point lies one brick. -/
theorem leftFrom_eq_rightFrom {c : ℤ × ℤ} {s t u : Segment} (hs : s ∈ segmentsAt c)
    (ht : t ∈ segmentsAt c) (hu : u ∈ segmentsAt c)
    (h : TurnsLeft (halfFrom c s) (halfFrom c t) (halfFrom c u)) :
    leftFrom c s = rightFrom c t ∧ leftFrom c t = rightFrom c u := by
  obtain ⟨x, y⟩ := c
  unfold segmentsAt at hs ht hu
  split_ifs at hs ht hu with hxy
  · obtain ⟨j, hj⟩ := hxy
    obtain rfl : y = x + 2 * j := by simp only at hj; omega
    have hj' : (x + 2 * j - x) / 2 = j := by omega
    simp only [hj', Finset.mem_insert, Finset.mem_singleton] at hs ht hu
    have e₁ : halfFrom (x, x + 2 * j) ((x, j), 1) = (0, -(1 / 2)) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    have e₂ : halfFrom (x, x + 2 * j) ((x, j), 2) = (0, 1 / 2) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    have e₃ : halfFrom (x, x + 2 * j) ((x - 1, j + 1), 0) = (-(1 / 2), 0) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hu with rfl | rfl | rfl <;>
      simp only [e₁, e₂, e₃, TurnsLeft, det2] at h <;> norm_num at h <;>
      simp [leftFrom, rightFrom, leftBrick, rightBrick, start, Prod.ext_iff]
  · obtain ⟨j, hj⟩ : 2 ∣ y - x + 1 := by simp only at hxy; omega
    obtain rfl : y = x + 2 * j - 1 := by omega
    have hj' : (x + 2 * j - 1 - x + 1) / 2 = j := by omega
    simp only [hj', Finset.mem_insert, Finset.mem_singleton] at hs ht hu
    have e₁ : halfFrom (x, x + 2 * j - 1) ((x, j), 0) = (1 / 2, 0) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    have e₂ : halfFrom (x, x + 2 * j - 1) ((x, j), 1) = (0, 1 / 2) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    have e₃ : halfFrom (x, x + 2 * j - 1) ((x, j - 1), 2) = (0, -(1 / 2)) := by
      simp [halfFrom, point, start, finish, Prod.ext_iff]; constructor <;> ring
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      rcases hu with rfl | rfl | rfl <;>
      simp only [e₁, e₂, e₃, TurnsLeft, det2] at h <;> norm_num at h <;>
      simp [leftFrom, rightFrom, leftBrick, rightBrick, start, Prod.ext_iff] <;> omega

/-- Two segments at a grid point and the third one follow each other round it. -/
theorem exists_third {c : ℤ × ℤ} {s t : Segment} (hs : s ∈ segmentsAt c) (ht : t ∈ segmentsAt c)
    (hst : s ≠ t) : ∃ u ∈ segmentsAt c, u ≠ s ∧ u ≠ t ∧
      ((leftFrom c s = rightFrom c t ∧ leftFrom c t = rightFrom c u ∧
          leftFrom c u = rightFrom c s) ∨
        (leftFrom c t = rightFrom c s ∧ leftFrom c s = rightFrom c u ∧
          leftFrom c u = rightFrom c t)) := by
  obtain ⟨x, y⟩ := c
  unfold segmentsAt at hs ht ⊢
  split_ifs at hs ht ⊢ with hxy
  · obtain ⟨j, hj⟩ := hxy
    obtain rfl : y = x + 2 * j := by simp only at hj; omega
    have hj' : (x + 2 * j - x) / 2 = j := by omega
    simp only [hj', Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left] at hs ht ⊢
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp [leftFrom, rightFrom, leftBrick, rightBrick, start, Prod.ext_iff] at hst ⊢
  · obtain ⟨j, hj⟩ : 2 ∣ y - x + 1 := by simp only at hxy; omega
    obtain rfl : y = x + 2 * j - 1 := by omega
    have hj' : (x + 2 * j - 1 - x + 1) / 2 = j := by omega
    have hne : x + 2 * (j - 1) ≠ x + 2 * j - 1 := by omega
    simp only [hj', Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp,
      exists_eq_left] at hs ht ⊢
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp [leftFrom, rightFrom, leftBrick, rightBrick, start, Prod.ext_iff, hne] at hst ⊢

/-- The lower side of a segment of a web, seen from one of its ends. -/
theorem lowerBrick_eq {H : ℤ × ℤ →₀ ℤ} {c : ℤ × ℤ} {s : Segment} (hs : s ∈ segmentsAt c) :
    (target H s = c → lowerBrick H s = leftFrom c s ∧ upperBrick H s = rightFrom c s) ∧
      (target H s ≠ c → lowerBrick H s = rightFrom c s ∧ upperBrick H s = leftFrom c s) := by
  have hne := start_ne_finish s
  rcases mem_segmentsAt.1 hs with rfl | rfl <;>
    unfold target lowerBrick upperBrick leftFrom rightFrom <;> split_ifs <;>
    simp_all [hne.symm]

/-- At an upright edge over a vertex of a web the lower side of the thick wall meets that of the
next one, and the higher side of this one the lower side of the last. -/
theorem lowerBrick_of_order {H : ℤ × ℤ →₀ ℤ} {c : ℤ × ℤ} {s t u : Segment}
    (hs : s ∈ segmentsAt c) (ht : t ∈ segmentsAt c) (hu : u ∈ segmentsAt c) {d z : ℝ}
    (hd : d ≠ 0) (ds : target H s = c ↔ 0 < d) (dt : target H t = c ↔ d < 0)
    (du : target H u = c ↔ d < 0)
    (ho : RightHandOrder ((0, 0), d) (halfFrom c s, z) (halfFrom c t, z) (halfFrom c u, z)) :
    lowerBrick H t = lowerBrick H s ∧ lowerBrick H u = upperBrick H t := by
  unfold RightHandOrder at ho
  simp only [det3_vertical] at ho
  rcases hd.lt_or_gt with hd | hd
  · have key : TurnsLeft (halfFrom c u) (halfFrom c t) (halfFrom c s) := by
      simp only [mul_pos_iff, hd, hd.not_gt, false_and, false_or, true_and] at ho
      unfold TurnsLeft
      rw [det2_swap (halfFrom c t) (halfFrom c u), det2_swap (halfFrom c s) (halfFrom c t),
        det2_swap (halfFrom c u) (halfFrom c s)]
      simp only [neg_pos]
      tauto
    obtain ⟨e₁, e₂⟩ := leftFrom_eq_rightFrom hu ht hs key
    rw [((lowerBrick_eq hs).2 (by rw [Ne, ds]; exact hd.not_gt)).1,
      ((lowerBrick_eq ht).1 (dt.2 hd)).1, ((lowerBrick_eq ht).1 (dt.2 hd)).2,
      ((lowerBrick_eq hu).1 (du.2 hd)).1]
    exact ⟨e₂, e₁⟩
  · have key : TurnsLeft (halfFrom c s) (halfFrom c t) (halfFrom c u) := by
      simp only [mul_pos_iff, hd, hd.not_gt, false_and, or_false, true_and] at ho
      exact ho
    obtain ⟨e₁, e₂⟩ := leftFrom_eq_rightFrom hs ht hu key
    rw [((lowerBrick_eq hs).1 (ds.2 hd)).1,
      ((lowerBrick_eq ht).2 (by rw [Ne, dt]; exact hd.not_gt)).1,
      ((lowerBrick_eq ht).2 (by rw [Ne, dt]; exact hd.not_gt)).2,
      ((lowerBrick_eq hu).2 (by rw [Ne, du]; exact hd.not_gt)).1]
    exact ⟨e₁.symm, e₂.symm⟩

/-- A height with no jump across a segment has one value on its two sides. -/
theorem eq_of_jump_eq_zero {g : ℤ × ℤ →₀ ℤ} {s : Segment} (h : jump g s = 0) (c : ℤ × ℤ) :
    g (leftFrom c s) = g (rightFrom c s) := by
  unfold jump at h
  unfold leftFrom rightFrom
  split_ifs <;> omega

/-- The lower side of a segment of a web is lower. -/
theorem lower_lt_upper {H : ℤ × ℤ →₀ ℤ} {s : Segment} (h : jump H s ≠ 0) :
    H (lowerBrick H s) < H (upperBrick H s) := by
  unfold lowerBrick upperBrick
  unfold jump at h ⊢
  split_ifs <;> omega

/-- A height that changes only with `H` has one value on the lower sides of the two segments of an
edge. -/
theorem lower_eq_of_two {H g : ℤ × ℤ →₀ ℤ} (hg : ∀ u, jump H u = 0 → jump g u = 0) {c : ℤ × ℤ}
    {s t : Segment} (hs : s ∈ segmentsAt c) (ht : t ∈ segmentsAt c) (hst : s ≠ t)
    (js : jump H s ≠ 0) (jt : jump H t ≠ 0)
    (hno : ∀ u ∈ segmentsAt c, u ≠ s → u ≠ t → jump H u = 0) :
    g (lowerBrick H s) = g (lowerBrick H t) := by
  obtain ⟨u, hu, hus, hut, h⟩ := exists_third hs ht hst
  have hu₀ := hno u hu hus hut
  have e₁ := eq_of_jump_eq_zero hu₀ c
  have e₂ := eq_of_jump_eq_zero (hg u hu₀) c
  have k₁ := lower_lt_upper js
  have k₂ := lower_lt_upper jt
  have ls := lowerBrick_eq (H := H) hs
  have lt := lowerBrick_eq (H := H) ht
  by_cases a : target H s = c <;> by_cases b : target H t = c <;>
    simp only [a, b, Ne, not_true, not_false_iff, forall_true_left, false_implies,
      true_and, and_true] at ls lt <;>
    rw [ls.1, ls.2] at k₁ <;> rw [lt.1, lt.2] at k₂ <;> rw [ls.1, lt.1] <;>
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;>
    simp only [h₁, h₂, h₃] at * <;> omega

/-- The segments of a web at a grid point. -/
theorem mem_segmentsAt_of_ends {H : ℤ × ℤ →₀ ℤ} {c : ℤ × ℤ} {e : Fin (segments H).card}
    (h : (web H).tail e = point c ∨ (web H).head e = point c) : segmentOf H e ∈ segmentsAt c :=
  source_or_target.1 (h.imp (fun h => point_injective h) fun h => point_injective h)

/-- The middle of a segment of a web, seen from one of its ends. -/
theorem middle_sub_point {H : ℤ × ℤ →₀ ℤ} (c : ℤ × ℤ) (e : Fin (segments H).card) :
    (1 / 2 : ℝ) • ((web H).tail e + (web H).head e) - point c = halfFrom c (segmentOf H e) := by
  have : (web H).tail e + (web H).head e =
      point (start (segmentOf H e)) + point (finish (segmentOf H e)) := by
    show point (source H (segmentOf H e)) + point (target H (segmentOf H e)) = _
    unfold source target
    split_ifs
    · rfl
    · exact add_comm _ _
  rw [this, halfFrom]

open Triangulation in
/-- **Upright bindings.**  The walls over the segments at a grid point follow each other by the
right-hand rule, so that the lower side of the thick wall meets that of the next one and the higher
side of this one the lower side of the last. -/
theorem upright_order {H : ℤ × ℤ →₀ ℤ} {T : ℕ} {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {next : Fin T × Fin 3 → Fin T × Fin 3} (hr : IsRightHanded V next) {c : ℤ × ℤ}
    {z₀ z₁ zc : ℝ} (hz : z₀ < z₁) (side : Fin (web H).numEdges → Fin T × Fin 3)
    (hout : ∀ e, (web H).tail e = point c →
      tail V (side e) = (point c, z₀) ∧ head V (side e) = (point c, z₁))
    (hin : ∀ e, (web H).head e = point c →
      tail V (side e) = (point c, z₁) ∧ head V (side e) = (point c, z₀))
    (hapex : ∀ e, V (side e).1 ((side e).2 + 2) =
      ((1 / 2 : ℝ) • ((web H).tail e + (web H).head e), zc))
    (hall : ∀ s, edge V s = s((point c, z₀), (point c, z₁)) →
      ∃ e, ((web H).tail e = point c ∨ (web H).head e = point c) ∧ s = side e)
    {s : Fin T × Fin 3} (hs : IsThick V next s) (he : edge V s = s((point c, z₀), (point c, z₁))) :
    ∃ e f g, s = side e ∧ next s = side f ∧ next (next s) = side g ∧
      lowerBrick H (segmentOf H f) = lowerBrick H (segmentOf H e) ∧
        lowerBrick H (segmentOf H g) = upperBrick H (segmentOf H f) := by
  obtain ⟨hb, ht₁, ht₂⟩ := id hs
  have ho := hr.order s hs
  obtain ⟨e₁, n₁, c₁⟩ := hr.prev_of_binding s hb
  have hb' : IsBinding V (next s) := by
    unfold IsBinding sidesAlong at hb ⊢
    rw [e₁]
    exact hb
  obtain ⟨e₂, n₂, -⟩ := hr.prev_of_binding _ hb'
  obtain ⟨e, ee, rfl⟩ := hall s he
  obtain ⟨f, ef, hf⟩ := hall _ (e₁.trans he)
  obtain ⟨g, eg, hg⟩ := hall _ (e₂.trans (e₁.trans he))
  refine ⟨e, f, g, rfl, hf, hg, ?_⟩
  rw [hg, hf] at ho
  rw [hf] at ht₁
  rw [hg] at ht₂
  have hne : ∀ e, (web H).tail e = point c → (web H).head e ≠ point c := fun e h h' =>
    (web H).tail_ne_head e (h.trans h'.symm)
  have ht : ∀ e, target H (segmentOf H e) = c ↔ (web H).head e = point c := fun e =>
    point_injective.eq_iff.symm
  have hap : ∀ (e : Fin (web H).numEdges) z, V (side e).1 ((side e).2 + 2) - (point c, z) =
      (halfFrom c (segmentOf H e), zc - z) := fun e z =>
    (congrArg (· - (point c, z)) (hapex e)).trans (Prod.ext (middle_sub_point c e) rfl)
  have at' : ∀ e, ((web H).tail e = point c ∨ (web H).head e = point c) →
      segmentOf H e ∈ segmentsAt c := fun e h => mem_segmentsAt_of_ends h
  rcases ee with h | h
  · have h₁ := ef.resolve_left fun h' => ht₁ (by rw [(hout f h').1, (hout e h).1])
    have h₂ := eg.resolve_left fun h' => ht₂ (by rw [(hout g h').1, (hout e h).1])
    rw [(hout e h).1, (hout e h).2, hap, hap, hap,
      show ((point c, z₀) - (point c, z₁) : (ℝ × ℝ) × ℝ) = ((0, 0), z₀ - z₁) from
        Prod.ext (sub_self _) rfl] at ho
    have hd : z₀ - z₁ < 0 := sub_neg.2 hz
    exact lowerBrick_of_order (at' e (Or.inl h)) (at' f (Or.inr h₁)) (at' g (Or.inr h₂)) hd.ne
      ((ht e).trans (iff_of_false (hne e h) hd.not_gt)) ((ht f).trans (iff_of_true h₁ hd))
      ((ht g).trans (iff_of_true h₂ hd)) ho
  · have h₁ := ef.resolve_right fun h' => ht₁ (by rw [(hin f h').1, (hin e h).1])
    have h₂ := eg.resolve_right fun h' => ht₂ (by rw [(hin g h').1, (hin e h).1])
    rw [(hin e h).1, (hin e h).2, hap, hap, hap,
      show ((point c, z₁) - (point c, z₀) : (ℝ × ℝ) × ℝ) = ((0, 0), z₁ - z₀) from
        Prod.ext (sub_self _) rfl] at ho
    have hd : 0 < z₁ - z₀ := sub_pos.2 hz
    exact lowerBrick_of_order (at' e (Or.inr h)) (at' f (Or.inl h₁)) (at' g (Or.inl h₂)) hd.ne'
      ((ht e).trans (iff_of_true h hd)) ((ht f).trans (iff_of_false (hne f h₁) hd.not_gt))
      ((ht g).trans (iff_of_false (hne g h₂) hd.not_gt)) ho

open Triangulation in
/-- **Regular upright edges.**  A height that changes only with `H` has one value on the lower sides
of the two walls. -/
theorem upright_regular {H g : ℤ × ℤ →₀ ℤ} (hg : ∀ u, jump H u = 0 → jump g u = 0) {T : ℕ}
    {V : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {c : ℤ × ℤ} {ε : Sym2 ((ℝ × ℝ) × ℝ)}
    (side : Fin (web H).numEdges → Fin T × Fin 3) (hinj : Function.Injective side)
    (hedge : ∀ e, (web H).tail e = point c ∨ (web H).head e = point c → edge V (side e) = ε)
    {e f : Fin (web H).numEdges} (he : (web H).tail e = point c ∨ (web H).head e = point c)
    (hf : (web H).tail f = point c ∨ (web H).head f = point c)
    (hs : Triangulation.IsRegular V (side e)) :
    g (lowerBrick H (segmentOf H e)) = g (lowerBrick H (segmentOf H f)) := by
  rcases eq_or_ne e f with rfl | hne
  · rfl
  refine lower_eq_of_two hg (mem_segmentsAt_of_ends he) (mem_segmentsAt_of_ends hf)
    ((segmentOf_injective H).ne hne) (jump_segmentOf_ne H e) (jump_segmentOf_ne H f)
    fun u hu hue huf => ?_
  by_contra hj
  obtain ⟨x, rfl⟩ := exists_segmentOf_eq hj
  have hx : (web H).tail x = point c ∨ (web H).head x = point c :=
    (source_or_target.2 hu).imp (congrArg point) (congrArg point)
  have hsub : ({side e, side f, side x} : Finset (Fin T × Fin 3)) ⊆ sidesAlong V (side e) := by
    intro s h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    simp only [sidesAlong, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h with rfl | rfl | rfl
    exacts [rfl, (hedge _ hf).trans (hedge _ he).symm, (hedge _ hx).trans (hedge _ he).symm]
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_eq_three.2 ⟨side e, side f, side x, hinj.ne hne,
    hinj.ne fun h => hue (by rw [h]), hinj.ne fun h => huf (by rw [h]), rfl⟩] at h3
  unfold Triangulation.IsRegular at hs
  omega

/-- A brick lies on the left of its bottom and of the segments on its right side. -/
theorem det2_centre {p : ℤ × ℤ} {s : Segment} :
    (leftBrick s = p →
        0 < det2 (point (finish s) - point (start s)) (hexCentre p - point (start s))) ∧
      (rightBrick s = p →
        det2 (point (finish s) - point (start s)) (hexCentre p - point (start s)) < 0) := by
  obtain ⟨⟨i, j⟩, k⟩ := s
  fin_cases k <;> constructor <;> rintro rfl <;>
    simp [leftBrick, rightBrick, start, finish, point, hexCentre, det2] <;> ring_nf <;> linarith

/-- The pair of ends of a segment. -/
noncomputable def segmentPair (s : Segment) : Sym2 (ℝ × ℝ) := s(point (start s), point (finish s))

/-- A segment of the grid is determined by its ends. -/
theorem segmentPair_injective : Function.Injective segmentPair := by
  intro s t h
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact segment_ext (point_injective h₁) (point_injective h₂)
  · have h₁' := point_injective h₁
    have h₂' := point_injective h₂
    obtain ⟨⟨i, j⟩, k⟩ := s
    obtain ⟨⟨i', j'⟩, k'⟩ := t
    fin_cases k <;> fin_cases k' <;> simp [start, finish, Prod.ext_iff] at h₁' h₂' <;> omega

/-- The ends of a segment of a web. -/
theorem web_pair (H : ℤ × ℤ →₀ ℤ) (e : Fin (web H).numEdges) :
    s((web H).tail e, (web H).head e) = segmentPair (segmentOf H e) := by
  show s(point (source H (segmentOf H e)), point (target H (segmentOf H e))) = _
  unfold source target
  split_ifs
  exacts [rfl, Sym2.eq_swap]

/-- A web runs with the higher side on its left. -/
theorem upperBrick_eq {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {e : Fin (web H).numEdges}
    (hp : leftBrick (segmentOf H e) = p ∨ rightBrick (segmentOf H e) = p) :
    (0 < det2 ((web H).head e - (web H).tail e) (hexCentre p - (web H).tail e) →
        upperBrick H (segmentOf H e) = p) ∧
      (det2 ((web H).head e - (web H).tail e) (hexCentre p - (web H).tail e) < 0 →
        lowerBrick H (segmentOf H e) = p) := by
  have hd := det2_centre (p := p) (s := segmentOf H e)
  have hs : ∀ u v w : ℝ × ℝ, det2 (u - v) (w - v) = -det2 (v - u) (w - u) := fun u v w => by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
  show (0 < det2 (point (target H (segmentOf H e)) - point (source H (segmentOf H e)))
      (hexCentre p - point (source H (segmentOf H e))) → _) ∧
    (det2 (point (target H (segmentOf H e)) - point (source H (segmentOf H e)))
      (hexCentre p - point (source H (segmentOf H e))) < 0 → _)
  unfold source target upperBrick lowerBrick
  split_ifs
  · exact ⟨fun h => hp.resolve_right fun h' => (hd.2 h').not_gt h,
      fun h => hp.resolve_left fun h' => (hd.1 h').not_gt h⟩
  · rw [hs, neg_pos, neg_lt_zero]
    exact ⟨fun h => hp.resolve_left fun h' => (hd.1 h').not_gt h,
      fun h => hp.resolve_right fun h' => (hd.2 h').not_gt h⟩

/-- The height of a pigment on the higher side of a segment is one more if the segment carries the
pigment. -/
theorem IsHeightFamily.apply_upperBrick {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily H h) (x : Fin N) (s : Segment) :
    h x (upperBrick H s) = h x (lowerBrick H s) + if jump (h x) s ≠ 0 then 1 else 0 := by
  unfold upperBrick lowerBrick
  by_cases hj : jump (h x) s = 0
  · rw [if_neg (not_not.2 hj), add_zero]
    unfold jump at hj
    split_ifs <;> omega
  · obtain ⟨h₁, h₂⟩ := hh.jump_eq hj
    rw [if_pos hj]
    rcases lt_or_gt_of_ne h₂ with h₃ | h₃
    · rw [Int.sign_eq_neg_one_of_neg h₃] at h₁
      rw [if_neg h₃.not_gt, if_neg h₃.not_gt]
      unfold jump at h₁
      omega
    · rw [Int.sign_eq_one_of_pos h₃] at h₁
      rw [if_pos h₃, if_pos h₃]
      unfold jump at h₁
      omega

end Brick

end GlFoam
