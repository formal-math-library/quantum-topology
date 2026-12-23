import Canon.DefectTQFT.Gray.Drawing
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Folds
import Canon.Lemmas.FurtherTheory.DefectColours.Rods

/-!
# Where the lines of a sequence lie in the pictures

A sequence of lines is drawn with one point for each line, at its slot and at a height that falls
along the sequence, and the sphere of two sequences shows these points on its bottom and its top.

## Main definitions

* `FurtherTheory.DefectColours.lineSlot`, `lineY`: the coordinates of the point of a line.

## Main results

* `FurtherTheory.DefectColours.isRods_sphere`: the lines on the sphere.
-/

open DefectTQFT DefectTQFT.StepSequence

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {f g h : SurfaceWord A.data a b}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

/-- The generators are drawn as lines. -/
class DrawsLines (glyph : Glyph A G) : Prop where
  /-- Every generator is marked with the label of a line. -/
  stratum_fst : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
    ((glyph gen).stratum.1 : ℕ) ≤ 1

instance : DrawsLines (LineLabel.glyph (A := A)) :=
  ⟨fun _ => le_rfl⟩

instance (O : Set ℤˣ) : DrawsLines (LineLabel.glyphOn (A := A) O) :=
  ⟨fun _ => le_rfl⟩

variable {glyph : Glyph A G}

/-- The position across the surfaces of the `j`-th line of a sequence. -/
def lineSlot : ∀ {g : SurfaceWord A.data a b}, StepSequence G f g → ℕ → ℝ
  | _, .nil, _ => 0
  | _, .cons p s, j => if j < p.gens.length then lineSlot p j
      else slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length

/-- The middle coordinate of the `j`-th of `n` lines in the square. -/
def lineY (n j : ℕ) : ℝ := 1 - ((j : ℝ) + 1 / 2) / n

/-- The place in the inner square of a coordinate of the square. -/
def inward (v : ℝ) : ℝ := 1 / 4 + v / 2

/-- The inner place is inverse to the inner coordinate. -/
theorem innerCoord_eq_iff {x v : ℝ} : innerCoord x = v ↔ x = inward v := by
  unfold innerCoord inward
  constructor <;> intro h <;> linarith

/-- Heights of lines are inside the unit interval. -/
theorem lineY_mem {n j : ℕ} (h : j < n) : 0 < lineY n j ∧ lineY n j < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le j) h
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  constructor
  · unfold lineY
    have : ((j : ℝ) + 1 / 2) / n < 1 := (div_lt_one hn).2 (by linarith)
    linarith
  · unfold lineY
    have : 0 < ((j : ℝ) + 1 / 2) / n := by positivity
    linarith

/-- A later line is lower. -/
theorem lineY_lt {n i j : ℕ} (hj : j < n) (h : i < j) : lineY n j < lineY n i := by
  have hn : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le j) hj
  have : (i : ℝ) < j := by exact_mod_cast h
  unfold lineY
  have : ((i : ℝ) + 1 / 2) / n < ((j : ℝ) + 1 / 2) / n :=
    (div_lt_div_iff_of_pos_right hn).2 (by linarith)
  linarith

/-- The height tells the line. -/
theorem lineY_injective {n : ℕ} {i j : Fin n} (h : lineY n i = lineY n j) : i = j := by
  rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
  · exact absurd h (lineY_lt j.isLt hlt).ne'
  · exact Fin.ext heq
  · exact absurd h (lineY_lt i.isLt hgt).ne

/-- A stack of surfaces shows no line. -/
theorem not_low_stackMark (s t : D.Label 2 → D.Label 3) (e : D.Label 3)
    (l : List ((D.Label 2 × ℤˣ) × ℝ)) (x : ℝ) :
    ¬ ((stackMark s t e l x).stratum.1 : ℕ) ≤ 1 := by
  unfold stackMark
  split <;> simp [Mark.stratum]

/-- A word shows no line. -/
theorem not_low_drawing (w : SurfaceWord A.data a b) (x : ℝ) :
    ¬ ((w.drawing x).stratum.1 : ℕ) ≤ 1 :=
  not_low_stackMark _ _ _ _ _

variable [DrawsLines glyph]

/-- A step shows a line only at its own point. -/
theorem low_step_iff (s : Step G f g) (t x : ℝ) :
    ((s.drawing glyph t x).stratum.1 : ℕ) ≤ 1 ↔ t = 1 / 2 ∧
      x = slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length := by
  by_cases h : t = 1 / 2 ∧
      x = slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
  · simp only [h, iff_true, and_self]
    unfold Step.drawing
    simpa using DrawsLines.stratum_fst (glyph := glyph) s.gen
  · simp only [h, iff_false]
    unfold Step.drawing
    simp only [h, if_false]
    split <;> exact not_low_stackMark _ _ _ _ _

/-- A sequence drawn in time shows lines at the middle of each unit of time. -/
theorem low_drawingAt_iff : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g)
    (τ x : ℝ), ((X.drawingAt glyph τ x).stratum.1 : ℕ) ≤ 1 ↔
      ∃ j : Fin X.gens.length, τ = (j : ℕ) + 1 / 2 ∧ x = lineSlot X j
  | _, .nil, τ, x => by
    rw [drawingAt]
    exact iff_of_false (not_low_drawing _ _) fun ⟨j, _⟩ =>
      (j.isLt.trans_eq rfl).not_ge (Nat.zero_le _)
  | _, .cons p s, τ, x => by
    have hlen : (StepSequence.gens (p.cons s)).length = p.gens.length + 1 := by
      simp [StepSequence.gens]
    rw [drawingAt]
    split_ifs with hτ
    · rw [low_drawingAt_iff p τ x]
      constructor
      · rintro ⟨j, h1, h2⟩
        refine ⟨⟨j, hlen ▸ Nat.lt_succ_of_lt j.isLt⟩, h1, ?_⟩
        rw [lineSlot, if_pos j.isLt]
        exact h2
      · rintro ⟨⟨j, hj⟩, h1, h2⟩
        have hjp : j < p.gens.length := by
          by_contra hge
          have : (p.gens.length : ℝ) ≤ j := by exact_mod_cast not_lt.1 hge
          simp only at h1
          linarith
        refine ⟨⟨j, hjp⟩, h1, ?_⟩
        simpa [lineSlot, hjp] using h2
    · rw [low_step_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨p.gens.length, by omega⟩, ?_, ?_⟩
        · simp only
          linarith
        · simpa [lineSlot] using h2
      · rintro ⟨⟨j, hj⟩, h1, h2⟩
        have hjp : j = p.gens.length := by
          by_contra hne
          have : (j : ℝ) + 1 ≤ p.gens.length := by
            exact_mod_cast (show j + 1 ≤ p.gens.length by omega)
          simp only at h1
          linarith
        subst hjp
        simp only at h1
        exact ⟨by linarith, by simpa [lineSlot] using h2⟩

/-- The positions of lines are inside the unit interval. -/
theorem lineSlot_mem : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g) {j : ℕ},
    j < X.gens.length → 0 < lineSlot X j ∧ lineSlot X j < 1
  | _, .nil, j, hj => absurd hj (Nat.not_lt_zero j)
  | _, .cons p s, j, _ => by
    rw [lineSlot]
    split_ifs with h
    · exact lineSlot_mem p h
    · set L := s.left.letters.length
      set R := s.right.letters.length
      have hN : (0 : ℝ) < ((L + 1 + R : ℕ) : ℝ) + 1 := by positivity
      have h1 : ((L : ℝ) + 1) / (((L + 1 + R : ℕ) : ℝ) + 1) < 1 := by
        rw [div_lt_one hN]
        push_cast
        linarith [R.cast_nonneg (α := ℝ)]
      have h2 : 0 < ((L : ℝ) + 1) / (((L + 1 + R : ℕ) : ℝ) + 1) := by positivity
      unfold slot
      constructor <;> linarith

/-- The drawing of a sequence shows exactly its lines. -/
theorem low_drawing_iff (X : StepSequence G f g) (x y : ℝ) :
    ((X.drawing glyph x y).stratum.1 : ℕ) ≤ 1 ↔
      ∃ j : Fin X.gens.length, x = lineSlot X j ∧ y = lineY X.gens.length j := by
  unfold StepSequence.drawing
  rw [low_drawingAt_iff]
  refine exists_congr fun j => ?_
  have hn : (X.gens.length : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) j.isLt).ne'
  unfold lineY
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← h1]; field_simp; ring⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h2]; field_simp; ring, h1⟩

/-- The sphere shows the lines of the two sequences on the bottom and on the top. -/
theorem low_sphereMark_iff (X X' : StepSequence G f g) (r : Fin 3 → ℝ) :
    ((sphereMark glyph X X' r).stratum.1 : ℕ) ≤ 1 ↔
      (∃ j : Fin X.gens.length, r 0 = lineSlot X j ∧ r 1 = lineY X.gens.length j ∧ r 2 = 0) ∨
        ∃ j : Fin X'.gens.length,
          r 0 = lineSlot X' j ∧ r 1 = lineY X'.gens.length j ∧ r 2 = 1 := by
  unfold sphereMark
  split_ifs with h1 h0 <;> simp only [low_drawing_iff, not_low_drawing, *]
  all_goals simp

/-- A cell shows the stubs of the lines below and above the inner cube. -/
theorem low_cellMark_iff (X X' : StepSequence G f g) (r : Fin 3 → ℝ) :
    ((cellMark glyph X X' r).stratum.1 : ℕ) ≤ 1 ↔
      (∃ j : Fin X.gens.length, r 0 = inward (lineSlot X j) ∧
          r 1 = inward (lineY X.gens.length j) ∧ r 2 ≤ 1 / 4) ∨
        ∃ j : Fin X'.gens.length, r 0 = inward (lineSlot X' j) ∧
          r 1 = inward (lineY X'.gens.length j) ∧ 3 / 4 ≤ r 2 := by
  unfold cellMark
  rw [low_sphereMark_iff]
  have key : ∀ {v x : ℝ}, 0 < v → v < 1 →
      (max 0 (min 1 (innerCoord x)) = v ↔ x = inward v) := fun {v x} h0 h1 => by
    rw [← innerCoord_eq_iff]
    rcases le_total (innerCoord x) 0 with hx | hx <;>
      rcases le_total (innerCoord x) 1 with hy | hy <;> simp [hx, hy] <;>
      constructor <;> intro <;> linarith
  have lo : ∀ x : ℝ, max 0 (min 1 (innerCoord x)) = 0 ↔ x ≤ 1 / 4 := fun x => by
    unfold innerCoord
    rw [max_eq_left_iff, min_le_iff]
    constructor
    · rintro (h | h) <;> linarith
    · exact fun h => Or.inr (by linarith)
  have hi : ∀ x : ℝ, max 0 (min 1 (innerCoord x)) = 1 ↔ 3 / 4 ≤ x := fun x => by
    unfold innerCoord
    rcases le_total (2 * x - 1 / 2) 1 with hx | hx
    · rw [min_eq_right hx]
      rcases le_total (2 * x - 1 / 2) 0 with hy | hy
      · rw [max_eq_left hy]
        constructor <;> intro <;> linarith
      · rw [max_eq_right hy]
        constructor <;> intro <;> linarith
    · rw [min_eq_left hx]
      simp only [zero_le_one, max_eq_right, true_iff]
      linarith
  refine or_congr (exists_congr fun j => ?_) (exists_congr fun j => ?_)
  · simp only [innerClamp]
    rw [key (lineSlot_mem X j.isLt).1 (lineSlot_mem X j.isLt).2,
      key (lineY_mem j.isLt).1 (lineY_mem j.isLt).2, lo]
  · simp only [innerClamp]
    rw [key (lineSlot_mem X' j.isLt).1 (lineSlot_mem X' j.isLt).2,
      key (lineY_mem j.isLt).1 (lineY_mem j.isLt).2, hi]

/-- A segment along the vertical. -/
theorem mem_vertical {x y a b : ℝ} (hab : a ≤ b) (r : Fin 3 → ℝ) :
    r ∈ segment ℝ ![x, y, a] ![x, y, b] ↔ r 0 = x ∧ r 1 = y ∧ a ≤ r 2 ∧ r 2 ≤ b := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨by simp, by simp, ?_, ?_⟩ <;> simp <;> nlinarith
  · rintro ⟨h0, h1, h2, h3⟩
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun i => by
        fin_cases i <;> simp [h0, h1]; linarith⟩
    · refine ⟨(r 2 - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, funext fun i => ?_⟩
      fin_cases i <;> simp [h0, h1]
      rw [div_mul_cancel₀ _ (by linarith)]
      ring

/-- A segment that rises with the middle coordinate changing. -/
theorem mem_sloping {x y σ : ℝ} (r : Fin 3 → ℝ) :
    r ∈ segment ℝ ![x, y, 0] ![x, y + σ, 1] ↔
      r 0 = x ∧ r 1 = y + σ * r 2 ∧ 0 ≤ r 2 ∧ r 2 ≤ 1 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simpa [mul_comm] using ⟨h0, h1⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨r 2, ⟨h2, h3⟩, funext fun i => by fin_cases i <;> simp [h0, h1, mul_comm]⟩

/-- The lines of a sphere are its points on the bottom and the top. -/
theorem isRods_sphere (X X' : StepSequence G f g) :
    IsRods (lineSet cubeBoundary (sphereMark glyph X X'))
      (Sum.elim (fun j : Fin X.gens.length => ![lineSlot X j, lineY X.gens.length j, 0])
        fun j : Fin X'.gens.length => ![lineSlot X' j, lineY X'.gens.length j, 1])
      (Sum.elim (fun j : Fin X.gens.length => ![lineSlot X j, lineY X.gens.length j, 0])
        fun j : Fin X'.gens.length => ![lineSlot X' j, lineY X'.gens.length j, 1]) := by
  constructor
  · intro r
    simp only [lineSet, Set.mem_ofPred_eq, low_sphereMark_iff, segment_same,
      Set.mem_singleton_iff, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨-, ⟨j, h0, h1, h2⟩ | ⟨j, h0, h1, h2⟩⟩
      · exact Or.inl ⟨j, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
      · exact Or.inr ⟨j, funext fun i => by fin_cases i <;> simp [h0, h1, h2]⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · have hx := lineSlot_mem X j.isLt
        have hy := lineY_mem j.isLt
        exact ⟨⟨fun i => by fin_cases i <;> simp [hx.1.le, hx.2.le, hy.1.le, hy.2.le],
          2, by simp⟩, Or.inl ⟨j, by simp⟩⟩
      · have hx := lineSlot_mem X' j.isLt
        have hy := lineY_mem j.isLt
        exact ⟨⟨fun i => by fin_cases i <;> simp [hx.1.le, hx.2.le, hy.1.le, hy.2.le],
          2, by simp⟩, Or.inr ⟨j, by simp⟩⟩
  · rintro (i | i) (j | j) r hi hj <;>
      simp only [Sum.elim_inl, Sum.elim_inr, segment_same, Set.mem_singleton_iff] at hi hj <;>
      subst hi <;> have e1 := congrFun hj 1 <;> have e2 := congrFun hj 2 <;> simp at e1 e2
    · rw [lineY_injective e1]
    · rw [lineY_injective e1]

end FurtherTheory.DefectColours

end
