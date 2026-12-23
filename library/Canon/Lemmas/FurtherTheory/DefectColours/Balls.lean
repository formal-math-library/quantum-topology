import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.FurtherTheory.DefectColours.Lines

/-!
# The segments in the balls of a presentation

The lines in the ball of the identity run from the bottom to the top. In the balls with two holes
they run from the outer bottom to a hole, from one hole to the next and from a hole to the outer
top. In the crossing each runs from the bottom to the top and the two groups change their order.

## Main results

* `FurtherTheory.DefectColours.isRods_product`, `isRods_vcomp`, `isRods_hcomp`, `isRods_box`,
  `isRods_crossing`.
-/

open DefectTQFT DefectTQFT.StepSequence

noncomputable section

universe u

namespace FurtherTheory.DefectColours

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {f g h : SurfaceWord A.data a b}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} [DrawsLines glyph]

/-- The point over the `j`-th line of a sequence at the height `z`. -/
def lineAt (X : StepSequence G f g) (j : ℕ) (z : ℝ) : Fin 3 → ℝ :=
  ![lineSlot X j, lineY X.gens.length j, z]

/-- The point over the `j`-th line in the inner square of the unit square at the corner `(p, q)`. -/
def stubAt (X : StepSequence G f g) (p q : ℝ) (j : ℕ) (z : ℝ) : Fin 3 → ℝ :=
  ![p + inward (lineSlot X j), q + inward (lineY X.gens.length j), z]

/-- Inner places are inside the inner interval. -/
theorem inward_bounds {v : ℝ} (h : 0 < v ∧ v < 1) : 1 / 4 < inward v ∧ inward v < 3 / 4 := by
  unfold inward
  constructor <;> linarith [h.1, h.2]

/-- The inner place is injective. -/
theorem inward_injective : Function.Injective inward := fun x y h => by
  unfold inward at h
  linarith

/-- A point on a vertical stub. -/
theorem mem_stub {X : StepSequence G f g} {p q z₀ z₁ : ℝ} (hz : z₀ ≤ z₁) {j : ℕ}
    (r : Fin 3 → ℝ) :
    r ∈ segment ℝ (stubAt X p q j z₀) (stubAt X p q j z₁) ↔
      r 0 = p + inward (lineSlot X j) ∧ r 1 = q + inward (lineY X.gens.length j) ∧
        z₀ ≤ r 2 ∧ r 2 ≤ z₁ :=
  mem_vertical hz r

/-- The line of a stub is told by its middle coordinate. -/
theorem stub_injective {X : StepSequence G f g} {q : ℝ} {i j : Fin X.gens.length}
    {y : ℝ} (hi : y = q + inward (lineY X.gens.length i))
    (hj : y = q + inward (lineY X.gens.length j)) : i = j :=
  lineY_injective (inward_injective (add_left_cancel (hi.symm.trans hj)))

/-- The lines of the product ball. -/
theorem isRods_product (X : StepSequence G f g) :
    IsRods (lineSet (boxWithHoles ![1, 1, 1] []) (productMark glyph X))
      (fun j : Fin X.gens.length => lineAt X j 0) fun j : Fin X.gens.length => lineAt X j 1 := by
  constructor
  · intro r
    simp only [lineSet, Set.mem_ofPred_eq, productMark, low_drawing_iff, lineAt,
      mem_vertical zero_le_one]
    constructor
    · rintro ⟨⟨hbox, -⟩, j, h0, h1⟩
      have := hbox 2
      simp at this
      exact ⟨j, h0, h1, this.1, this.2⟩
    · rintro ⟨j, h0, h1, h2, h3⟩
      have hx := lineSlot_mem X j.isLt
      have hy := lineY_mem j.isLt
      refine ⟨⟨fun i => ?_, by simp⟩, j, h0, h1⟩
      fin_cases i <;> simp [h0, h1, hx.1.le, hx.2.le, hy.1.le, hy.2.le, h2, h3]
  · intro i j r hi hj
    simp only [lineAt, mem_vertical zero_le_one] at hi hj
    exact lineY_injective (hi.2.1.symm.trans hj.2.1)

/-- The lines of the ball of vertical composition. -/
theorem isRods_vcomp (X Y W : StepSequence G f g) :
    IsRods (lineSet (boxWithHoles ![1, 1, 2] [0, Pi.single 2 1])
        (vcompMark glyph X Y W))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 0 0 j 0)
          fun j : Fin Y.gens.length => stubAt Y 0 0 j (3 / 4))
        fun j : Fin W.gens.length => stubAt W 0 0 j (7 / 4))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 0 0 j (1 / 4))
          fun j : Fin Y.gens.length => stubAt Y 0 0 j (5 / 4))
        fun j : Fin W.gens.length => stubAt W 0 0 j 2) := by
  constructor
  · intro r
    have eX := fun j : Fin X.gens.length =>
      mem_stub (X := X) (p := 0) (q := 0) (z₀ := 0) (z₁ := 1 / 4) (j := j) (by norm_num) r
    have eY := fun j : Fin Y.gens.length =>
      mem_stub (X := Y) (p := 0) (q := 0) (z₀ := 3 / 4) (z₁ := 5 / 4) (j := j) (by norm_num) r
    have eW := fun j : Fin W.gens.length =>
      mem_stub (X := W) (p := 0) (q := 0) (z₀ := 7 / 4) (z₁ := 2) (j := j) (by norm_num) r
    simp only [lineSet, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, eX, eY, eW,
      zero_add, vcompMark]
    constructor
    · rintro ⟨⟨hbox, -⟩, hlow⟩
      have hz := hbox 2
      simp at hz
      split_ifs at hlow with h <;> rw [low_cellMark_iff] at hlow <;>
        rcases hlow with ⟨j, h0, h1, h2⟩ | ⟨j, h0, h1, h2⟩ <;>
        (try simp at h0 h1 h2)
      · exact Or.inl (Or.inl ⟨j, h0, h1, hz.1, by linarith⟩)
      · exact Or.inl (Or.inr ⟨j, h0, h1, by linarith, by linarith⟩)
      · exact Or.inl (Or.inr ⟨j, h0, h1, by linarith, by linarith⟩)
      · exact Or.inr ⟨j, h0, h1, by linarith, hz.2⟩
    · have mem : ∀ {g' : SurfaceWord A.data a b} (U : StepSequence G f g')
          (j : Fin U.gens.length), r 0 = inward (lineSlot U j) →
          r 1 = inward (lineY U.gens.length j) → 0 ≤ r 2 → r 2 ≤ 2 →
          (r 2 ≤ 1 / 4 ∨ 3 / 4 ≤ r 2 ∧ r 2 ≤ 5 / 4 ∨ 7 / 4 ≤ r 2) →
          r ∈ boxWithHoles ![1, 1, 2] [0, Pi.single 2 1] := by
        intro g' U j h0 h1 h2 h3 h4
        have hx := inward_bounds (lineSlot_mem U j.isLt)
        have hy := inward_bounds (lineY_mem j.isLt)
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i <;> simp [h0, h1, h2, h3] <;> constructor <;> linarith
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩ <;> simp <;>
            rcases h4 with h4 | ⟨h4, h5⟩ | h4 <;>
              first | (left; linarith) | (right; linarith)
      rintro ((⟨j, h0, h1, h2, h3⟩ | ⟨j, h0, h1, h2, h3⟩) | ⟨j, h0, h1, h2, h3⟩)
      · refine ⟨mem X j h0 h1 h2 (by linarith) (Or.inl h3), ?_⟩
        rw [if_pos (by linarith), low_cellMark_iff]
        exact Or.inl ⟨j, h0, h1, h3⟩
      · refine ⟨mem Y j h0 h1 (by linarith) (by linarith) (Or.inr (Or.inl ⟨h2, h3⟩)), ?_⟩
        split_ifs with hle <;> rw [low_cellMark_iff]
        · exact Or.inr ⟨j, h0, h1, h2⟩
        · exact Or.inl ⟨j, by simp [h0], by simp [h1], by simp; linarith⟩
      · refine ⟨mem W j h0 h1 (by linarith) h3 (Or.inr (Or.inr h2)), ?_⟩
        rw [if_neg (by linarith), low_cellMark_iff]
        exact Or.inr ⟨j, by simp [h0], by simp [h1], by simp; linarith⟩
  · rintro ((i | i) | i) ((j | j) | j) r hi hj <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hi hj <;>
      rw [mem_stub (by norm_num)] at hi hj <;>
      obtain ⟨-, hi1, hi2, hi3⟩ := hi <;> obtain ⟨-, hj1, hj2, hj3⟩ := hj <;>
      first
      | linarith
      | rw [stub_injective hi1 hj1]

/-- The lines of two cells beside each other: the stubs of four sequences. -/
theorem isRods_two_cells {a' b' : D.Label 3} {f₁ g₁ : SurfaceWord A.data a' b'}
    {X X' : StepSequence G f g} {Y Y' : StepSequence G f₁ g₁}
    {L : Set (Fin 3 → ℝ)} {p : ℝ}
    (hmem : ∀ r, r ∈ L ↔
      ((0 ≤ r 2 ∧ r 2 ≤ 1 / 4) ∧
        ((∃ j : Fin X.gens.length, r 0 = p + inward (lineSlot X j) ∧
            r 1 = 1 + inward (lineY X.gens.length j)) ∨
          ∃ j : Fin Y.gens.length, r 0 = 0 + inward (lineSlot Y j) ∧
            r 1 = 0 + inward (lineY Y.gens.length j))) ∨
      ((3 / 4 ≤ r 2 ∧ r 2 ≤ 1) ∧
        ((∃ j : Fin X'.gens.length, r 0 = p + inward (lineSlot X' j) ∧
            r 1 = 1 + inward (lineY X'.gens.length j)) ∨
          ∃ j : Fin Y'.gens.length, r 0 = 0 + inward (lineSlot Y' j) ∧
            r 1 = 0 + inward (lineY Y'.gens.length j)))) :
    IsRods L
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X p 1 j 0)
          fun j : Fin X'.gens.length => stubAt X' p 1 j (3 / 4))
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j 0)
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j (3 / 4)))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X p 1 j (1 / 4))
          fun j : Fin X'.gens.length => stubAt X' p 1 j 1)
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j (1 / 4))
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j 1)) := by
  have h4 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h3 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  constructor
  · intro r
    rw [hmem]
    simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, mem_stub h4, mem_stub h3]
    constructor
    · rintro (⟨hz, ⟨j, hj⟩ | ⟨j, hj⟩⟩ | ⟨hz, ⟨j, hj⟩ | ⟨j, hj⟩⟩)
      exacts [Or.inl (Or.inl ⟨j, hj.1, hj.2, hz⟩), Or.inr (Or.inl ⟨j, hj.1, hj.2, hz⟩),
        Or.inl (Or.inr ⟨j, hj.1, hj.2, hz⟩), Or.inr (Or.inr ⟨j, hj.1, hj.2, hz⟩)]
    · rintro ((⟨j, h0, h1, hz⟩ | ⟨j, h0, h1, hz⟩) | ⟨j, h0, h1, hz⟩ | ⟨j, h0, h1, hz⟩)
      exacts [Or.inl ⟨hz, Or.inl ⟨j, h0, h1⟩⟩, Or.inr ⟨hz, Or.inl ⟨j, h0, h1⟩⟩,
        Or.inl ⟨hz, Or.inr ⟨j, h0, h1⟩⟩, Or.inr ⟨hz, Or.inr ⟨j, h0, h1⟩⟩]
  · rintro ((i | i) | (i | i)) ((j | j) | (j | j)) r hi hj <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hi hj <;>
      rw [mem_stub (by norm_num)] at hi hj <;>
      obtain ⟨-, hi1, hi2, hi3⟩ := hi <;> obtain ⟨-, hj1, hj2, hj3⟩ := hj <;>
      obtain ⟨hi4, hi5⟩ := inward_bounds (lineY_mem i.isLt) <;>
      obtain ⟨hj4, hj5⟩ := inward_bounds (lineY_mem j.isLt) <;>
      first
      | linarith
      | rw [stub_injective hi1 hj1]

/-- The lines of the ball of horizontal composition. -/
theorem isRods_hcomp (X X' : StepSequence G f g) (Y Y' : StepSequence G g h) :
    IsRods (lineSet (boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0])
        (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 0 1 j 0)
          fun j : Fin X'.gens.length => stubAt X' 0 1 j (3 / 4))
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j 0)
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j (3 / 4)))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 0 1 j (1 / 4))
          fun j : Fin X'.gens.length => stubAt X' 0 1 j 1)
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j (1 / 4))
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j 1)) := by
  refine isRods_two_cells fun r => ?_
  simp only [lineSet, Set.mem_ofPred_eq, hcompMark_cellPicture, zero_add]
  constructor
  · rintro ⟨⟨hbox, -⟩, hlow⟩
    have hz := hbox 2
    simp at hz
    split_ifs at hlow with h <;> rw [low_cellMark_iff] at hlow <;>
      rcases hlow with ⟨j, h0, h1, h2⟩ | ⟨j, h0, h1, h2⟩ <;> (try simp at h0 h1 h2)
    · exact Or.inl ⟨⟨hz.1, by linarith⟩, Or.inl ⟨j, h0, by linarith⟩⟩
    · exact Or.inr ⟨⟨by linarith, hz.2⟩, Or.inl ⟨j, h0, by linarith⟩⟩
    · exact Or.inl ⟨⟨hz.1, by linarith⟩, Or.inr ⟨j, h0, h1⟩⟩
    · exact Or.inr ⟨⟨by linarith, hz.2⟩, Or.inr ⟨j, h0, h1⟩⟩
  · have mem : ∀ x y : ℝ, (1 / 4 < x ∧ x < 3 / 4) → 0 ≤ y → y ≤ 2 → r 0 = x → r 1 = y →
        0 ≤ r 2 → r 2 ≤ 1 → (r 2 ≤ 1 / 4 ∨ 3 / 4 ≤ r 2) →
        r ∈ boxWithHoles ![1, 2, 1] [Pi.single 1 1, 0] := by
      intro x y hx hy0 hy1 h0 h1 h2 h3 h4
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [h0, h1, h2, h3] <;> constructor <;> linarith [hx.1, hx.2]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨2, by simp; rcases h4 with h4 | h4 <;> [left; right] <;> linarith⟩,
          ⟨2, by simp; rcases h4 with h4 | h4 <;> [left; right] <;> linarith⟩⟩
    rintro (⟨⟨hz0, hz1⟩, ⟨j, h0, h1⟩ | ⟨j, h0, h1⟩⟩ | ⟨⟨hz0, hz1⟩, ⟨j, h0, h1⟩ | ⟨j, h0, h1⟩⟩)
    all_goals
      have hx := inward_bounds (lineSlot_mem _ j.isLt)
      have hy := inward_bounds (lineY_mem j.isLt)
      refine ⟨mem _ _ hx (by linarith) (by linarith) h0 h1 (by linarith) (by linarith)
        (by first | (left; linarith) | (right; linarith)), ?_⟩
      first | rw [if_pos (by linarith)] | rw [if_neg (by linarith)]
      rw [low_cellMark_iff]
    · exact Or.inl ⟨j, by simp [h0], by simp [h1], by simpa using hz1⟩
    · exact Or.inl ⟨j, h0, h1, hz1⟩
    · exact Or.inr ⟨j, by simp [h0], by simp [h1], by simpa using hz0⟩
    · exact Or.inr ⟨j, h0, h1, hz0⟩

variable {f' : SurfaceWord A.data a b} {g₁ g₁' : SurfaceWord A.data b c}

/-- The lines of the ball of the Gray product. -/
theorem isRods_box (X X' : StepSequence G f f') (Y Y' : StepSequence G g₁ g₁') :
    IsRods (lineSet (boxWithHoles ![2, 2, 1] [Pi.single 0 1 + Pi.single 1 1, 0])
        (boxMark glyph X X' Y Y'))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 1 1 j 0)
          fun j : Fin X'.gens.length => stubAt X' 1 1 j (3 / 4))
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j 0)
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j (3 / 4)))
      (Sum.elim (Sum.elim (fun j : Fin X.gens.length => stubAt X 1 1 j (1 / 4))
          fun j : Fin X'.gens.length => stubAt X' 1 1 j 1)
        (Sum.elim (fun j : Fin Y.gens.length => stubAt Y 0 0 j (1 / 4))
          fun j : Fin Y'.gens.length => stubAt Y' 0 0 j 1)) := by
  refine isRods_two_cells fun r => ?_
  simp only [lineSet, Set.mem_ofPred_eq, boxMark, zero_add]
  constructor
  · rintro ⟨⟨hbox, -⟩, hlow⟩
    have hz := hbox 2
    simp at hz
    split_ifs at hlow with h h' h'
    · rw [low_cellMark_iff] at hlow
      rcases hlow with ⟨j, h0, h1, h2⟩ | ⟨j, h0, h1, h2⟩ <;> (try simp at h0 h1 h2)
      · exact Or.inl ⟨⟨hz.1, by linarith⟩, Or.inl ⟨j, by linarith, by linarith⟩⟩
      · exact Or.inr ⟨⟨by linarith, hz.2⟩, Or.inl ⟨j, by linarith, by linarith⟩⟩
    · exact absurd hlow (not_low_drawing _ _)
    · exact absurd hlow (not_low_drawing _ _)
    · rw [low_cellMark_iff] at hlow
      rcases hlow with ⟨j, h0, h1, h2⟩ | ⟨j, h0, h1, h2⟩ <;> (try simp at h0 h1 h2)
      · exact Or.inl ⟨⟨hz.1, by linarith⟩, Or.inr ⟨j, h0, h1⟩⟩
      · exact Or.inr ⟨⟨by linarith, hz.2⟩, Or.inr ⟨j, h0, h1⟩⟩
  · have mem : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 → 0 ≤ y → y ≤ 2 → r 0 = x → r 1 = y → 0 ≤ r 2 →
        r 2 ≤ 1 → (r 2 ≤ 1 / 4 ∨ 3 / 4 ≤ r 2) →
        r ∈ boxWithHoles ![2, 2, 1] [Pi.single 0 1 + Pi.single 1 1, 0] := by
      intro x y hx0 hx1 hy0 hy1 h0 h1 h2 h3 h4
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp [h0, h1, h2, h3] <;> constructor <;> linarith
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨2, by simp; rcases h4 with h4 | h4 <;> [left; right] <;> linarith⟩,
          ⟨2, by simp; rcases h4 with h4 | h4 <;> [left; right] <;> linarith⟩⟩
    rintro (⟨⟨hz0, hz1⟩, ⟨j, h0, h1⟩ | ⟨j, h0, h1⟩⟩ | ⟨⟨hz0, hz1⟩, ⟨j, h0, h1⟩ | ⟨j, h0, h1⟩⟩)
    all_goals
      have hx := inward_bounds (lineSlot_mem _ j.isLt)
      have hy := inward_bounds (lineY_mem j.isLt)
      refine ⟨mem _ _ (by linarith) (by linarith) (by linarith) (by linarith) h0 h1 (by linarith)
        (by linarith) (by first | (left; linarith) | (right; linarith)), ?_⟩
      first
        | rw [if_pos (by linarith), if_pos (by linarith)]
        | rw [if_neg (by linarith), if_neg (by linarith)]
      rw [low_cellMark_iff]
    · exact Or.inl ⟨j, by simp [h0], by simp [h1], by simpa using hz1⟩
    · exact Or.inl ⟨j, h0, h1, hz1⟩
    · exact Or.inr ⟨j, by simp [h0], by simp [h1], by simpa using hz0⟩
    · exact Or.inr ⟨j, h0, h1, hz0⟩

/-- The lines of the crossing: those of the front sequence fall in the middle coordinate as they
rise, those of the back one grow in it. -/
theorem isRods_crossing (X : StepSequence G f f') (Y : StepSequence G g₁ g₁') :
    IsRods (lineSet (boxWithHoles ![2, 2, 1] []) (crossingMark glyph X Y))
      (Sum.elim (fun j : Fin X.gens.length => stubAt X 1 1 j 0)
        fun j : Fin Y.gens.length => stubAt Y 0 0 j 0)
      (Sum.elim (fun j : Fin X.gens.length => stubAt X 1 0 j 1)
        fun j : Fin Y.gens.length => stubAt Y 0 1 j 1) := by
  have segX : ∀ (j : Fin X.gens.length) (r : Fin 3 → ℝ),
      r ∈ segment ℝ (stubAt X 1 1 j 0) (stubAt X 1 0 j 1) ↔
        r 0 = 1 + inward (lineSlot X j) ∧ r 1 = 1 - r 2 + inward (lineY X.gens.length j) ∧
          0 ≤ r 2 ∧ r 2 ≤ 1 := fun j r => by
    have := mem_sloping (x := 1 + inward (lineSlot X j))
      (y := 1 + inward (lineY X.gens.length j)) (σ := -1) r
    simp only [stubAt]
    rw [show (1 + inward (lineY X.gens.length j) + -1 : ℝ) = 0 + inward (lineY X.gens.length j) by
      ring] at this
    rw [this]
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨h0, ?_, h2, h3⟩ <;> rw [h1] <;> ring
  have segY : ∀ (j : Fin Y.gens.length) (r : Fin 3 → ℝ),
      r ∈ segment ℝ (stubAt Y 0 0 j 0) (stubAt Y 0 1 j 1) ↔
        r 0 = inward (lineSlot Y j) ∧ r 1 = r 2 + inward (lineY Y.gens.length j) ∧
          0 ≤ r 2 ∧ r 2 ≤ 1 := fun j r => by
    have := mem_sloping (x := 0 + inward (lineSlot Y j))
      (y := 0 + inward (lineY Y.gens.length j)) (σ := 1) r
    simp only [stubAt]
    rw [show (0 + inward (lineY Y.gens.length j) + 1 : ℝ) = 1 + inward (lineY Y.gens.length j) by
      ring] at this
    rw [this]
    constructor <;> rintro ⟨h0, h1, h2, h3⟩ <;> refine ⟨by simpa using h0, ?_, h2, h3⟩ <;>
      rw [h1] <;> ring
  constructor
  · intro r
    simp only [lineSet, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, segX, segY,
      crossingMark]
    constructor
    · rintro ⟨⟨hbox, -⟩, hlow⟩
      have hz := hbox 2
      simp at hz
      split_ifs at hlow with h <;> rw [low_drawing_iff] at hlow <;>
        obtain ⟨j, h0, h1⟩ := hlow <;> rw [innerCoord_eq_iff] at h0 h1
      · exact Or.inl ⟨j, by linarith, by linarith, hz.1, hz.2⟩
      · exact Or.inr ⟨j, h0, by linarith, hz.1, hz.2⟩
    · rintro (⟨j, h0, h1, h2, h3⟩ | ⟨j, h0, h1, h2, h3⟩)
      all_goals
        have hx := inward_bounds (lineSlot_mem _ j.isLt)
        have hy := inward_bounds (lineY_mem j.isLt)
        refine ⟨⟨fun i => ?_, by simp⟩, ?_⟩
      · fin_cases i <;> simp [h0, h1, h2, h3] <;> constructor <;> linarith
      · rw [if_pos (by linarith), low_drawing_iff]
        exact ⟨j, innerCoord_eq_iff.2 (by linarith), innerCoord_eq_iff.2 (by linarith)⟩
      · fin_cases i <;> simp [h0, h1, h2, h3] <;> constructor <;> linarith
      · rw [if_neg (by linarith), low_drawing_iff]
        exact ⟨j, innerCoord_eq_iff.2 h0, innerCoord_eq_iff.2 (by linarith)⟩
  · rintro (i | i) (j | j) r hi hj <;> simp only [Sum.elim_inl, Sum.elim_inr, segX, segY] at hi hj
    · exact congrArg _ (lineY_injective (inward_injective (add_left_cancel
        (hi.2.1.symm.trans hj.2.1))))
    · have := inward_bounds (lineSlot_mem X i.isLt)
      have := inward_bounds (lineSlot_mem Y j.isLt)
      linarith [hi.1, hj.1]
    · have := inward_bounds (lineSlot_mem Y i.isLt)
      have := inward_bounds (lineSlot_mem X j.isLt)
      linarith [hi.1, hj.1]
    · exact congrArg _ (lineY_injective (inward_injective (add_left_cancel
        (hi.2.1.symm.trans hj.2.1))))

end FurtherTheory.DefectColours

end
