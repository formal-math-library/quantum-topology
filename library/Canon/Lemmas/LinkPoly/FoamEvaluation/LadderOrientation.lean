/-
The orientations of the ladders at the crossings of a drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs

/-!
# How ladders turn

With both strands pointing up the left strand crosses the right one from its right to its left,
whatever the sign of the crossing.  So all ladders of drawn diagrams turn alike: the segments at
the two vertices of a ladder are met in one cyclic order, the inner quadrilateral is run round one
way, and its centre lies off the ladder.

* `GlFoam.DrawnDiagram.det2_strands_pos`: the orientation of a crossing.
* `GlFoam.DrawnDiagram.turnsLeft_node_four`, `GlFoam.DrawnDiagram.turnsLeft_node_seven`: the
  vertices of a ladder.
* `GlFoam.DrawnDiagram.turnsLeft_node_five`, `GlFoam.DrawnDiagram.turnsLeft_node_six`: the other
  inner points.
* `GlFoam.DrawnDiagram.det2_inner_centre`: the inner quadrilateral.
* `GlFoam.DrawnDiagram.ladderMid_not_mem`: the centre.
-/

namespace GlFoam

open LadderGeometry

/-- An order and the opposite one exclude each other. -/
theorem TurnsLeft.not_swap {a b c : ℝ × ℝ} (h : TurnsLeft a b c) : ¬ TurnsLeft a c b := by
  have anti : ∀ x y : ℝ × ℝ, det2 y x = -det2 x y := fun x y => by simp only [det2]; ring
  intro h'
  simp only [TurnsLeft, anti a b, anti b c, anti c a] at h h'
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases h' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith

/-- The three vectors may be passed on cyclically. -/
theorem turnsLeft_rotate (a b c : ℝ × ℝ) : TurnsLeft b c a ↔ TurnsLeft a b c := by
  unfold TurnsLeft
  tauto

/-- Stretching each vector by a positive factor of its own does not change the order. -/
theorem turnsLeft_smul_each {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (a b c : ℝ × ℝ) :
    TurnsLeft (r • a) (s • b) (t • c) ↔ TurnsLeft a b c := by
  have key : ∀ (m n : ℝ) (x y : ℝ × ℝ), 0 < m → 0 < n →
      (0 < det2 (m • x) (n • y) ↔ 0 < det2 x y) := fun m n x y hm hn => by
    rw [show det2 (m • x) (n • y) = m * n * det2 x y by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
      mul_pos_iff_of_pos_left (mul_pos hm hn)]
  simp only [TurnsLeft, key r s a b hr hs, key s t b c hs ht, key t r c a ht hr]

namespace DrawnDiagram

variable (D : DrawnDiagram) (c : Fin D.numCrossings)

/-- The left strand crosses the right one from its right to its left, at either sign. -/
theorem det2_strands_pos :
    0 < det2 (D.head (D.leftStrand c) - D.tail (D.leftStrand c))
      (D.head (D.rightStrand c) - D.tail (D.rightStrand c)) := by
  rcases D.strands c with ⟨h, hl, hr⟩ | ⟨h, hl, hr⟩ <;> rw [hl, hr]
  · exact h
  · have h₁ := (D.crosses c).1
    rw [IsPositive, not_lt] at h
    simp only [det2] at h h₁ ⊢
    linarith [lt_of_le_of_ne h h₁]

/-- The centre of the inner quadrilateral of a ladder. -/
noncomputable def ladderMid : ℝ × ℝ :=
  ladderCentre (D.node c 0) (D.node c 1) (D.node c 2) (D.node c 3)

/-- The corners of a crossing in coordinates along its strands. -/
theorem exists_coordinates :
    ∃ (BL u v : ℝ × ℝ) (p q : ℝ), 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1 ∧ 0 < det2 u v ∧
      D.node c = ladderNode BL (BL + p • u - q • v) (BL + u) (BL + p • u - q • v + v) := by
  obtain ⟨-, X, ⟨a, p, ha, hp, hap, rfl⟩, a', q, ha', hq, haq, he⟩ := D.strands_cross c
  obtain rfl : a = 1 - p := by linarith
  obtain rfl : a' = 1 - q := by linarith
  refine ⟨D.tail (D.leftStrand c), D.head (D.leftStrand c) - D.tail (D.leftStrand c),
    D.head (D.rightStrand c) - D.tail (D.rightStrand c), p, q, hp, by linarith, hq, by linarith,
    D.det2_strands_pos c, ?_⟩
  have hBR : D.tail (D.leftStrand c) + p • (D.head (D.leftStrand c) - D.tail (D.leftStrand c)) -
      q • (D.head (D.rightStrand c) - D.tail (D.rightStrand c)) = D.tail (D.rightStrand c) := by
    linear_combination (norm := module) -he
  rw [hBR, add_sub_cancel, add_sub_cancel, node]

/-- Seen along each side of the quadrilateral of a crossing, run round against the clock, the
centre lies on the left, and the two vertices at the ends of the upright turn left. -/
theorem sides_left :
    (0 < det2 (D.node c 0 - D.node c 1) (D.node c 1 - D.ladderMid c) ∧
      0 < det2 (D.node c 3 - D.node c 0) (D.node c 0 - D.ladderMid c) ∧
      0 < det2 (D.node c 2 - D.node c 3) (D.node c 3 - D.ladderMid c) ∧
      0 < det2 (D.node c 1 - D.node c 2) (D.node c 2 - D.ladderMid c)) ∧
    0 < det2 (D.node c 1 - D.node c 0) (D.node c 3 - D.node c 0) ∧
    0 < det2 (D.node c 0 - D.node c 3) (D.node c 2 - D.node c 3) := by
  obtain ⟨BL, u, v, p, q, hp, hp', hq, hq', hd, hn⟩ := D.exists_coordinates c
  have := mul_pos hp hd
  have := mul_pos hq hd
  have := mul_pos (show 0 < 1 - p by linarith) hd
  have := mul_pos (show 0 < 1 - q by linarith) hd
  simp only [ladderMid, hn, det2] at *
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [ladderNode, ladderCentre] <;> ring_nf at * <;>
    linarith

/-- The inner points lie halfway to the centre. -/
theorem node_inner_eq :
    D.node c 4 = halfway (D.node c 0) (D.ladderMid c) ∧
      D.node c 5 = halfway (D.node c 1) (D.ladderMid c) ∧
      D.node c 6 = halfway (D.node c 2) (D.ladderMid c) ∧
      D.node c 7 = halfway (D.node c 3) (D.ladderMid c) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The lower vertex.**  Where the thick upright begins, the lower left end, the lower rung and
the upright are met against the clock. -/
theorem turnsLeft_node_four :
    TurnsLeft (D.node c 0 - D.node c 4) (D.node c 5 - D.node c 4) (D.node c 7 - D.node c 4) := by
  obtain ⟨⟨h₁, -, -, -⟩, h, -⟩ := D.sides_left c
  refine Or.inl ?_
  obtain ⟨e₄, e₅, -, e₇⟩ := D.node_inner_eq c
  simp only [e₄, e₅, e₇, halfway, det2, Prod.fst_sub, Prod.snd_sub] at *
  constructor <;> ring_nf at * <;> linarith

/-- **The upper vertex.**  Where the thick upright ends, the upper left end, the upright and the
upper rung are met against the clock. -/
theorem turnsLeft_node_seven :
    TurnsLeft (D.node c 3 - D.node c 7) (D.node c 4 - D.node c 7) (D.node c 6 - D.node c 7) := by
  obtain ⟨⟨-, h₁, -, -⟩, -, h⟩ := D.sides_left c
  refine Or.inl ?_
  obtain ⟨e₄, -, e₆, e₇⟩ := D.node_inner_eq c
  simp only [e₄, e₆, e₇, halfway, det2, Prod.fst_sub, Prod.snd_sub] at *
  constructor <;> ring_nf at * <;> linarith

/-- **The lower inner point on the right.**  The lower right end, the right upright and the lower
rung are met against the clock. -/
theorem turnsLeft_node_five :
    TurnsLeft (D.node c 1 - D.node c 5) (D.node c 6 - D.node c 5) (D.node c 4 - D.node c 5) := by
  obtain ⟨BL, u, v, p, q, hp, hp', hq, hq', hd, hn⟩ := D.exists_coordinates c
  have := mul_pos hq hd
  have := mul_pos (show 0 < 1 - p by linarith) hd
  refine Or.inl ?_
  simp only [hn, det2] at *
  constructor <;> simp [ladderNode, halfway, ladderCentre] <;> ring_nf at * <;> linarith

/-- **The upper inner point on the right.**  The upper right end, the upper rung and the right
upright are met against the clock. -/
theorem turnsLeft_node_six :
    TurnsLeft (D.node c 2 - D.node c 6) (D.node c 7 - D.node c 6) (D.node c 5 - D.node c 6) := by
  obtain ⟨BL, u, v, p, q, hp, hp', hq, hq', hd, hn⟩ := D.exists_coordinates c
  have := mul_pos (show 0 < 1 - q by linarith) hd
  have := mul_pos (show 0 < 1 - p by linarith) hd
  refine Or.inl ?_
  simp only [hn, det2] at *
  constructor <;> simp [ladderNode, halfway, ladderCentre] <;> ring_nf at * <;> linarith

/-- The inner quadrilateral read from the lower right to the lower left has its centre on the
right, and read backwards on the left. -/
theorem det2_inner_centre (j : Fin 4) :
    det2 (![D.node c 5, D.node c 4, D.node c 7, D.node c 6] (j + 1) -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j)
        (quadCentre ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] -
          ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] j) < 0 ∧
      0 < det2 (![D.node c 6, D.node c 7, D.node c 4, D.node c 5] (j + 1) -
          ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] j)
        (quadCentre ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] -
          ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] j) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -, -⟩ := D.sides_left c
  obtain ⟨e₄, e₅, e₆, e₇⟩ := D.node_inner_eq c
  simp only [e₄, e₅, e₆, e₇, halfway, det2, quadCentre, ladderMid, ladderCentre, Prod.fst_sub,
    Prod.snd_sub] at *
  constructor <;> fin_cases j <;> simp <;> ring_nf at * <;> linarith

/-- The centre of either reading of the inner quadrilateral is that of the ladder. -/
theorem quadCentre_inner :
    quadCentre ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] = D.ladderMid c ∧
      quadCentre ![D.node c 6, D.node c 7, D.node c 4, D.node c 5] = D.ladderMid c := by
  obtain ⟨e₄, e₅, e₆, e₇⟩ := D.node_inner_eq c
  simp only [e₄, e₅, e₆, e₇, quadCentre, halfway, ladderMid, ladderCentre, Prod.ext_iff]
  constructor <;> simp <;> constructor <;> ring

/-- The centre is on no segment of its ladder. -/
theorem ladderMid_not_mem (i : Fin 8) :
    D.ladderMid c ∉ segment ℝ (D.node c (ladderSource i)) (D.node c (ladderTarget i)) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, -, -⟩ := D.sides_left c
  obtain ⟨e₄, e₅, e₆, e₇⟩ := D.node_inner_eq c
  -- a side and the points halfway to the centre lie strictly on one side of the centre
  have key : ∀ (P Q : Fin 8) (w : ℝ × ℝ), (0 < det2 w (D.node c P - D.ladderMid c)) →
      (0 < det2 w (D.node c Q - D.ladderMid c)) →
      D.ladderMid c ∉ segment ℝ (D.node c P) (D.node c Q) := by
    intro P Q w hP hQ
    simp only [det2, Prod.fst_sub, Prod.snd_sub] at hP hQ
    exact fun hmem => ne_of_lt_of_lt (-w.2) w.1 (by linarith) (by linarith) hmem
  fin_cases i <;>
    [apply key _ _ (D.node c 3 - D.node c 0); apply key _ _ (D.node c 1 - D.node c 2);
      apply key _ _ (D.node c 3 - D.node c 0); apply key _ _ (D.node c 1 - D.node c 2);
      apply key _ _ (D.node c 0 - D.node c 1); apply key _ _ (D.node c 2 - D.node c 3);
      apply key _ _ (D.node c 1 - D.node c 2); apply key _ _ (D.node c 3 - D.node c 0)] <;>
    simp only [ladderSource, ladderTarget, Matrix.cons_val, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Fin.reduceFinMk, e₄, e₅, e₆, e₇, halfway, det2, Prod.fst_sub,
      Prod.snd_sub] at h₁ h₂ h₃ h₄ ⊢ <;> ring_nf at h₁ h₂ h₃ h₄ ⊢ <;> linarith

end DrawnDiagram

end GlFoam
