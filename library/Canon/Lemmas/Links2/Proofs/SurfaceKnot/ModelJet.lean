import Canon.Lemmas.SurfaceKnot.Family
import Canon.SurfaceKnot.RosemanMove

/-!
# The local models of Roseman moves to second order

For each of the seven Roseman moves this file lists the differentials, the second derivatives and
the velocities of the sheets of the local model at the event. They have the properties that make an
event generic: branch points are nondegenerate, any two of three sheets are transverse, three sheets
meet in a curve that turns or transversely, and four sheets meet at a point passed at non-zero
speed.
-/

noncomputable section

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (E2 E3 RosemanMoveType)

/-- The differential at the event of a sheet of the local model of a Roseman move. -/
def modelDiff : (T : RosemanMoveType) → Fin T.numSheets → E2 → E3
  | .branchBubble | .branchSaddle => fun _ w => !₂[w 0, 0, 0]
  | .doubleBubble | .doubleSaddle => fun _ w => !₂[w 0, w 1, 0]
  | .triplePair => ![fun w => !₂[w 0, w 1, 0], fun w => !₂[w 0, 0, w 1],
      fun w => !₂[w 0, w 1, -w 1]]
  | .branchThroughSheet => ![fun w => !₂[w 0, 0, 0], fun w => !₂[w 0, -w 0, w 1]]
  | .tetrahedral => ![fun w => !₂[w 0, w 1, 0], fun w => !₂[w 0, 0, w 1], fun w => !₂[0, w 0, w 1],
      fun w => !₂[w 0, w 1, -w 0 - w 1]]

/-- Half the second derivative at the event of a sheet of the local model along a vector. -/
def modelQuad : (T : RosemanMoveType) → Fin T.numSheets → E2 → E3
  | .branchBubble | .branchSaddle => fun _ w => !₂[0, w 1 ^ 2, 0]
  | .doubleBubble => ![fun _ => 0, fun w => !₂[0, 0, w 0 ^ 2 + w 1 ^ 2]]
  | .doubleSaddle => ![fun _ => 0, fun w => !₂[0, 0, w 0 ^ 2 - w 1 ^ 2]]
  | .triplePair => ![fun _ => 0, fun _ => 0, fun w => !₂[0, 0, w 0 ^ 2]]
  | .branchThroughSheet => ![fun w => !₂[0, w 1 ^ 2, w 0 * w 1], fun _ => 0]
  | .tetrahedral => fun _ _ => 0

/-- The velocity of a sheet of the local model. -/
def modelVelocity : (T : RosemanMoveType) → Fin T.numSheets → E3
  | .branchBubble | .branchSaddle => fun _ => 0
  | .doubleBubble | .doubleSaddle => ![0, !₂[0, 0, 1]]
  | .triplePair => ![0, 0, !₂[0, 0, 1]]
  | .branchThroughSheet => ![0, !₂[0, 1, 0]]
  | .tetrahedral => ![0, 0, 0, !₂[0, 0, 1]]

/-- What holds for the sheets of each move holds for all sheets. -/
theorem forall_sheet {P : (T : RosemanMoveType) → Fin T.numSheets → Prop}
    (h1 : P .branchBubble (0 : Fin 1) ∧ P .branchSaddle (0 : Fin 1))
    (h2 : ∀ i : Fin 2, P .doubleBubble i ∧ P .doubleSaddle i ∧ P .branchThroughSheet i)
    (h3 : ∀ i : Fin 3, P .triplePair i) (h4 : ∀ i : Fin 4, P .tetrahedral i) : ∀ T i, P T i
  | .branchBubble => Fin.forall_fin_one.2 h1.1
  | .branchSaddle => Fin.forall_fin_one.2 h1.2
  | .doubleBubble => fun i => (h2 i).1
  | .doubleSaddle => fun i => (h2 i).2.1
  | .branchThroughSheet => fun i => (h2 i).2.2
  | .triplePair => h3
  | .tetrahedral => h4

/-- Multiples of vectors in coordinates. -/
theorem smul_vec (r a b c : ℝ) : r • (!₂[a, b, c] : E3) = !₂[r * a, r * b, r * c] := by
  ext i; fin_cases i <;> rfl

/-- Sums of vectors in coordinates. -/
theorem add_vec (a b c a' b' c' : ℝ) :
    (!₂[a, b, c] : E3) + !₂[a', b', c'] = !₂[a + a', b + b', c + c'] := by
  ext i; fin_cases i <;> rfl

/-- The origin of a sheet moves on a line. -/
theorem model_zero : ∀ (T : RosemanMoveType) (i : Fin T.numSheets) (r : ℝ),
    T.model i r 0 = r • modelVelocity T i := by
  refine forall_sheet ?_ ?_ ?_ ?_ <;>
    simp [RosemanMoveType.model, modelVelocity, Fin.forall_fin_succ, smul_vec]

/-- The model along a line. -/
theorem model_smul : ∀ (T : RosemanMoveType) (i : Fin T.numSheets) (w : E2), ∃ k, ∀ r : ℝ,
    T.model i 0 (r • w) = r • modelDiff T i w + r ^ 2 • modelQuad T i w + r ^ 3 • k := by
  refine forall_sheet ⟨fun w => ⟨!₂[0, 0, w 1 * (w 1 ^ 2 + w 0 ^ 2)], fun r => ?_⟩,
    fun w => ⟨!₂[0, 0, w 1 * (w 1 ^ 2 - w 0 ^ 2)], fun r => ?_⟩⟩
    (fun i => ⟨fun w => ⟨0, fun r => ?_⟩, fun w => ⟨0, fun r => ?_⟩, fun w => ⟨0, fun r => ?_⟩⟩)
    (fun i w => ⟨0, fun r => ?_⟩) (fun i w => ⟨0, fun r => ?_⟩) <;>
    simp only [RosemanMoveType.model, modelDiff, modelQuad]
  · simp [smul_vec, add_vec]
    grind
  · simp [smul_vec, add_vec]
    grind
  all_goals
    revert i
    simp [Fin.forall_fin_succ, smul_vec, add_vec]
    try grind

/-- No differential is zero. -/
theorem exists_modelDiff_ne_zero : ∀ (T : RosemanMoveType) (i : Fin T.numSheets),
    ∃ w, modelDiff T i w ≠ 0 := by
  suffices h : ∀ T i, modelDiff T i !₂[1, 1] ≠ 0 from fun T i => ⟨_, h T i⟩
  refine forall_sheet ?_ ?_ ?_ ?_ <;> simp [modelDiff, Fin.forall_fin_succ]

/-- Only the first sheet can have a branch point, next to at most one further sheet, and the second
derivative along the kernel of its differential is not in the image. -/
theorem of_modelDiff_eq_zero : ∀ (T : RosemanMoveType) (i : Fin T.numSheets) (w : E2), w ≠ 0 →
    modelDiff T i w = 0 → (i : ℕ) = 0 ∧ T.numSheets ≤ 2 ∧
      ∀ z, modelDiff T i z ≠ (2 : ℝ) • modelQuad T i w := by
  have h0 : ∀ w : E2, w = 0 ↔ w 0 = 0 ∧ w 1 = 0 := fun w => by
    rw [PiLp.ext_iff, Fin.forall_fin_two]
    rfl
  refine forall_sheet ?_ ?_ ?_ ?_ <;>
    simp [modelDiff, modelQuad, Fin.forall_fin_succ, smul_vec, h0, RosemanMoveType.numSheets] <;>
    grind

/-- A move has at most four sheets. -/
theorem numSheets_le (T : RosemanMoveType) : T.numSheets ≤ 4 := by
  cases T <;> simp [RosemanMoveType.numSheets]

variable {T : RosemanMoveType}

/-- Any two of at least three sheets are transverse. -/
theorem modelDiff_ne (h : 3 ≤ T.numSheets) : ∀ {i j : Fin T.numSheets},
    i ≠ j → ∀ z, modelDiff T i !₂[1, 1] ≠ modelDiff T j z := by
  cases T <;> simp only [RosemanMoveType.numSheets] at h <;> try omega
  all_goals
    dsimp only [RosemanMoveType.numSheets, modelDiff]
    simp [Fin.forall_fin_succ]
    grind

/-- At least three sheets do not move on with one point in common. -/
theorem not_forall_modelVelocity (h : 3 ≤ T.numSheets) {r : ℝ} (hr : r ≠ 0) (e : E3) :
    ¬ ∀ i, ∃ z, modelDiff T i z + r • modelVelocity T i = e := by
  have hv : ∀ {a b c : ℝ} {e : E3}, !₂[a, b, c] = e ↔ a = e 0 ∧ b = e 1 ∧ c = e 2 := by
    simp [PiLp.ext_iff, Fin.forall_fin_succ]
  cases T <;> simp only [RosemanMoveType.numSheets] at h <;> try omega
  all_goals
    dsimp only [RosemanMoveType.numSheets, modelDiff, modelVelocity]
    simp [Fin.forall_fin_succ, smul_vec, add_vec, hv]
    grind

/-- At least three sheets have no curve in common up to second order. -/
theorem eq_zero_of_modelQuad (h : 3 ≤ T.numSheets) {d e : E3}
    (hde : ∀ i, ∃ w, modelDiff T i w = d ∧ ∃ z, modelDiff T i z + (2 : ℝ) • modelQuad T i w = e) :
    d = 0 := by
  revert hde
  cases T <;> simp only [RosemanMoveType.numSheets] at h <;> try omega
  all_goals
    dsimp only [RosemanMoveType.numSheets, modelDiff, modelQuad]
    simp [Fin.forall_fin_succ, PiLp.ext_iff]
    grind

/-- Three of four sheets have no tangent vector in common. -/
theorem eq_zero_of_modelDiff (h : 4 ≤ T.numSheets) {d : E3} :
    ∀ j : Fin T.numSheets, (∀ i, i ≠ j → ∃ w, modelDiff T i w = d) → d = 0 := by
  cases T <;> simp only [RosemanMoveType.numSheets] at h <;> try omega
  dsimp only [RosemanMoveType.numSheets, modelDiff]
  simp [Fin.forall_fin_succ, PiLp.ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end Published2.Links.SurfaceKnot
